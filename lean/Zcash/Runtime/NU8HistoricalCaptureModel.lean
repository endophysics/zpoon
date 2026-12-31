module

public import Zcash.Runtime.NU8HistoricalCaptureReplay

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalCapture.Model

open Zcash.Runtime.Historical Zcash.Validation.Historical Zcash.Primitives.Blake2b256
open NU8HistoricalVMService (Retained)
open Batch (Request Reply)

/-- A concrete interpretation of the *same* finite capture laws. The
runtime instantiation is indexed by opaque Lean IO worlds; this interpretation
uses one grow-only address space per payload, with ordinary checked reads. -/
abbrev Heap := (k : CaptureSlot) → Array k.Payload
abbrev Exec := StateT Heap Option

def AtHeap (act : Exec α) (s : Heap) (post : α → Heap → Prop) : Prop :=
  ∃ a t, act s = some (a,t) ∧ post a t

def Heap.empty : Heap := fun _ => #[]

def Heap.put (h : Heap) (k : CaptureSlot) (values : Array k.Payload) : Heap :=
  fun l => if same : k = l then same ▸ values else h l

private theorem put_same (h : Heap) (k : CaptureSlot) (values : Array k.Payload) :
    h.put k values k = values := by simp [Heap.put]

private theorem put_other {h : Heap} {k l : CaptureSlot} {values : Array k.Payload} (ne : l ≠ k) :
    h.put k values l = h l := by simp [Heap.put, Ne.symm ne]

def operations : CaptureOperations (fun _ => Nat) Exec where
  alloc := fun k x h => some ((h k).size, Heap.put h k ((h k).push x))
  read := fun k r h => (h k)[r]?.map (fun x => (x,h))
  write := fun k r y h => if bound : r < (h k).size then some ((), Heap.put h k ((h k).set r y bound)) else none

def cells : CaptureCells (@AtHeap) operations (fun _ => True) where
  Holds k r x h := (h k)[r]? = some x
  alloc := by
    intro k x h _
    refine ⟨(h k).size, h.put k ((h k).push x), rfl, ?_, trivial, ?_, ?_⟩
    · simp [put_same]
    · intro l q y old
      by_cases eq : l = k
      · subst l
        have bound := (Array.getElem?_eq_some_iff.mp old).choose
        have ne : q ≠ (h k).size := Nat.ne_of_lt bound
        simpa [put_same, Array.getElem?_push, bound, ne] using old
      · simpa only [put_other eq] using old
    · intro q y old
      have bound := (Array.getElem?_eq_some_iff.mp old).choose
      omega
  read := by
    intro k r x h seen _
    exact ⟨x, h, by simp only [operations, seen, Option.map_some], rfl, trivial, fun _ _ _ a => a⟩
  write := by
    intro k r x y h seen _
    have bound := (Array.getElem?_eq_some_iff.mp seen).choose
    refine ⟨(), h.put k ((h k).set r y bound), by simp [operations, bound], ?_, trivial, ?_⟩
    · simp [put_same]
    · intro l q z separate old
      by_cases eq : l = k
      · subst l
        have ne : q ≠ r := fun same => by subst q; exact separate.elim (fun h => h rfl) (fun h => h HEq.rfl)
        simpa [put_same, Array.getElem?_set, Ne.symm ne] using old
      · simpa only [put_other eq] using old

/-- The selected local branch of the real exchange, with its cursor advance,
echo equality test and mismatch write, interpreted in the model heap. -/
def replay (retained : Array (List Reply)) (position mismatch : Nat) (requests : List Request) : Exec (List Reply) := do
  let i ← operations.read .cursor position
  operations.write .cursor position (i+1)
  let row := retained[i]?.getD []
  if row != ConcreteBlake.exchange requests then
    operations.write .mismatch mismatch true
    return []
  return row

def inspect (retained : Array (List Reply)) (position mismatch : Nat) : Exec Bool := do
  let bad ← operations.read .mismatch mismatch
  let index ← operations.read .cursor position
  return !bad && index == retained.size

/-- Capture with no selected inputs still allocates, reads and inspects the
private cells. This is a live world, not a model whose liveness is false. -/
theorem noSpend : AtHeap (do
    let b ← operations.alloc .replies #[]
    let h ← operations.alloc .events #[]
    let rows ← operations.read .replies b
    let p ← operations.alloc .cursor 0
    let f ← operations.alloc .mismatch false
    let _ ← operations.read .events h
    inspect rows p f) Heap.empty (fun valid _ => valid = true) := by
  exact ⟨true, Heap.put (Heap.put (Heap.put (Heap.put Heap.empty .replies #[#[]]) .events #[#[]])
    .cursor #[0]) .mismatch #[false], rfl, rfl⟩

/-- A genuine Script signing request reaches an actual replay batch, not an
unselected bypass or empty exchange. The separate flag remains untouched. -/
theorem signingReplay (request : Request) (selected : Retained [request]) :
    AtHeap (do
      let b ← operations.alloc .replies #[ConcreteBlake.exchange [request]]
      let rows ← operations.read .replies b
      let p ← operations.alloc .cursor 0
      let f ← operations.alloc .mismatch false
      let row ← if (4 ≤ ([request].head?.bind (·.signingRequest)).getD 0) then replay rows p f [request] else pure []
      let valid ← inspect rows p f
      return (row, valid)) Heap.empty (fun out _ => out = (ConcreteBlake.exchange [request], true)) := by
  let row := ConcreteBlake.exchange [request]
  let before := Heap.put (Heap.put (Heap.put Heap.empty .replies #[#[row]]) .cursor #[0]) .mismatch #[false]
  let after := Heap.put before .cursor #[1]
  have next : replay #[row] 0 0 [request] before = some (row, after) := by
    unfold replay
    change ((if (row != row) then (do operations.write .mismatch 0 true; pure [])
      else pure row : Exec (List Reply)) after) = _
    simp only [bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨(row,true), after, ?_, rfl⟩
  unfold Retained at selected
  simp only [selected, ↓reduceIte]
  change ((replay #[row] 0 0 [request] >>= fun result => do
    let valid ← inspect #[row] 0 0
    return (result,valid)) before) = _
  change (replay #[row] 0 0 [request] before >>= _) = _
  rw [next]
  rfl

end Zcash.Runtime.NU8HistoricalCapture.Model
