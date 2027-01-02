import Clean.Halo2.Compiler.PermutationRows
import Std.Data.TreeMap.Lemmas
import Mathlib.Data.Nat.Pairing

/-! A sparse execution of the unchanged permutation assembly. The kernel need not allocate or
rewrite the untouched cells of the three rectangular assembly tables for each copy. -/

namespace Zcash.Snark.Keygen.PermutationRowsReplay

open Halo2.Layout

variable {α : Type}

abbrev Address := ℕ × ℕ
private abbrev Table (α : Type) := Std.TreeMap ℕ α

private def Table.write (t : Table α) (p : Address) (a : α) : Table α :=
  t.insert (Nat.pair p.1 p.2) a

private def read [Inhabited α] (n cols : ℕ) (init : Address → α)
    (t : Table α) (p : Address) : α :=
  if p.1 < cols ∧ p.2 < n then t.getD (Nat.pair p.1 p.2) (init p) else default

private def denseTable (n cols : ℕ) (init : Address → α)
    (t : Table α) : Array (Array α) :=
  (Array.range cols).map fun i =>
    (Array.range n).map fun j => t.getD (Nat.pair i j) (init (i, j))

private theorem materialize_read [Inhabited α] (n cols : ℕ) (init : Address → α)
    (t : Table α) (p : Address) :
    ((denseTable n cols init t)[p.1]!)[p.2]! = read n cols init t p := by
  by_cases hc : p.1 < cols
  · by_cases hr : p.2 < n <;> simp [denseTable, read, hc, hr]
  · simp [denseTable, read, hc]
    rfl

private theorem materialize_insert (n cols : ℕ) (init : Address → α)
    (t : Table α) (p : Address) (a : α) :
    denseTable n cols init (t.write p a) =
      (denseTable n cols init t).modify p.1 (·.set! p.2 a) := by
  apply Array.ext
  · simp [denseTable]
  · intro i hi hi'
    have hsrc : i < (denseTable n cols init t).size := by
      simpa [denseTable] using hi
    by_cases h : i = p.1
    · subst i
      simp only [Array.getElem_modify_self]
      apply Array.ext
      · simp [denseTable]
      · intro j hj hj'
        have hjn : j < n := by simpa [denseTable] using hj
        by_cases he : j = p.2
        · subst j
          simp [denseTable, Table.write, Array.set!]
        · have hb : j < (denseTable n cols init t)[p.1].size := by
            simpa [denseTable] using hjn
          simp only [Array.set!, Array.getElem_setIfInBounds_ne hb (Ne.symm he)]
          simp [denseTable, Table.write, Std.TreeMap.getD_insert, Ne.symm he]
    · rw [Array.getElem_modify_of_ne (Ne.symm h)]
      apply Array.ext
      · simp [denseTable]
      · intro j hj hj'
        simp [denseTable, Table.write, Std.TreeMap.getD_insert, Ne.symm h]

structure State where
  private mk ::
  mapping : Table Address := ∅
  aux : Table Address := ∅
  sizes : Table ℕ := ∅

private def State.materialize (n cols : ℕ) (s : State) : Asm where
  mapping := denseTable n cols id s.mapping
  aux := denseTable n cols id s.aux
  sizes := denseTable n cols (fun _ => 1) s.sizes

private theorem State.read_mapping (n cols : ℕ) (s : State) (p : Address) :
    Asm.getPair (s.materialize n cols).mapping p = read n cols id s.mapping p :=
  materialize_read n cols id _ p

private theorem State.read_aux (n cols : ℕ) (s : State) (p : Address) :
    Asm.getPair (s.materialize n cols).aux p = read n cols id s.aux p :=
  materialize_read n cols id _ p

private theorem State.read_sizes (n cols : ℕ) (s : State) (p : Address) :
    Asm.getNat (s.materialize n cols).sizes p = read n cols (fun _ => 1) s.sizes p :=
  materialize_read n cols _ _ p

private def State.setMapping (s : State) (p : Address) (a : Address) : State :=
  { s with mapping := s.mapping.write p a }

private def State.setSize (s : State) (p : Address) (a : ℕ) : State :=
  { s with sizes := s.sizes.write p a }

private theorem State.materialize_setMapping (n cols : ℕ) (s : State) (p : Address)
    (a : Address) :
    (s.setMapping p a).materialize n cols =
      { s.materialize n cols with mapping := Asm.setPair (s.materialize n cols).mapping p a } := by
  simp [State.setMapping, State.materialize, Asm.setPair, materialize_insert]

private theorem State.materialize_setSize (n cols : ℕ) (s : State) (p : Address) (a : ℕ) :
    (s.setSize p a).materialize n cols =
      { s.materialize n cols with sizes := Asm.setNat (s.materialize n cols).sizes p a } := by
  simp [State.setSize, State.materialize, Asm.setNat, materialize_insert]

private theorem empty_materialize (n cols : ℕ) :
    State.materialize n cols {} = Asm.new n cols := by
  simp [State.materialize, denseTable, Asm.new, Asm.initCol, Array.map_const']

private def State.repoint (n cols : ℕ) (s : State) : ℕ → Address → Address → Address → State
  | 0, _, _, _ => s
  | fuel + 1, i, tgt, stop =>
    let s' := { s with aux := s.aux.write i tgt }
    let next := read n cols id s.mapping i
    if next == stop then s' else s'.repoint n cols fuel next tgt stop

private theorem State.materialize_repoint (n cols : ℕ) (s : State) (fuel : ℕ)
    (i tgt stop : Address) :
    (s.repoint n cols fuel i tgt stop).materialize n cols =
      (s.materialize n cols).repoint fuel i tgt stop := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ fuel ih =>
    have hset : State.materialize n cols {s with aux := s.aux.write i tgt} =
        {s.materialize n cols with aux := Asm.setPair (s.materialize n cols).aux i tgt} := by
      simp [State.materialize, Asm.setPair, materialize_insert]
    simp only [State.repoint, Asm.repoint, State.read_mapping]
    split
    · exact hset
    · rw [ih, hset]

private def State.copy (n cols : ℕ) (s : State) (lp rp : Address) : State :=
  let leftRep := read n cols id s.aux lp
  let rightRep := read n cols id s.aux rp
  if leftRep == rightRep then s else
    let size := read n cols (fun _ => 1) s.sizes
    let smaller := size leftRep < size rightRep
    let leftCycle := if smaller then rightRep else leftRep
    let rightCycle := if smaller then leftRep else rightRep
    let s1 := s.setSize leftCycle (size leftCycle + size rightCycle)
    let s2 := s1.repoint n cols (n * cols) rightCycle leftCycle rightCycle
    let image := read n cols id s2.mapping
    (s2.setMapping lp (image rp)).setMapping rp (image lp)

private theorem State.materialize_copy (n cols : ℕ) (s : State) (lp rp : Address) :
    (s.copy n cols lp rp).materialize n cols =
      (s.materialize n cols).copy (n * cols) lp.1 lp.2 rp.1 rp.2 := by
  obtain ⟨lc, lr⟩ := lp
  obtain ⟨rc, rr⟩ := rp
  simp only [State.copy, Asm.copy, Asm.merge, State.read_aux, State.read_sizes,
    ← State.materialize_setSize, ← State.materialize_repoint, State.read_mapping]
  split
  · rfl
  · simp only [State.materialize_setMapping]

/-- Replay the ordered copy list without materializing dense intermediate assemblies. -/
def replay (n cols : ℕ) (copies : List (ℕ × ℕ × ℕ × ℕ)) : State :=
  copies.foldl (fun s (lc, lr, rc, rr) => s.copy n cols (lc, lr) (rc, rr)) {}

/-- Read the image of a cell after the sparse replay. -/
def image (n cols : ℕ) (s : State) (p : Address) : Address := read n cols id s.mapping p

private theorem materialize_fold (n cols : ℕ) (s : State) (copies : List (ℕ × ℕ × ℕ × ℕ)) :
    (copies.foldl (fun st (lc, lr, rc, rr) => st.copy n cols (lc, lr) (rc, rr)) s).materialize n cols =
      copies.foldl (fun st (lc, lr, rc, rr) => st.copy (n * cols) lc lr rc rr)
        (s.materialize n cols) := by
  induction copies generalizing s with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨lc, lr, rc, rr⟩ := p
      simp only [List.foldl_cons, ih, State.materialize_copy]

/-- The sparse image is the production assembly's image at every cell. -/
theorem image_eq (n cols : ℕ) (copies : List (ℕ × ℕ × ℕ × ℕ)) (p : Address) :
    image n cols (replay n cols copies) p = Asm.getPair (runAssembly n cols copies) p := by
  have h : ((replay n cols copies).materialize n cols).mapping = runAssembly n cols copies := by
    rw [replay, materialize_fold, empty_materialize, runAssembly]
  rw [← h]
  exact (State.read_mapping n cols _ p).symm

end Zcash.Snark.Keygen.PermutationRowsReplay
