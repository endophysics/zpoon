module

public import Zcash.Pools.Sapling.Circuit.WitnessPatch
public import Zcash.Pools.Sapling.Circuit.GadgetMul
public import Zcash.Pools.Sapling.Circuit.SystemPorts

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows WitnessPatch
open Zcash.Pools.Sapling.Circuit.System (RowFragment)

/-- The state of a left-to-right constructor, using the final array layout
    from the beginning. A patch cannot overwrite anything already emitted. -/
abbrev Tape := Assignment

namespace Tape

def start (k : SaplingCircuitKind) (i : k.Inputs) : Tape := Assignment.forInput k i #[]

def next (s : Tape) : Nat := s.aux.size

def push (s : Tape) (values : Array Fr) : Tape := { s with aux := s.aux ++ values }

@[simp] theorem next_start (k : SaplingCircuitKind) (i : k.Inputs) : (start k i).next = 0 := rfl

@[simp] theorem next_push (s : Tape) (ws : Array Fr) : (s.push ws).next = s.next + ws.size := by
  simp [next, push]

@[simp] theorem primary_start (k : SaplingCircuitKind) (i : k.Inputs) :
    (start k i).publicInputs = k.primary i := Assignment.publicInputs_forInput ..

@[simp] theorem primary_push (s : Tape) (ws : Array Fr) :
    (s.push ws).publicInputs = s.publicInputs := rfl

/-- Values represented in the state have exactly the semantics of overlay;
    outside the full prefix both views continue to read zero. -/
theorem get_push (s : Tape) (ws : Array Fr) : (s.push ws).get = overlay s.get s.next ws := by
  funext v
  cases v with
  | primary j => rfl
  | aux j =>
    by_cases h : j < s.next
    · rw [overlay_aux_below _ _ _ h]
      change (s.aux ++ ws)[j]?.getD 0 = s.aux[j]?.getD 0
      rw [Array.getElem?_eq_getElem (by simp [next] at h; simp; omega),
        Array.getElem?_eq_getElem (by exact h), Array.getElem_append_left (by exact h)]
    · have h' : s.next ≤ j := Nat.le_of_not_gt h
      by_cases hin : j < s.next + ws.size
      · rw [overlay_aux_inside _ _ _ h' hin]
        change (s.aux ++ ws)[j]?.getD 0 = _
        rw [Array.getElem?_eq_getElem (by simpa [next] using hin), Array.getElem_append_right h']
        rfl
      · rw [overlay_aux_above _ _ _ (by omega)]
        change (s.aux ++ ws)[j]?.getD 0 = s.aux[j]?.getD 0
        rw [Array.getElem?_eq_none (by simpa [next] using Nat.le_of_not_gt hin), Array.getElem?_eq_none h']

structure Extends (s t : Tape) : Prop where
  next_le : s.next ≤ t.next
  get_eq : ∀ v, Before s.next v → t.get v = s.get v

theorem Extends.refl (s : Tape) : s.Extends s := ⟨le_rfl, fun _ _ => rfl⟩

theorem Extends.trans {s t u : Tape} (h : s.Extends t) (h' : t.Extends u) : s.Extends u :=
  ⟨h.next_le.trans h'.next_le, fun v hv => (h'.get_eq v (before_mono h.next_le hv)).trans (h.get_eq v hv)⟩

theorem push_extends (s : Tape) (ws : Array Fr) : s.Extends (s.push ws) := by
  refine ⟨by simp, ?_⟩
  rw [get_push]
  exact fun _ hv => overlay_before s.get s.next ws hv

theorem Extends.onRows {s t : Tape} (h : s.Extends t) {rows : List Constraint} (hr : RowsBefore s.next rows)
    (hs : Holds s.get rows) : Holds t.get rows := by
  intro r hm
  obtain ⟨a,b,c⟩ := hr r hm
  simpa only [Constraint.Holds, LC.eval_congr_on _ _ _ (fun x hx => h.get_eq _ (a _ hx)),
    LC.eval_congr_on _ _ _ (fun x hx => h.get_eq _ (b _ hx)),
    LC.eval_congr_on _ _ _ (fun x hx => h.get_eq _ (c _ hx))] using hs r hm

theorem Extends.onPoint {s t : Tape} (h : s.Extends t) {w : XY} {p : Statement.Jubjub.Affine}
    (hx : Before s.next w.x) (hy : Before s.next w.y) (hp : Reads s.get w p) : Reads t.get w p :=
  ⟨(h.get_eq w.x hx).trans hp.1, (h.get_eq w.y hy).trans hp.2⟩

/-- Rows proved at an earlier allocation are retained when later patches are
    appended. This records a proof invariant, not an executable row checker. -/
structure Checked (s : Tape) (fragments : List RowFragment) : Prop where
  before : ∀ f ∈ fragments, RowsBefore s.next f.rows
  holds : ∀ f ∈ fragments, Holds s.get f.rows

theorem Checked.nil (s : Tape) : s.Checked [] := ⟨by simp, by simp⟩

theorem Checked.single (s : Tape) (f : RowFragment) (hb : RowsBefore s.next f.rows)
    (h : Holds s.get f.rows) : s.Checked [f] :=
  ⟨fun _ hf => (List.mem_singleton.mp hf).symm ▸ hb, fun _ hf => (List.mem_singleton.mp hf).symm ▸ h⟩

theorem Checked.append {s : Tape} {fs gs : List RowFragment} (h : s.Checked fs) (g : s.Checked gs) :
    s.Checked (fs ++ gs) :=
  ⟨fun f hf => (List.mem_append.mp hf).elim (h.before f) (g.before f),
    fun f hf => (List.mem_append.mp hf).elim (h.holds f) (g.holds f)⟩

theorem Checked.extend {s t : Tape} {fs : List RowFragment} (h : s.Checked fs) (e : s.Extends t) :
    t.Checked fs :=
  ⟨fun f hf => rowsBefore_mono e.next_le (h.before f hf),
    fun f hf => e.onRows (h.before f hf) (h.holds f hf)⟩

theorem Checked.push {s : Tape} {fs gs : List RowFragment} (h : s.Checked fs) {vals : Array Fr}
    (g : (s.push vals).Checked gs) : (s.push vals).Checked (fs ++ gs) :=
  (h.extend (push_extends s vals)).append g

end Tape
end Zcash.Pools.Sapling.Circuit.WitnessConstruction
