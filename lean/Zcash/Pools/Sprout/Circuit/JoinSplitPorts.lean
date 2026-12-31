module

public import Zcash.Pools.Sprout.Circuit.Packing
public import Zcash.Pools.Sprout.Circuit.Program

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit
open Zcash.Pools.Sapling.Circuit.R1CS

def packRows (bits : List LC) : List Nat → Program Unit
  | [] => pure ()
  | i :: is => do
    let row := multipackRow i bits
    let _ ← allocPrimary row.a.eval
    emit row
    packRows bits is

def densityRows : List Nat → Program Unit
  | [] => pure ()
  | i :: is => do
    emit ⟨[⟨.primary i, 1⟩], [], []⟩
    densityRows is

/-- The selected packer changes only the primary namespace, appending one
callback and its exact constraint per explicit input, in synthesis order. -/
theorem packRows_state (s : Build) (bits : List LC) (indices : List Nat) :
    let t := ((packRows bits indices).run s).2
    t.primaryCount = s.primaryCount + indices.length ∧ t.auxCount = s.auxCount ∧
      t.rows.toList = s.rows.toList ++ indices.map (fun i => multipackRow i bits) ∧
      t.allocations.toList = s.allocations.toList ++
        indices.map (fun i => .primary (multipackRow i bits).a.eval) := by
  induction indices generalizing s with
  | nil => simp only [packRows, Program.run_pure, List.length_nil, Nat.add_zero, List.map_nil,
      List.append_nil, and_self]
  | cons i is ih =>
    let t := (s.pushPrimary (multipackRow i bits).a.eval).pushRow (multipackRow i bits)
    have run : (packRows bits (i :: is)).run s = (packRows bits is).run t := rfl
    obtain ⟨hp, ha, hr, hw⟩ := ih t
    simp only [run, hp, ha, hr, hw]
    simp [t, Build.pushPrimary, Build.pushRow, List.append_assoc]
    omega

theorem packRows_primaryCount_add (s : Build) (bits : List LC) (indices : List Nat) :
    ((packRows bits indices).run s).2.primaryCount = s.primaryCount + indices.length :=
  (packRows_state s bits indices).1

theorem packRows_primaryCount (s : Build) (bits : List LC) (count : s.primaryCount = 1) :
    ((packRows bits (List.range 9)).run s).2.primaryCount = 10 := by
  rw [(packRows_state s bits _).1, count, List.length_range]

/-- Exact location of an emitted packing row, relative to the prior prefix. -/
theorem packRows_rowAt (s : Build) (bits : List LC) (indices : List Nat) (j : Nat)
    (hj : j < indices.length) :
    ((packRows bits indices).run s).2.rows[s.rows.size + j]? = some (multipackRow indices[j] bits) := by
  rw [← Array.getElem?_toList, (packRows_state s bits indices).2.2.1, List.getElem?_append_right (by simp)]
  simp [hj]

/-- The emitted rows can be recovered from any satisfying valuation of this
state or a later extension, independently of the allocation callbacks. -/
theorem packRows_row (s : Build) (bits : List LC) (indices : List Nat) (get : Lookup)
    (holds : ((packRows bits indices).run s).2.RowsHold get) (i : Nat) (hi : i ∈ indices) :
    (multipackRow i bits).Holds get := by
  apply holds
  rw [(packRows_state s bits indices).2.2.1]
  exact List.mem_append.mpr (.inr (List.mem_map_of_mem hi))

private theorem weightedTerms_scope (p n : Nat) (bits : List LC)
    (scope : ∀ l ∈ bits, l.InBounds p n) (coeff : Fr) :
    (weightedTerms coeff bits).InBounds p n := by
  induction bits generalizing coeff with
  | nil => simp [weightedTerms, LC.InBounds]
  | cons lc rest ih =>
    intro term mem
    simp only [weightedTerms, List.mem_append, Blake.scale, List.mem_map] at mem
    rcases mem with ⟨old, h, rfl⟩ | h
    · exact scope lc (by simp) old h
    · exact ih (fun l hl => scope l (List.mem_cons_of_mem _ hl)) _ term h

private theorem packLeft_scope (s : Build) (bits : List LC) (i : Nat)
    (scope : ∀ l ∈ bits, l.InBounds s.primaryCount s.auxCount) :
    (multipackRow i bits).a.InBounds s.primaryCount s.auxCount :=
  weightedTerms_scope _ _ _ (fun l hl => scope l (List.mem_of_mem_drop (List.mem_of_mem_take hl))) _

private theorem packRows_verified_from (n : Nat) (s : Build) (bits : List LC) (start : Nat)
    (count : s.primaryCount = start + 1) (scope : ∀ l ∈ bits, l.InBounds s.primaryCount s.auxCount) :
    Program.Verified s (packRows bits (List.range' start n)) (fun _ => True)
      (fun _ get => ∀ i ∈ List.range' start n, (multipackRow i bits).Holds get) := by
  induction n generalizing s start with
  | zero =>
    exact Program.Verified.pure (by simp)
  | succ n ih =>
    let row := multipackRow start bits
    let u := s.pushPrimary row.a.eval
    let t := u.pushRow row
    have su : s.Extends u := s.extends_pushPrimary row.a.eval
    have ut : u.Extends t := u.extends_pushRow row
    have st : s.Extends t := ⟨su.primary, su.aux, su.rows.trans ut.rows, su.agrees⟩
    have ft (hs : s.Fits) : t.Fits := Build.fits_pushPrimary hs row.a.eval
    have left : row.a.InBounds s.primaryCount s.auxCount := packLeft_scope s bits start scope
    have rowBounds : row.InBounds u.primaryCount u.auxCount := by
      refine ⟨fun v hv => su.inBounds (left v hv), ?_, ?_⟩
      · intro v hv
        change v ∈ ([⟨.primary 0, 1⟩] : LC) at hv
        obtain rfl := List.mem_singleton.mp hv
        change 0 < s.primaryCount + 1
        omega
      · intro v hv
        change v ∈ ([⟨.primary (start + 1), 1⟩] : LC) at hv
        obtain rfl := List.mem_singleton.mp hv
        change start + 1 < s.primaryCount + 1
        omega
    have next := ih t (start + 1) (by change s.primaryCount + 1 = start + 1 + 1; omega)
      (fun lc hl v hv => st.inBounds (scope lc hl v hv))
    refine ⟨⟨st.primary.trans next.extends.primary, st.aux.trans next.extends.aux,
      st.rows.trans next.extends.rows, fun hs v hv =>
        (st.agrees hs v hv).trans (next.extends.agrees (ft hs) v (st.inBounds hv))⟩,
      next.fits ∘ ft, ?_, ?_, ?_⟩
    · intro hw
      exact next.scoped (Build.scoped_pushRow (Build.scoped_pushPrimary hw row.a.eval) rowBounds)
    · intro get _ holds _ i hi
      exact packRows_row s bits _ get holds i hi
    · intro hw hs held _
      have hu : u.Fits := ft hs
      have eval := Build.lc_agrees (su.agrees hs) left
      have port : u.assignment.get (.primary (start + 1)) = row.a.eval s.assignment.get := by
        rw [← count]
        exact Build.get_pushPrimary hs row.a.eval
      have rowHolds : row.Holds u.assignment.get := by
        change row.a.eval u.assignment.get * LC.eval u.assignment.get [⟨.primary 0, 1⟩] =
          LC.eval u.assignment.get [⟨.primary (start + 1), 1⟩]
        simp only [LC.eval_cons, Blake.eval_nil, one_mul, add_zero, hu.one, mul_one, ← eval, port]
      have tHolds : t.RowsHold t.assignment.get := (Build.rowsHold_pushRow u row _).mpr
        ⟨(Build.rows_agree (su.agrees hs) hw).mp held, rowHolds⟩
      obtain ⟨fit, holds, _⟩ := next.complete
        (Build.scoped_pushRow (Build.scoped_pushPrimary hw row.a.eval) rowBounds) (ft hs) tHolds trivial
      exact ⟨fit, holds, fun i hi => packRows_row s bits _ _ holds i hi⟩

/-- In the selected run, the current primary count is one before packing.
Each callback computes its row's LC from already allocated wires. This
suffices to satisfy every emitted packing equation on the actual run. -/
theorem packRows_verified (s : Build) (bits : List LC) (count : s.primaryCount = 1)
    (scope : ∀ l ∈ bits, l.InBounds s.primaryCount s.auxCount) :
    Program.Verified s (packRows bits (List.range 9)) (fun _ => True)
      (fun _ get => ∀ row : Nat, row < 9 → (multipackRow row bits).Holds get) := by
  rw [List.range_eq_range']
  exact (packRows_verified_from 9 s bits 0 count scope).mono (fun _ h => h)
    (fun _ _ holds i hi => holds i (List.mem_range'_1.mpr ⟨Nat.zero_le _, hi⟩))

private def densityRow (i : Nat) : Constraint := ⟨[⟨.primary i, 1⟩], [], []⟩

/-- The phase-2 density suffix preserves both wire namespaces and the entire
allocation trace. It emits only the indicated `input * 0 = 0` constraints. -/
theorem densityRows_state (s : Build) (indices : List Nat) :
    let t := ((densityRows indices).run s).2
    t.primaryCount = s.primaryCount ∧ t.auxCount = s.auxCount ∧
      t.rows.toList = s.rows.toList ++ indices.map (fun i => ⟨[⟨.primary i, 1⟩], [], []⟩) ∧
      t.allocations = s.allocations := by
  induction indices generalizing s with
  | nil => simp only [densityRows, Program.run_pure, List.map_nil, List.append_nil, and_self]
  | cons i is ih =>
    let t := s.pushRow (densityRow i)
    have run : (densityRows (i :: is)).run s = (densityRows is).run t := rfl
    obtain ⟨hp, ha, hr, hw⟩ := ih t
    simp only [run, hp, ha, hr, hw]
    simp [t, densityRow, Build.pushRow, List.append_assoc]

theorem densityRows_primaryCount (s : Build) (indices : List Nat) :
    ((densityRows indices).run s).2.primaryCount = s.primaryCount :=
  (densityRows_state s indices).1

private theorem densityRows_verified_indices (s : Build) (indices : List Nat)
    (scope : ∀ i ∈ indices, i < s.primaryCount) :
    Program.Verified s (densityRows indices) (fun _ => True) (fun _ _ => True) := by
  induction indices generalizing s with
  | nil => exact Program.Verified.pure (fun _ h => h)
  | cons i is ih =>
    let r := densityRow i
    have h : r.InBounds s.primaryCount s.auxCount := by
      simp [r, densityRow, Constraint.InBounds, LC.InBounds, Var.InBounds, scope i (by simp)]
    have first : Program.Verified s (emit r) (fun _ => True) (fun _ _ => True) :=
      (Program.emit_verified s r h).mono (fun get _ => by simp [r, densityRow, Constraint.Holds])
        (fun _ _ _ => trivial)
    exact first.bind (ih (s.pushRow r) (fun j hj => scope j (List.mem_cons_of_mem _ hj)))

/-- All ten density rows, including the implicit-one slot, are well scoped and
impose no new equality on the primary vector. -/
theorem densityRows_verified (s : Build) (count : s.primaryCount = 10) :
    Program.Verified s (densityRows (List.range 10)) (fun _ => True) (fun _ _ => True) :=
  densityRows_verified_indices s _ (fun i hi => by rwa [count, ← List.mem_range])

end Zcash.Pools.Sprout.Circuit.JoinSplit
