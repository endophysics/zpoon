module

public import Zcash.Pools.Sprout.Circuit.PathSelect

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.PathImplementation

open Zcash.Pools.Sapling.Circuit.R1CS

set_option maxRecDepth 4096

def flagRow (value : LC) (enforce : Bit) : Constraint :=
  ⟨value, lcSub [⟨.primary 0, 1⟩] enforce.lc, []⟩

def rootRow (anchor cur : Vector Bit 256) (enforce : Bit) (i : Fin 256) : Constraint :=
  ⟨lcSub cur[i].lc anchor[i].lc, enforce.lc, []⟩

def rootPrefix (anchor cur : Vector Bit 256) (enforce : Bit) :
    (n : Nat) → n ≤ 256 → Program Unit
  | 0, _ => pure ()
  | n + 1, hn => do
    rootPrefix anchor cur enforce n (by omega)
    emit (rootRow anchor cur enforce ⟨n, by omega⟩)

def rootChecks (anchor cur : Vector Bit 256) (enforce : Bit) : Program Unit :=
  rootPrefix anchor cur enforce 256 le_rfl

theorem rootChecks_shape (anchor cur : Vector Bit 256) (enforce : Bit) :
    Program.ShapeEq (rootChecks anchor cur enforce) (rootChecks anchor cur enforce) := by
  have go (n : Nat) (hn : n ≤ 256) :
      Program.ShapeEq (rootPrefix anchor cur enforce n hn) (rootPrefix anchor cur enforce n hn) := by
    induction n with
    | zero => exact Program.ShapeEq.pure _
    | succ n ih =>
      exact (ih (by omega)).bind fun _ => Program.ShapeEq.emit _
  exact go 256 le_rfl

theorem flagRow_inBounds {s : Build} (value : LC) (flag : Bit)
    (h1 : s.InBounds (.primary 0)) (hb : flag.InBounds s)
    (hv : value.InBounds s.primaryCount s.auxCount) :
    (flagRow value flag).InBounds s.primaryCount s.auxCount :=
  ⟨hv, lcSub_inBounds (fun t h => by
      have e : t = ⟨.primary 0, 1⟩ := by simpa using h
      rw [e]
      exact h1) (flag.lc_inBounds s h1 hb), fun _ h => nomatch h⟩

private theorem rootRow_inBounds {s : Build} {anchor cur : Vector Bit 256} {flag : Bit}
    (h1 : s.InBounds (.primary 0)) (ha : BitsBounds s anchor) (hc : BitsBounds s cur)
    (hf : flag.InBounds s) (i : Fin 256) :
    (rootRow anchor cur flag i).InBounds s.primaryCount s.auxCount :=
  ⟨lcSub_inBounds (cur[i].lc_inBounds s h1 (hc i)) (anchor[i].lc_inBounds s h1 (ha i)),
    flag.lc_inBounds s h1 hf, fun _ h => nomatch h⟩

theorem flagRow_holds (get : Lookup) (h1 : get (.primary 0) = 1) (value : LC)
    (flag : Bit) (hf : flag.Valid get) :
    (flagRow value flag).Holds get ↔ (value.eval get ≠ 0 → flag.read get = true) := by
  unfold flagRow Constraint.Holds
  rw [eval_lcSub, Bit.eval_lc _ _ h1, hf]
  cases flag.read get <;> simp [h1, Zcash.Pools.Sapling.Circuit.bit]

theorem rootRow_holds (get : Lookup) (h1 : get (.primary 0) = 1)
    (anchor cur : Vector Bit 256) (flag : Bit) (i : Fin 256)
    (ha : BitsValid get anchor) (hc : BitsValid get cur) (hf : flag.Valid get) :
    (rootRow anchor cur flag i).Holds get ↔
      (flag.read get = true → cur[i].read get = anchor[i].read get) := by
  unfold rootRow Constraint.Holds
  rw [eval_lcSub, Bit.eval_lc _ _ h1, Bit.eval_lc _ _ h1, Bit.eval_lc _ _ h1, ha i, hc i, hf]
  cases flag.read get <;> cases cur[i].read get <;> cases anchor[i].read get <;>
    simp [Zcash.Pools.Sapling.Circuit.bit]

structure CheckSpec (s : Build) (p : Program Unit) (valid : Lookup → Prop) : Prop where
  verified : Program.Verified s p valid (fun _ g => valid g)
  rows : ∀ get, (p.run s).2.RowsHold get ↔ s.RowsHold get ∧ valid get
  assignment : (p.run s).2.assignment = s.assignment

theorem rootPrefix_spec (s : Build) (hw : s.system.WellFormed)
    (anchor cur : Vector Bit 256) (flag : Bit)
    (ha : BitsBounds s anchor) (hc : BitsBounds s cur) (hf : flag.InBounds s)
    (n : Nat) (hn : n ≤ 256) :
    CheckSpec s (rootPrefix anchor cur flag n hn)
      (fun g => ∀ i : Fin n, (rootRow anchor cur flag (i.castLE hn)).Holds g) := by
  induction n with
  | zero =>
    exact ⟨Program.Verified.pure (fun _ h => h), fun get => ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, And.left⟩, rfl⟩
  | succ n ih =>
    let p := rootPrefix anchor cur flag n (by omega)
    let t := (p.run s).2
    let row := rootRow anchor cur flag ⟨n, by omega⟩
    have prev := ih (by omega)
    have ext := prev.verified.extends
    have ht := prev.verified.scoped hw
    have scope := rootRow_inBounds ht.1 (bitsBounds_mono ext ha) (bitsBounds_mono ext hc) (hf.mono ext)
      (⟨n, by omega⟩ : Fin 256)
    change CheckSpec s (p >>= fun _ => emit row) _
    have rows (g : Lookup) : (t.pushRow row).RowsHold g ↔ s.RowsHold g ∧
        ∀ i : Fin (n + 1), (rootRow anchor cur flag (i.castLE hn)).Holds g := by
      rw [Build.rowsHold_pushRow, prev.rows]
      constructor
      · intro ⟨⟨hs, hp⟩, hr⟩
        refine ⟨hs, fun i => ?_⟩
        by_cases hi : i.val < n
        · exact hp ⟨i.val, hi⟩
        · have ei : (i.castLE hn : Fin 256) = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
          rw [ei]
          exact hr
      · intro ⟨hs, hr⟩
        exact ⟨⟨hs, fun i => hr i.castSucc⟩, hr (Fin.last n)⟩
    have emitVer := Program.emit_verified t row scope
    refine ⟨⟨?_, prev.verified.fits, (fun h => emitVer.scoped (prev.verified.scoped h)), ?_, ?_⟩,
      rows, prev.assignment⟩
    · exact ⟨ext.primary, ext.aux, ext.rows.trans emitVer.extends.rows, ext.agrees⟩
    · exact fun g _ hr _ => ((rows g).mp hr).2
    · intro _ hs hrs hp
      change (t.pushRow row).Fits ∧ (t.pushRow row).RowsHold (t.pushRow row).assignment.get ∧
        ∀ i : Fin (n + 1), (rootRow anchor cur flag (i.castLE hn)).Holds (t.pushRow row).assignment.get
      have ha' : (t.pushRow row).assignment = s.assignment := prev.assignment
      refine ⟨prev.verified.fits hs, ?_, ?_⟩
      · rw [ha']
        exact (rows _).mpr ⟨hrs, hp⟩
      · rw [ha']
        exact hp

theorem rootPrefix_primaryCount (s : Build) (anchor cur : Vector Bit 256) (flag : Bit)
    (n : Nat) (hn : n ≤ 256) :
    ((rootPrefix anchor cur flag n hn).run s).2.primaryCount = s.primaryCount := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (by omega)

end Zcash.Pools.Sprout.Circuit.PathImplementation
