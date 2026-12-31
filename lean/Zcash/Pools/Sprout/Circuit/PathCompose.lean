module

public import Zcash.Pools.Sprout.Circuit.PathLayer

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.Blake (fromBits fromBits_get)
open PathImplementation
open Zcash.Types Zcash.Primitives.Sha256.Fips

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

attribute [local irreducible] selectPairs pairBlock rootPrefix

variable (hash : BlockCircuit)

/-- Synthesis has the same ordered rows and returns the same wires for every
choice of sibling bytes, position bits and enforcement flag. -/
theorem pathProgramWith_shape (anchor leaf : Vector Bit 256) (value : LC)
    (sib sib' : Fin 29 → Vector Bool 256) (pos pos' : Fin 29 → Bool) (flag flag' : Bool) :
    Program.ShapeEq (pathProgramWith hash.program anchor leaf value sib pos flag)
      (pathProgramWith hash.program anchor leaf value sib' pos' flag') := by
  have stages : Program.ShapeEq (pathPrefix hash.program leaf sib pos flag) (pathPrefix hash.program leaf sib' pos' flag') :=
    (layerProgram_shape hash leaf sib sib' pos pos' 29 (by decide)).bind fun layers =>
      (Bit.alloc_shape _ _).bind fun enforce => Program.ShapeEq.pure (layers, enforce)
  exact stages.bind fun p =>
    (Program.ShapeEq.emit (flagRow value p.2)).bind fun _ =>
      (rootChecks_shape anchor p.1.cur p.2).bind fun _ => Program.ShapeEq.pure _

attribute [local irreducible] layerProgram

private theorem readPath_layerRoot (get : Lookup) (leaf : Vector Bit 256)
    (w : Layers 29) (flag : Bit) :
    (readPath get (pathPorts (w, flag))).root (readHash get leaf) =
      layerRoot get leaf w.path := by
  let path := readPath get (pathPorts (w, flag))
  have h : w.path.toList.map (stepValue get) =
      (List.finRange 29).map (fun i => (path.position.val.testBit i.val, path.siblings[i])) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < 29 := by simpa using hi
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_finRange]
    let j : Fin 29 := ⟨i, hi'⟩
    let ports := pathPorts (w, flag)
    have hpos := (readPath_position get ports j).trans
      (congrArg (Bit.read get) (pathPorts_position (w, flag) j))
    have hsib := (readPath_sibling get ports j).trans
      (congrArg (readHash get) (pathPorts_sibling (w, flag) j))
    exact Prod.ext hpos.symm hsib.symm
  rw [layerRoot, h, List.foldl_map]
  rfl

private theorem path_position_eq {path other : Statement.AuthenticationPath}
    (h : ∀ i : Fin 29, path.position.val.testBit i.val = other.position.val.testBit i.val) :
    path.position = other.position := by
  let a : BitVec 29 := ⟨path.position⟩
  let b : BitVec 29 := ⟨other.position⟩
  have hab : a = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
    exact h ⟨i, hi⟩
  exact congrArg BitVec.toFin hab

private theorem path_eq {path other : Statement.AuthenticationPath}
    (hs : path.siblings = other.siblings) (hp : path.position = other.position) : path = other := by
  cases path
  cases other
  cases hs
  cases hp
  rfl

private structure PrefixSpec (s : Build) (leaf : Vector Bit 256)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) : Prop where
  verified : Program.Verified s (pathPrefix hash.program leaf sib pos flag) (fun g => BitsValid g leaf)
    (fun p g => LayerHolds g leaf p.1 ∧ p.2.Valid g)
  bounds : let run := (pathPrefix hash.program leaf sib pos flag).run s
    LayerBounds run.2 run.1.1 ∧ run.1.2.InBounds run.2
  reads : s.Fits →
    let run := (pathPrefix hash.program leaf sib pos flag).run s
    run.1.2.read run.2.assignment.get = flag ∧
    ∀ i : Fin 29, run.1.1.path[i].1.read run.2.assignment.get = pos i ∧
      readWord run.2.assignment.get run.1.1.path[i].2 = sib i

private theorem prefixSpec (s : Build) (hw : s.system.WellFormed) (leaf : Vector Bit 256)
    (hl : BitsBounds s leaf) (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    PrefixSpec hash s leaf sib pos flag := by
  let p := layerProgram hash.program leaf sib pos 29 (by decide)
  let w := (p.run s).1
  let t := (p.run s).2
  have layers := layerSpec hash s hw leaf hl sib pos 29 (by decide)
  have he := Bit.alloc_verified t (fun _ => flag)
  have hlt : BitsBounds t leaf := bitsBounds_mono layers.verified.extends hl
  have hwt : LayerBounds t w := layers.bounds
  have framed := (he.frame (q := fun g => LayerHolds g leaf w)
    (fun _ _ h hq => layerHolds_agrees h hlt hwt hq)).mono
      (pre' := fun g => LayerHolds g leaf w) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
  refine ⟨layers.verified.bind (framed.bind (Program.Verified.pure (fun _ h => ⟨h.2, h.1⟩))),
    ⟨layerBounds_mono he.extends hwt, Bit.alloc_inBounds t _⟩, ?_⟩
  intro hs
  have ht := layers.verified.fits hs
  have agree := he.extends.agrees ht
  refine ⟨Bit.alloc_read t _ ht, fun i => ?_⟩
  let next := ((Bit.alloc fun _ => flag).run t).2
  have hr : w.path[i].1.read t.assignment.get = pos i ∧ readWord t.assignment.get w.path[i].2 = sib i :=
    layers.reads i hs
  change w.path[i].1.read next.assignment.get = pos i ∧ w.path[i].2.map (Bit.read next.assignment.get) = sib i
  rw [← read_agrees agree (hwt.2 i).1, ← readBits_agrees agree (hwt.2 i).2]
  exact hr

private theorem rootRows_holds (get : Lookup) (h1 : get (.primary 0) = 1)
    (anchor cur : Vector Bit 256) (flag : Bit)
    (ha : BitsValid get anchor) (hc : BitsValid get cur) (hf : flag.Valid get) :
    (∀ i, (rootRow anchor cur flag i).Holds get) ↔
      (flag.read get = true → readHash get cur = readHash get anchor) := by
  constructor
  · intro hs hflag
    apply congrArg decodeHash
    ext i hi
    simpa [readWord] using (rootRow_holds get h1 anchor cur flag ⟨i, hi⟩ ha hc hf).mp
      (hs ⟨i, hi⟩) hflag
  · intro hs i
    apply (rootRow_holds get h1 anchor cur flag i ha hc hf).mpr
    intro hflag
    have h := congrArg (fun x => (hashWord x)[i]) (hs hflag)
    simpa [readWord] using h

private def suppliedPath (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool) :
    Statement.AuthenticationPath :=
  ⟨Vector.ofFn (decodeHash ∘ sibling), (fromBits position).toFin⟩

private theorem suppliedPath_sibling (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (i : Fin 29) :
    (suppliedPath sib pos).siblings[i] = decodeHash (sib i) := by
  change (Vector.ofFn (decodeHash ∘ sib))[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]
  rfl

private theorem suppliedPath_eq (path : Statement.AuthenticationPath) :
    suppliedPath (fun i => hashWord path.siblings[i]) (fun i => path.position.val.testBit i.val) = path := by
  apply path_eq
  · apply Vector.ext
    intro i hi
    let j : Fin 29 := ⟨i, hi⟩
    change (suppliedPath (fun k => hashWord path.siblings[k]) _).siblings[j] = path.siblings[j]
    rw [suppliedPath_sibling, decodeHash_hashWord]
  · apply path_position_eq
    intro i
    change (fromBits fun j : Fin 29 => path.position.val.testBit j.val).toNat.testBit i.val = _
    rw [BitVec.testBit_toNat, fromBits_get]

private theorem projectSuppliedPath (get : Lookup) (p : Layers 29 × Bit)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool)
    (hr : p.2.read get = flag ∧ ∀ i : Fin 29, p.1.path[i].1.read get = pos i ∧
      readWord get p.1.path[i].2 = sib i) :
    readPath get (pathPorts p) = suppliedPath sib pos ∧
      (pathPorts p).enforce.read get = flag := by
  refine ⟨path_eq ?_ ?_, hr.1⟩
  · apply Vector.ext
    intro i hi
    let j : Fin 29 := ⟨i, hi⟩
    change (readPath get (pathPorts p)).siblings[j] = (suppliedPath sib pos).siblings[j]
    rw [readPath_sibling, pathPorts_sibling, suppliedPath_sibling]
    exact congrArg decodeHash (hr.2 j).2
  · apply path_position_eq
    intro i
    rw [readPath_position, pathPorts_position]
    change p.1.path[i].1.read get = (fromBits pos).toNat.testBit i.val
    rw [BitVec.testBit_toNat, fromBits_get]
    exact (hr.2 i).1

private theorem prefix_readPath (s : Build) (leaf : Vector Bit 256)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool)
    (hs : s.Fits) (spec : PrefixSpec hash s leaf sib pos flag) :
    let run := (pathPrefix hash.program leaf sib pos flag).run s
    readPath run.2.assignment.get (pathPorts run.1) = suppliedPath sib pos ∧
      (pathPorts run.1).enforce.read run.2.assignment.get = flag :=
  projectSuppliedPath _ _ sib pos flag (spec.reads hs)

private structure PathSpec (s : Build) (anchor leaf : Vector Bit 256) (value : LC)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) : Prop where
  verified : Program.Verified s (pathProgramWith hash.program anchor leaf value sib pos flag)
    (fun g => BitsValid g anchor ∧ BitsValid g leaf ∧ PathWitnessHolds g anchor leaf value (suppliedPath sib pos) flag)
    (fun ports g => ports.Holds g anchor leaf value)
  sound : ∀ get, get (.primary 0) = 1 →
    let run := (pathProgramWith hash.program anchor leaf value sib pos flag).run s
    run.2.RowsHold get → BitsValid get anchor ∧ BitsValid get leaf → run.1.Holds get anchor leaf value
  bounds : let run := (pathProgramWith hash.program anchor leaf value sib pos flag).run s; run.1.InBounds run.2
  reads : s.Fits →
    let run := (pathProgramWith hash.program anchor leaf value sib pos flag).run s
    readPath run.2.assignment.get run.1 = suppliedPath sib pos ∧ run.1.enforce.read run.2.assignment.get = flag

private theorem pathSpec (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    PathSpec hash s anchor leaf value sib pos flag := by
  let pre := pathPrefix hash.program leaf sib pos flag
  let p := (pre.run s).1
  let t := (pre.run s).2
  have pref := prefixSpec hash s hw leaf hl sib pos flag
  have ext := pref.verified.extends
  have pp : LayerBounds t p.1 ∧ p.2.InBounds t := pref.bounds
  have ht := pref.verified.scoped hw
  have hat := bitsBounds_mono ext ha
  have hlt := bitsBounds_mono ext hl
  have hvt : value.InBounds t.primaryCount t.auxCount := fun term h => ext.inBounds (hv term h)
  let row := flagRow value p.2
  let u := t.pushRow row
  have flagVer := Program.emit_verified t row (flagRow_inBounds value p.2 ht.1 pp.2 hvt)
  have chk := rootPrefix_spec u (flagVer.scoped ht) anchor p.1.cur p.2
    (bitsBounds_mono flagVer.extends hat) (bitsBounds_mono flagVer.extends pp.1.1)
    (pp.2.mono flagVer.extends) 256 le_rfl
  let y := ((rootChecks anchor p.1.cur p.2).run u).2
  have yassign : y.assignment = t.assignment := chk.assignment
  have yrows (get : Lookup) : y.RowsHold get ↔ t.RowsHold get ∧ (flagRow value p.2).Holds get ∧
      ∀ i, (rootRow anchor p.1.cur p.2 i).Holds get := by
    change ((rootPrefix anchor p.1.cur p.2 256 le_rfl).run u).2.RowsHold get ↔ _
    rw [chk.rows, Build.rowsHold_pushRow, and_assoc]
    rfl
  have hout (get : Lookup) (h1 : get (.primary 0) = 1) (hr : y.RowsHold get)
      (hg : BitsValid get anchor ∧ BitsValid get leaf) : (pathPorts p).Holds get anchor leaf value := by
    obtain ⟨hp, hf, hroot⟩ := (yrows get).mp hr
    obtain ⟨⟨hc, hpath, hcompute⟩, hfv⟩ := pref.verified.sound get h1 hp hg.2
    refine ⟨⟨fun i j => ?_, fun i => ?_, hfv⟩, (flagRow_holds get h1 value p.2 hfv).mp hf, ?_⟩
    · rw [pathPorts_sibling]
      exact (hpath i).2 j
    · rw [pathPorts_position]
      exact (hpath i).1
    · have hc' : readHash get p.1.cur = layerRoot get leaf p.1.path := hcompute
      change p.2.read get = true → (readPath get (pathPorts (p.1, p.2))).root (readHash get leaf) = _
      rw [readPath_layerRoot, ← hc']
      exact (rootRows_holds get h1 anchor p.1.cur p.2 hg.1 hc hfv).mp hroot
  have reads (hs : s.Fits) :
      readPath y.assignment.get (pathPorts p) = suppliedPath sib pos ∧
        (pathPorts p).enforce.read y.assignment.get = flag := by
    rw [yassign]
    exact prefix_readPath hash s leaf sib pos flag hs pref
  have ty : t.Extends y := by
    let a := flagVer.extends
    let b := chk.verified.extends
    refine ⟨a.primary.trans b.primary, a.aux.trans b.aux, a.rows.trans b.rows, ?_⟩
    intro _ v _
    rw [yassign]
  have fy (hs : s.Fits) : y.Fits := chk.verified.fits (flagVer.fits (pref.verified.fits hs))
  refine ⟨⟨?_, fy, chk.verified.scoped ∘ flagVer.scoped ∘ pref.verified.scoped, ?_, ?_⟩,
    hout, ?_, reads⟩
  · exact ext.trans ty pref.verified.fits
  · exact fun g h1 rows h => hout g h1 rows ⟨h.1, h.2.1⟩
  · intro hsW hs hrs hg
    change y.Fits ∧ y.RowsHold y.assignment.get ∧ (pathPorts p).Holds y.assignment.get anchor leaf value
    obtain ⟨htf, htr, ⟨hc, _, hroot⟩, hf⟩ := pref.verified.complete hsW hs hrs hg.2.1
    have agree := ext.agrees hs
    have hat' := (bitsValid_agrees agree ha).mp hg.1
    have hlt' := (bitsValid_agrees agree hl).mp hg.2.1
    have projected : readPath t.assignment.get (pathPorts p) = suppliedPath sib pos ∧
        p.2.read t.assignment.get = flag := prefix_readPath hash s leaf sib pos flag hs pref
    obtain ⟨hp, hflag⟩ := projected
    have hh : PathWitnessHolds t.assignment.get anchor leaf value (suppliedPath sib pos) flag := by
      simpa only [PathWitnessHolds, Build.lc_agrees agree hv, readHash_agrees agree ha,
        readHash_agrees agree hl] using hg.2.2
    have hfr : (flagRow value p.2).Holds t.assignment.get :=
      (flagRow_holds t.assignment.get htf.one value p.2 hf).mpr (by rw [hflag]; exact hh.1)
    have hrr : ∀ i, (rootRow anchor p.1.cur p.2 i).Holds t.assignment.get := by
      apply (rootRows_holds t.assignment.get htf.one anchor p.1.cur p.2 hat' hc hf).mpr
      have hroot' : readHash t.assignment.get p.1.cur = layerRoot t.assignment.get leaf p.1.path := hroot
      rw [hroot', ← readPath_layerRoot _ leaf p.1 p.2, hp, hflag]
      exact hh.2
    have hy : y.RowsHold y.assignment.get := by
      rw [yassign]
      exact (yrows _).mpr ⟨htr, hfr, hrr⟩
    have hvalid : BitsValid y.assignment.get anchor ∧ BitsValid y.assignment.get leaf := by
      rw [yassign]
      exact ⟨hat', hlt'⟩
    exact ⟨fy hs, hy, hout _ (fy hs).one hy hvalid⟩
  · change (pathPorts p).InBounds y
    have hb := layerBounds_mono ty pp.1
    refine ⟨fun i j => ?_, fun i => ?_, pp.2.mono ty⟩
    · rw [pathPorts_sibling]
      exact (hb.2 i).2 j
    · rw [pathPorts_position]
      exact (hb.2 i).1

/-- The selected rows enforce the path for every lookup, with no agreement
assumed between its private wires and the constructor hints. -/
theorem pathProgramWith_sound (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    ∀ get, get (.primary 0) = 1 →
      let run := (pathProgramWith hash.program anchor leaf value sib pos flag).run s
      run.2.RowsHold get → BitsValid get anchor ∧ BitsValid get leaf → run.1.Holds get anchor leaf value :=
  (pathSpec hash s hw anchor leaf value ha hl hv sib pos flag).sound

theorem pathProgramWith_inBounds (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    let run := (pathProgramWith hash.program anchor leaf value sib pos flag).run s; run.1.InBounds run.2 :=
  (pathSpec hash s hw anchor leaf value ha hl hv sib pos flag).bounds

/-- Given independently valid membership and enforcement choices, the actual
forward producer extends a satisfying prefix, retaining the witness flag. -/
theorem pathProgramWith_verified (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (path : Statement.AuthenticationPath) (flag : Bool) :
    Program.Verified s
      (pathProgramWith hash.program anchor leaf value (fun i => hashWord path.siblings[i])
        (fun i => path.position.val.testBit i.val) flag)
      (fun g => BitsValid g anchor ∧ BitsValid g leaf ∧ PathWitnessHolds g anchor leaf value path flag)
      (fun ports g => ports.Holds g anchor leaf value) := by
  have h := (pathSpec hash s hw anchor leaf value ha hl hv (fun i => hashWord path.siblings[i])
    (fun i => path.position.val.testBit i.val) flag).verified
  simpa only [suppliedPath_eq] using h

/-- The allocated witness is recovered unchanged, not merely a path with the
same root. In particular both flags remain representable at zero amount. -/
theorem pathProgramWith_read (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (path : Statement.AuthenticationPath) (flag : Bool) (hs : s.Fits) :
    let run := (pathProgramWith hash.program anchor leaf value (fun i => hashWord path.siblings[i])
      (fun i => path.position.val.testBit i.val) flag).run s
    readPath run.2.assignment.get run.1 = path ∧ run.1.enforce.read run.2.assignment.get = flag := by
  have h := (pathSpec hash s hw anchor leaf value ha hl hv (fun i => hashWord path.siblings[i])
    (fun i => path.position.val.testBit i.val) flag).reads hs
  simpa only [suppliedPath_eq] using h

attribute [local semireducible] layerProgram

private theorem layerProgram_primaryCount (s : Build) (leaf : Vector Bit 256)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (n : Nat) (hn : n ≤ 29) :
    ((layerProgram hash.program leaf sib pos n hn).run s).2.primaryCount = s.primaryCount := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := layerProgram hash.program leaf sib pos n (by omega)
    let w := (p.run s).1
    let t := (p.run s).2
    let j : Fin 29 := ⟨n, by omega⟩
    let u := ((Bit.alloc fun _ => pos j).run t).2
    let side := ((Bit.alloc fun _ => pos j).run t).1
    let v := ((allocBits (sib j)).run u).2
    let peer := ((allocBits (sib j)).run u).1
    let block := ((selectBlock w.cur peer side).run v).1
    let x := ((selectBlock w.cur peer side).run v).2
    change ((hash.program block).run x).2.primaryCount = s.primaryCount
    rw [hash.primaryCount]
    rw [selectBlock_primaryCount, allocBits_primaryCount]
    exact ih (by omega)

attribute [local irreducible] layerProgram

private theorem flag_after_primaryCount (s : Build) (p : Program α) (flag : Bool) :
    ((do
      let out ← p
      let enforce ← Bit.alloc fun _ => flag
      pure (out, enforce) : Program (α × Bit)).run s).2.primaryCount = (p.run s).2.primaryCount := by
  simp only [Program.run_bind, Program.run_pure, Bit.alloc_primaryCount]

private theorem pathPrefix_primaryCount (s : Build) (leaf : Vector Bit 256)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    ((pathPrefix hash.program leaf sib pos flag).run s).2.primaryCount = s.primaryCount :=
  (flag_after_primaryCount s (layerProgram hash.program leaf sib pos 29 le_rfl) flag).trans
    (layerProgram_primaryCount hash s leaf sib pos 29 le_rfl)

private theorem pathTail_primaryCount (s : Build) (anchor : Vector Bit 256) (value : LC)
    (stage : Layers 29 × Bit) :
    ((do
      emit (flagRow value stage.2)
      rootChecks anchor stage.1.cur stage.2
      pure (pathPorts stage) : Program PathPorts).run s).2.primaryCount = s.primaryCount := by
  simp only [Program.run_bind, Program.run_pure, Program.run_emit, rootChecks, rootPrefix_primaryCount]
  rfl

/-- Authentication adds no explicit public inputs. -/
theorem pathProgramWith_primaryCount (s : Build) (anchor leaf : Vector Bit 256) (value : LC)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    ((pathProgramWith hash.program anchor leaf value sib pos flag).run s).2.primaryCount = s.primaryCount := by
  unfold pathProgramWith
  rw [Program.run_bind, pathTail_primaryCount, pathPrefix_primaryCount hash]

end Zcash.Pools.Sprout.Circuit
