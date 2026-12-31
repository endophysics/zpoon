module

public import Zcash.Pools.Sprout.Circuit.PathExec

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

namespace PathImplementation

/-- Interface used by the path composition proof. Its implementation is the
selected unpadded SHA-256 circuit in `Path.lean`. -/
structure BlockCircuit where
  program : Vector Bit 512 → Program (Vector Bit 256)
  verified : ∀ s : Build, s.system.WellFormed → ∀ input : Vector Bit 512,
    BitsBounds s input → Program.Verified s (program input) (fun get => BitsValid get input)
      (fun out get => BitsValid get out ∧ out.toList.map (Bit.read get) =
        Spec.bitsOfWords (Spec.compress Spec.H0 (Spec.blockOfBits (input.toList.map (Bit.read get)))))
  inBounds : ∀ (s : Build) (input : Vector Bit 512), BitsBounds s input →
    BitsBounds (program input |>.run s).2 (program input |>.run s).1
  shape : ∀ input, Program.ShapeEq (program input) (program input)
  primaryCount : ∀ (s : Build) (input : Vector Bit 512),
    ((program input).run s).2.primaryCount = s.primaryCount

variable (hash : BlockCircuit)

theorem layerProgram_shape (leaf : Vector Bit 256)
    (sib sib' : Fin 29 → Vector Bool 256) (pos pos' : Fin 29 → Bool) (n : Nat) (hn : n ≤ 29) :
    Program.ShapeEq (layerProgram hash.program leaf sib pos n hn) (layerProgram hash.program leaf sib' pos' n hn) := by
  induction n with
  | zero => exact Program.ShapeEq.pure _
  | succ n ih =>
    unfold layerProgram
    exact (ih (by omega)).bind fun w =>
      (Bit.alloc_shape _ _).bind fun side =>
        (allocBits_sameShape _ _).bind fun sibling =>
          (selectBlock_shape w.cur sibling side).bind fun block =>
            (hash.shape block).bind fun cur =>
              Program.ShapeEq.pure (⟨cur, w.path.push (side, sibling)⟩ : Layers (n + 1))

def stepValue (get : Lookup) (step : Bit × Vector Bit 256) : Bool × Hash32 :=
  (step.1.read get, readHash get step.2)

def stepRoot (node : Hash32) (step : Bool × Hash32) : Hash32 :=
  if step.1 then NoteTree.compress step.2 node else NoteTree.compress node step.2

def layerRoot (get : Lookup) (leaf : Vector Bit 256) (path : Vector (Bit × Vector Bit 256) n) :
    Hash32 :=
  (path.toList.map (stepValue get)).foldl stepRoot (readHash get leaf)

def LayerHolds (get : Lookup) (leaf : Vector Bit 256) (layer : Layers n) : Prop :=
  BitsValid get layer.cur ∧
  (∀ i : Fin n, layer.path[i].1.Valid get ∧ BitsValid get layer.path[i].2) ∧
  readHash get layer.cur = layerRoot get leaf layer.path

def LayerBounds (s : Build) (layer : Layers n) : Prop :=
  BitsBounds s layer.cur ∧
  ∀ i : Fin n, layer.path[i].1.InBounds s ∧ BitsBounds s layer.path[i].2

theorem readHash_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {bits : Vector Bit 256} (hb : BitsBounds s bits) :
    readHash get bits = readHash other bits := by
  exact congrArg decodeHash (readBits_agrees h hb)

theorem layerBounds_mono {s t : Build} (h : s.Extends t) {w : Layers n}
    (hb : LayerBounds s w) : LayerBounds t w :=
  ⟨bitsBounds_mono h hb.1, fun i => ⟨(hb.2 i).1.mono h, bitsBounds_mono h (hb.2 i).2⟩⟩

theorem layerHolds_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {leaf : Vector Bit 256} (hl : BitsBounds s leaf) {w : Layers n} (hb : LayerBounds s w)
    (he : LayerHolds get leaf w) : LayerHolds other leaf w := by
  refine ⟨(bitsValid_agrees h hb.1).mp he.1, fun i =>
    ⟨(valid_agrees h (hb.2 i).1).mp (he.2.1 i).1, (bitsValid_agrees h (hb.2 i).2).mp (he.2.1 i).2⟩, ?_⟩
  have hp : w.path.toList.map (stepValue get) = w.path.toList.map (stepValue other) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < n := by simpa using hi
    have hh := hb.2 ⟨i, hi'⟩
    simp only [List.getElem_map, Vector.getElem_toList, stepValue]
    exact Prod.ext (read_agrees h hh.1) (readHash_agrees h hh.2)
  simpa only [layerRoot, hp, readHash_agrees h hl, readHash_agrees h hb.1] using he.2.2

private theorem layerRoot_push (get : Lookup) (leaf : Vector Bit 256)
    (path : Vector (Bit × Vector Bit 256) n) (side : Bit) (sibling : Vector Bit 256) :
    layerRoot get leaf (path.push (side, sibling)) =
      stepRoot (layerRoot get leaf path) (stepValue get (side, sibling)) := by
  simp [layerRoot, Vector.toList_push, List.foldl_append]

private theorem readHash_of_compression (get : Lookup) (block : Vector Bit 512)
    (out cur sibling : Vector Bit 256) (side : Bit)
    (hblock : block.map (Bit.read get) = if side.read get then
        sibling.map (Bit.read get) ++ cur.map (Bit.read get)
      else cur.map (Bit.read get) ++ sibling.map (Bit.read get))
    (hout : out.toList.map (Bit.read get) = Spec.bitsOfWords
      (Spec.compress Spec.H0 (Spec.blockOfBits (block.toList.map (Bit.read get))))) :
    readHash get out = stepRoot (readHash get cur) (stepValue get (side, sibling)) := by
  apply (readHash_iff _ _ _).mpr
  rw [hout]
  have hc := (readHash_iff get cur (readHash get cur)).mp rfl
  have hs := (readHash_iff get sibling (readHash get sibling)).mp rfl
  have hb := congrArg Vector.toList hblock
  cases hside : side.read get with
  | false =>
    simp only [hside, Bool.false_eq_true, ↓reduceIte, Vector.toList_append,
      Vector.toList_map, hc, hs] at hb
    rw [hb]
    simpa only [stepRoot, stepValue, hside, Bool.false_eq_true, ↓reduceIte] using
      shaCompressBits_eq (readHash get cur) (readHash get sibling)
  | true =>
    simp only [hside, ↓reduceIte, Vector.toList_append, Vector.toList_map, hc, hs] at hb
    rw [hb]
    simpa only [stepRoot, stepValue, hside, ↓reduceIte] using
      shaCompressBits_eq (readHash get sibling) (readHash get cur)

structure LayerSpec (s : Build) (leaf : Vector Bit 256)
    (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool) (n : Nat) (hn : n ≤ 29) : Prop where
  verified : Program.Verified s (layerProgram hash.program leaf sibling position n hn)
    (fun g => BitsValid g leaf) (fun w g => LayerHolds g leaf w)
  bounds : let run := (layerProgram hash.program leaf sibling position n hn).run s; LayerBounds run.2 run.1
  reads : ∀ i : Fin n, s.Fits →
    let run := (layerProgram hash.program leaf sibling position n hn).run s
    run.1.path[i].1.read run.2.assignment.get = position (i.castLE hn) ∧
      readWord run.2.assignment.get run.1.path[i].2 = sibling (i.castLE hn)

theorem layerSpec (s : Build) (hw : s.system.WellFormed) (leaf : Vector Bit 256)
    (hl : BitsBounds s leaf) (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool)
    (n : Nat) (hn : n ≤ 29) : LayerSpec hash s leaf sibling position n hn := by
  induction n with
  | zero =>
    exact ⟨Program.Verified.pure (fun _ h => ⟨h, fun i => Fin.elim0 i, rfl⟩),
      ⟨hl, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let p := layerProgram hash.program leaf sibling position n (by omega)
    let w := (p.run s).1
    let t := (p.run s).2
    have prev := ih (by omega)
    have hlt : BitsBounds t leaf := bitsBounds_mono prev.verified.extends hl
    have hwt : LayerBounds t w := prev.bounds
    let j : Fin 29 := ⟨n, by omega⟩
    let pp := Bit.alloc fun _ => position j
    let side := (pp.run t).1
    let u := (pp.run t).2
    let ps := allocBits (sibling j)
    let peer := (ps.run u).1
    let v := (ps.run u).2
    have posVerified := (Bit.alloc_verified t (fun _ => position j)).frame
      (q := fun g => LayerHolds g leaf w) (fun _ _ h => layerHolds_agrees h hlt hwt)
    have sideBounds : side.InBounds u := Bit.alloc_inBounds t _
    have hlu := bitsBounds_mono posVerified.extends hlt
    have hwu := layerBounds_mono posVerified.extends hwt
    have sibVerified := (allocBits_verified u (sibling j)).frame
      (q := fun g => side.Valid g ∧ LayerHolds g leaf w)
      (fun _ _ h he => ⟨(valid_agrees h sideBounds).mp he.1, layerHolds_agrees h hlu hwu he.2⟩)
    have peerBounds := allocBits_bounds u (sibling j)
    have sideV := sideBounds.mono sibVerified.extends
    have hlv := bitsBounds_mono sibVerified.extends hlu
    have hwv := layerBounds_mono sibVerified.extends hwu
    let pb := selectBlock w.cur peer side
    let block := (pb.run v).1
    let x := (pb.run v).2
    obtain ⟨selectVerified, blockBounds⟩ := selectBlock_verified v w.cur peer side hwv.1 peerBounds sideV
    have selectFrame := (selectVerified.frame (q := fun g => LayerHolds g leaf w ∧
      BitsValid g peer ∧ side.Valid g) (fun _ _ h he => ⟨layerHolds_agrees h hlv hwv he.1,
        (bitsValid_agrees h peerBounds).mp he.2.1, (valid_agrees h sideV).mp he.2.2⟩)).mono
      (pre' := fun g => BitsValid g peer ∧ side.Valid g ∧ LayerHolds g leaf w)
      (fun _ he => ⟨⟨he.2.2.1, he.1, he.2.1⟩, ⟨he.2.2, he.1, he.2.1⟩⟩) (fun _ _ h => h)
    have hlx := bitsBounds_mono selectVerified.extends hlv
    have hwx := layerBounds_mono selectVerified.extends hwv
    have peerX := bitsBounds_mono selectVerified.extends peerBounds
    have sideX := sideV.mono selectVerified.extends
    have hx := selectVerified.scoped (sibVerified.scoped (posVerified.scoped (prev.verified.scoped hw)))
    let pc := hash.program block
    let cur := (pc.run x).1
    let y := (pc.run x).2
    have hashVerified := hash.verified x hx block blockBounds
    let swapped (g : Lookup) := block.map (Bit.read g) = if side.read g then
      peer.map (Bit.read g) ++ w.cur.map (Bit.read g) else w.cur.map (Bit.read g) ++ peer.map (Bit.read g)
    have blockX : BitsBounds x block := blockBounds
    have peerX' : BitsBounds x peer := peerX
    have hashFrame := (hashVerified.frame (q := fun g =>
      swapped g ∧ LayerHolds g leaf w ∧ BitsValid g peer ∧ side.Valid g)
      (fun g g' h he => ⟨by
          unfold swapped
          rw [← readBits_agrees h blockX, ← readBits_agrees h peerX',
            ← readBits_agrees h hwx.1, ← read_agrees h sideX]
          exact he.1,
        layerHolds_agrees h hlx hwx he.2.1, (bitsValid_agrees h peerX).mp he.2.2.1,
        (valid_agrees h sideX).mp he.2.2.2⟩)).mono
      (pre' := fun g => (BitsValid g block ∧ swapped g) ∧ LayerHolds g leaf w ∧ BitsValid g peer ∧ side.Valid g)
      (fun _ he => ⟨he.1.1, he.1.2, he.2⟩) (fun _ _ h => h)
    have hwy := layerBounds_mono hashVerified.extends hwx
    have sideY := sideX.mono hashVerified.extends
    have peerY := bitsBounds_mono hashVerified.extends peerX
    have hcb := hash.inBounds x block blockBounds
    refine ⟨?_, ?_, ?_⟩
    · change Program.Verified s (p >>= fun w => do
        let side ← pp
        let peer ← ps
        let block ← selectBlock w.cur peer side
        let cur ← hash.program block
        pure (⟨cur, w.path.push (side, peer)⟩ : Layers (n + 1))) _ _
      refine prev.verified.bind (posVerified.mono (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h) |>.bind
        (sibVerified.mono (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h) |>.bind
          (selectFrame.bind (hashFrame.bind (Program.Verified.pure ?_)))))
      intro g he
      have hh := readHash_of_compression g block cur w.cur peer side he.2.1 he.1.2
      refine ⟨he.1.1, fun i => ?_, ?_⟩
      · by_cases hi : i.val < n
        · simpa only [Fin.getElem_fin, Vector.getElem_push, dite_eq_left hi] using he.2.2.1.2.1 ⟨i.val, hi⟩
        · simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_right hi]
          exact ⟨he.2.2.2.2, he.2.2.2.1⟩
      · rw [layerRoot_push, ← he.2.2.1.2.2]
        exact hh
    · change LayerBounds y ⟨cur, w.path.push (side, peer)⟩
      refine ⟨hcb, fun i => ?_⟩
      by_cases hi : i.val < n
      · simpa only [Fin.getElem_fin, Vector.getElem_push, dite_eq_left hi] using hwy.2 ⟨i.val, hi⟩
      · simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_right hi]
        exact ⟨sideY, peerY⟩
    · intro i hs
      change ((w.path.push (side, peer))[i]).1.read y.assignment.get = position (i.castLE hn) ∧
        readWord y.assignment.get ((w.path.push (side, peer))[i]).2 = sibling (i.castLE hn)
      have ht := prev.verified.fits hs
      have hu := posVerified.fits ht
      have hv := sibVerified.fits hu
      have v_to_y := selectVerified.extends.trans hashVerified.extends selectVerified.fits
      have u_to_y := sibVerified.extends.trans v_to_y sibVerified.fits
      have t_to_y := posVerified.extends.trans u_to_y posVerified.fits
      by_cases hi : i.val < n
      · let k : Fin n := ⟨i.val, hi⟩
        have hread : w.path[k].1.read t.assignment.get = position (k.castLE (by omega)) ∧
            readWord t.assignment.get w.path[k].2 = sibling (k.castLE (by omega)) := prev.reads k hs
        have agree := t_to_y.agrees ht
        simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_left hi]
        change w.path[k].1.read y.assignment.get = _ ∧ readWord y.assignment.get w.path[k].2 = _
        rw [← read_agrees agree (hwt.2 k).1]
        change _ ∧ w.path[k].2.map (Bit.read y.assignment.get) = _
        rw [← readBits_agrees agree (hwt.2 k).2]
        exact hread
      · have ei : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        have hside : side.read u.assignment.get = position j := Bit.alloc_read t (fun _ => position j) ht
        have hpeer : readWord v.assignment.get peer = sibling j := by
          apply Vector.ext
          intro ii hii
          simp only [readWord, Vector.getElem_map]
          exact allocBits_read u (sibling j) ⟨ii, hii⟩ hu
        simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_right hi]
        rw [ei]
        change side.read y.assignment.get = position j ∧ peer.map (Bit.read y.assignment.get) = sibling j
        have peerVB : BitsBounds v peer := peerBounds
        rw [← read_agrees (u_to_y.agrees hu) sideBounds, ← readBits_agrees (v_to_y.agrees hv) peerVB]
        exact ⟨hside, hpeer⟩

end PathImplementation

end Zcash.Pools.Sprout.Circuit
