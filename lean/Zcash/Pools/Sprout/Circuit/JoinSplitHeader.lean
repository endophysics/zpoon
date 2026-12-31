module

public import Zcash.Pools.Sprout.Circuit.JoinSplitInput
public import Zcash.Pools.Sprout.Circuit.LayoutProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement

structure HeaderBounds (s : Build) (h : Header) : Prop where
  vpubOld : BitsBounds s h.vpubOld
  vpubNew : BitsBounds s h.vpubNew
  anchor : BitsBounds s h.anchor
  hSig : BitsBounds s h.hSig
  phi : BitsBounds s h.phi

structure HeaderValid (h : Header) (get : Lookup) : Prop where
  vpubOld : BitsValid get h.vpubOld
  vpubNew : BitsValid get h.vpubNew
  anchor : BitsValid get h.anchor
  hSig : BitsValid get h.hSig
  phi : BitsValid get h.phi

structure HeaderRealizes (source : Source) (h : Header) (get : Lookup) : Prop where
  vpubOld : readAmount get h.vpubOld = source.read 0 (fun d => d.1.vpubOld)
  vpubNew : readAmount get h.vpubNew = source.read 0 (fun d => d.1.vpubNew)
  anchor : readHash get h.anchor = source.read 0 (fun d => d.1.anchor)
  hSig : readHash get h.hSig = source.read 0 (fun d => d.1.hSig)
  phi : readSecret get h.phi = source.read 0 (fun d => d.2.phi)

theorem HeaderBounds.mono {s t : Build} {h : Header} (hb : HeaderBounds s h) (e : s.Extends t) :
    HeaderBounds t h :=
  ⟨bitsBounds_mono hb.vpubOld e, bitsBounds_mono hb.vpubNew e, bitsBounds_mono hb.anchor e,
    bitsBounds_mono hb.hSig e, bitsBounds_mono hb.phi e⟩

theorem HeaderValid.stable {s : Build} {h : Header} (hb : HeaderBounds s h) :
    Program.Stable s (HeaderValid h) := fun _ _ ha hv =>
  ⟨bitsValid_agrees ha hb.vpubOld hv.vpubOld, bitsValid_agrees ha hb.vpubNew hv.vpubNew,
    bitsValid_agrees ha hb.anchor hv.anchor, bitsValid_agrees ha hb.hSig hv.hSig,
    bitsValid_agrees ha hb.phi hv.phi⟩

theorem amountEquals_stable {s : Build} {bits : Vector Bit 64} (h : BitsBounds s bits) (v : UInt64) :
    Program.Stable s (fun get => readAmount get bits = v) :=
  fun _ _ ha hEq => (readAmount_agrees ha h).symm.trans hEq

theorem hash_read_agrees {s : Build} {bits : Vector Bit 256} {x y : Lookup}
    (ha : s.Agrees x y) (hb : BitsBounds s bits) : readHash x bits = readHash y bits :=
  congrArg decodeHash (readBits_agrees ha hb)

theorem secret_read_agrees {s : Build} {bits : Vector Bit 252} {x y : Lookup}
    (ha : s.Agrees x y) (hb : BitsBounds s bits) : readSecret x bits = readSecret y bits :=
  congrArg decodeSecret (readBits_agrees ha hb)

theorem HeaderRealizes.stable {s : Build} {h : Header} (hb : HeaderBounds s h) (source : Source) :
    Program.Stable s (HeaderRealizes source h) := fun _ _ ha hx =>
  ⟨(readAmount_agrees ha hb.vpubOld).symm.trans hx.vpubOld,
    (readAmount_agrees ha hb.vpubNew).symm.trans hx.vpubNew,
    (hash_read_agrees ha hb.anchor).symm.trans hx.anchor,
    (hash_read_agrees ha hb.hSig).symm.trans hx.hSig,
    (secret_read_agrees ha hb.phi).symm.trans hx.phi⟩

private theorem valueFlow (s : Build) (v : UInt64) :
    Program.Flow s (valueProgram v) (fun _ => True) (fun _ => True) (fun out get => BitsValid get out)
      (fun out get => readAmount get out = v) :=
  Program.Flow.ofVerified (valueProgram_verified s v) (valueProgram_read s v)

/-- The five initial public-value, public-hash and shared-secret lanes with
    exact readback on the independently parameterized forward run. -/
theorem headerProgram_flow (s : Build) (source : Source) :
    Program.Flow s (headerProgram source) (fun _ => True) (fun _ => True)
      HeaderValid (HeaderRealizes source) ∧
    HeaderBounds ((headerProgram source).run s).2 ((headerProgram source).run s).1 := by
  let v0 := source.read 0 (fun d => d.1.vpubOld)
  let v1 := source.read 0 (fun d => d.1.vpubNew)
  let anchor := source.read 0 (fun d => d.1.anchor)
  let sig := source.read 0 (fun d => d.1.hSig)
  let phi := source.read 0 (fun d => d.2.phi)
  let r0 := (valueProgram v0).run s
  let r1 := (valueProgram v1).run r0.2
  let r2 := (allocBits (hashWord anchor)).run r1.2
  let r3 := (allocBits (hashWord sig)).run r2.2
  let r4 := (allocBits (secretWord phi)).run r3.2
  have f0 := valueFlow s v0
  have f1 := valueFlow r0.2 v1
  have f2 := allocBits_flow r1.2 (hashWord anchor)
  have f3 := allocBits_flow r2.2 (hashWord sig)
  have f4 := allocBits_flow r3.2 (secretWord phi)
  have b00 := valueProgram_bounds s v0
  have b01 := bitsBounds_mono b00 f1.extends
  have b02 := bitsBounds_mono b01 f2.extends
  have b03 := bitsBounds_mono b02 f3.extends
  have b11 := valueProgram_bounds r0.2 v1
  have b12 := bitsBounds_mono b11 f2.extends
  have b13 := bitsBounds_mono b12 f3.extends
  have b22 := allocBits_bounds r1.2 (hashWord anchor)
  have b23 := bitsBounds_mono b22 f3.extends
  have b33 := allocBits_bounds r2.2 (hashWord sig)
  refine ⟨?_, ⟨bitsBounds_mono b03 f4.extends, bitsBounds_mono b13 f4.extends, bitsBounds_mono b23 f4.extends,
    bitsBounds_mono b33 f4.extends, allocBits_bounds r3.2 (secretWord phi)⟩⟩
  unfold headerProgram
  refine f0.bind ((f1.unconstrained (bitsValid_stable b00) (amountEquals_stable b00 v0)).bind ?_)
  refine (f2.unconstrained ((bitsValid_stable b11).conj (bitsValid_stable b01))
    ((amountEquals_stable b11 v1).conj (amountEquals_stable b01 v0))).bind ?_
  refine (f3.unconstrained ((bitsValid_stable b22).conj ((bitsValid_stable b12).conj (bitsValid_stable b02)))
    ((readBits_stable b22 (hashWord anchor)).conj ((amountEquals_stable b12 v1).conj
      (amountEquals_stable b02 v0)))).bind ?_
  refine (f4.unconstrained ((bitsValid_stable b33).conj ((bitsValid_stable b23).conj
    ((bitsValid_stable b13).conj (bitsValid_stable b03)))) ((readBits_stable b33 (hashWord sig)).conj
    ((readBits_stable b23 (hashWord anchor)).conj ((amountEquals_stable b13 v1).conj
    (amountEquals_stable b03 v0))))).bind ?_
  refine Program.Flow.pure (fun _ hv => ⟨hv.2.2.2.2, hv.2.2.2.1, hv.2.2.1, hv.2.1, hv.1⟩) ?_
  intro get ⟨hv, hp, hs, ha, h1, h0⟩
  exact ⟨⟨hv.2.2.2.2, hv.2.2.2.1, hv.2.2.1, hv.2.1, hv.1⟩,
    ⟨h0, h1, readHash_hashWord get r2.1 anchor ha, readHash_hashWord get r3.1 sig hs,
      readSecret_secretWord get r4.1 phi hp⟩⟩

theorem headerProgram_shape (x y : Source) :
    Program.ShapeEq (headerProgram x) (headerProgram y) := by
  unfold headerProgram
  refine (valueProgram_shape _ _).bind fun _ => ?_
  refine (valueProgram_shape _ _).bind fun _ => ?_
  refine (allocBits_sameShape _ _).bind fun _ => ?_
  refine (allocBits_sameShape _ _).bind fun _ => ?_
  exact (allocBits_sameShape _ _).bind fun _ => Program.ShapeEq.pure _

/-- Both forms of amount bits reverse within each little-endian wire byte. -/
theorem amount_read_bits (bits : Vector Bit 64) (get : Lookup) :
    (valueMSB bits).toList.map (Bit.read get) = valueBits (readAmount get bits) := by
  apply List.ext_getElem (by simp)
  intro i hi _hj
  have bi : i < 64 := by simpa using hi
  rw [valueBits_getElem]
  simpa only [List.getElem_map, Vector.getElem_toList, Fin.getElem_fin] using valueMSB_read get bits ⟨i, bi⟩

theorem hash_read_bits (bits : Vector Bit 256) (get : Lookup) :
    bits.toList.map (Bit.read get) = hashBits (readHash get bits) := by
  have h := congrArg Vector.toList (hashWord_readHash get bits).symm
  simpa only [readWord, Vector.toList_map, hashWord_toList, shaHashBits, hashBits] using h

@[simp] theorem publicWires_length (l : Layout) : (publicWires l).length = 2176 := by
  simp [publicWires]

/-- Decode exactly the bit stream constrained by Bellman's packing rows. -/
theorem publicWires_read (l : Layout) (get : Lookup) :
    (publicWires l).map (Bit.read get) = publicBits (projectInputs l get) := by
  simp only [publicWires, publicBits, projectInputs, List.map_append, hash_read_bits, amount_read_bits]

end Zcash.Pools.Sprout.Circuit.JoinSplit
