module

public import Zcash.Pools.Sprout.Circuit.JoinSplitOldSpec
public import Zcash.Pools.Sprout.Circuit.NoteProofs
public import Zcash.Pools.Sprout.Circuit.Path

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Types Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS

set_option maxRecDepth 4096
attribute [local irreducible] oldProgram pathProgram valueProgram allocBits addressProgram
  nullifierProgram macProgram commitmentProgram

theorem oldProgram_shape (source source' : Source) (slot : Slot) (hSig anchor : Vector Bit 256) :
    Program.ShapeEq (oldProgram source slot hSig anchor) (oldProgram source' slot hSig anchor) := by
  unfold oldProgram
  exact (valueProgram_shape _ _).bind fun value =>
    (allocBits_sameShape _ _).bind fun secret =>
    (allocBits_sameShape _ _).bind fun rho =>
    (allocBits_sameShape _ _).bind fun trapdoor =>
    (addressProgram_shape secret).bind fun address =>
    (nullifierProgram_shape secret rho).bind fun nullifier =>
    (macProgram_shape (slot != 0) secret hSig).bind fun mac =>
    (commitmentProgram_shape address (valueMSB value) rho trapdoor).bind fun leaf =>
    (pathProgram_shape anchor leaf (valueLC value) _ _ _ _ _ _).bind fun _ => Program.ShapeEq.pure _

private theorem inputMatches_agrees (s : Build) (source : Source) (hSig anchor : Vector Bit 256)
    (hh : BitsBounds s hSig) (ha : BitsBounds s anchor) {get other : Lookup}
    (agree : s.Agrees get other) (valid : OldInputMatches source hSig anchor get) :
    OldInputMatches source hSig anchor other := by
  cases source with
  | none => exact trivial
  | some d =>
    obtain ⟨p, w⟩ := d
    exact ⟨valid.1, (readHash_agrees agree hh).symm.trans valid.2.1,
      (readHash_agrees agree ha).symm.trans valid.2.2⟩

private theorem allocatedWord_read (s : Build) (word : Vector Bool n) (fits : s.Fits) :
    let run := (allocBits word).run s
    readWord run.2.assignment.get run.1 = word := by
  dsimp only
  cases hrun : (allocBits word).run s with
  | mk out t =>
    ext i hi : 1
    have h := allocBits_read s word ⟨i, hi⟩ fits
    rw [hrun] at h
    simpa only [readWord, Vector.getElem_map, Fin.getElem_fin] using h

private def defaultPath : AuthenticationPath := ⟨Vector.replicate 29 0, 0⟩

private def sourcePath (source : Source) (slot : Slot) : AuthenticationPath :=
  source.read defaultPath fun d => (d.2.old slot).path

private theorem sourceSibling (source : Source) (slot : Slot) (i : Fin 29) :
    hashWord (source.read 0 fun d => (d.2.old slot).path.siblings.get i) =
      hashWord ((sourcePath source slot).siblings.get i) := by
  cases source with
  | none => simp [Source.read, sourcePath, defaultPath, Vector.get]
  | some _ => rfl

private theorem sourcePosition (source : Source) (slot : Slot) (i : Fin 29) :
    (source.read false fun d => (d.2.old slot).path.position.val.testBit i.val) =
      (sourcePath source slot).position.val.testBit i.val := by
  cases source <;> simp [Source.read, sourcePath, defaultPath]

private theorem pathFlow (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : Vector Bit 64) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : BitsBounds s value) (path : AuthenticationPath) (flag : Bool) :
    Program.Flow s (pathProgram anchor leaf (valueLC value) (fun i => hashWord path.siblings[i])
      (fun i => path.position.val.testBit i.val) flag)
      (fun g => BitsValid g anchor ∧ BitsValid g leaf)
      (fun g => BitsValid g anchor ∧ BitsValid g leaf ∧ PathWitnessHolds g anchor leaf (valueLC value) path flag)
      (fun ports g => ports.Holds g anchor leaf (valueLC value))
      (fun ports g => readPath g ports = path ∧ ports.enforce.read g = flag) := by
  have v := pathProgram_verified s hw anchor leaf (valueLC value) ha hl
    (valueLC_bounds s _ hw.1 hv) path flag
  refine ⟨v.extends, v.fits, v.scoped, ?_, ?_⟩
  · intro g h1 rows hin
    exact pathProgram_sound s hw anchor leaf (valueLC value) ha hl
      (valueLC_bounds s _ hw.1 hv) _ _ _ g h1 rows hin
  · intro hsc hfit hr hin
    obtain ⟨hf, rows, out⟩ := v.complete hsc hfit hr hin
    exact ⟨hf, rows, out, pathProgram_read s hw anchor leaf (valueLC value) ha hl
      (valueLC_bounds s _ hw.1 hv) path flag hfit⟩

private theorem decodedNote_eq {get : Lookup} {address : Vector Bit 256} {value : Vector Bit 64}
    {rho trapdoor : Vector Bit 256} {note : Note}
    (ha : readHash get address = note.addressKey) (hv : readAmount get value = note.value)
    (hr : readHash get rho = note.rho) (ht : readHash get trapdoor = note.trapdoor) :
    readNote get address (valueMSB value) rho trapdoor = note := by
  rw [readNote, readNoteValue_valueMSB, ha, hv, hr, ht]

private theorem pathWitnessInput (source : Source) (slot : Slot)
    (get : Lookup) (hSig anchor leaf : Vector Bit 256) (value : Vector Bit 64)
    (secret : Vector Bit 252) (rho trapdoor address : Vector Bit 256)
    (hv : BitsValid get value) (h1 : get (.primary 0) = 1)
    (sourceOK : OldInputMatches source hSig anchor get)
    (valueRead : readAmount get value = source.read 0 (fun d => (d.2.old slot).note.value))
    (secretRead : readSecret get secret = source.read 0 (fun d => (d.2.old slot).secret))
    (rhoRead : readHash get rho = source.read 0 (fun d => (d.2.old slot).note.rho))
    (trapdoorRead : readHash get trapdoor = source.read 0 (fun d => (d.2.old slot).note.trapdoor))
    (addrSem : readHash get address = prfAddr (readSecret get secret) 0)
    (leafSem : readHash get leaf = (readNote get address (valueMSB value) rho trapdoor).commitment) :
    PathWitnessHolds get anchor leaf (valueLC value) (sourcePath source slot)
      (source.read false fun d => (d.2.old slot).enforcePath) := by
  have hzero := valueLC_eq_zero_iff get value h1 hv
  cases source with
  | none =>
    have h := hzero.mpr valueRead
    exact ⟨fun ne => (ne h).elim, fun no => Bool.noConfusion no⟩
  | some data =>
    obtain ⟨p, w⟩ := data
    obtain ⟨holds, _, anchorRead⟩ := sourceOK
    change readAmount get value = (w.old slot).note.value at valueRead
    change readSecret get secret = (w.old slot).secret at secretRead
    change readHash get rho = (w.old slot).note.rho at rhoRead
    change readHash get trapdoor = (w.old slot).note.trapdoor at trapdoorRead
    have addrRead := addrSem.trans ((congrArg (fun key => prfAddr key 0) secretRead).trans
      (holds.spendAuthority slot).symm)
    have noteRead := decodedNote_eq addrRead valueRead rhoRead trapdoorRead
    exact ⟨fun h => holds.enforcement slot (fun q => h (hzero.mpr (valueRead.trans q))),
      fun h => by rw [leafSem, noteRead, anchorRead]; exact holds.membership slot h⟩

private theorem realizeOld (source : Source) (slot : Slot) (hSig anchor : Vector Bit 256)
    (ports : OldPorts) (get : Lookup) (hm : OldSemantics slot hSig anchor ports get)
    (sourceOK : OldInputMatches source hSig anchor get)
    (valueRead : readAmount get ports.value = source.read 0 (fun d => (d.2.old slot).note.value))
    (secretRead : readSecret get ports.secret = source.read 0 (fun d => (d.2.old slot).secret))
    (rhoRead : readHash get ports.rho = source.read 0 (fun d => (d.2.old slot).note.rho))
    (trapRead : readHash get ports.trapdoor = source.read 0 (fun d => (d.2.old slot).note.trapdoor))
    (pathRead : readPath get ports.path = sourcePath source slot)
    (flagRead : ports.path.enforce.read get = source.read false (fun d => (d.2.old slot).enforcePath)) :
    OldRealizes source slot ports get := by
  cases source with
  | none => exact trivial
  | some d =>
    obtain ⟨p, w⟩ := d
    obtain ⟨holds, hSigRead, _⟩ := sourceOK
    change readAmount get ports.value = (w.old slot).note.value at valueRead
    change readSecret get ports.secret = (w.old slot).secret at secretRead
    change readHash get ports.rho = (w.old slot).note.rho at rhoRead
    change readHash get ports.trapdoor = (w.old slot).note.trapdoor at trapRead
    change readPath get ports.path = (w.old slot).path at pathRead
    change ports.path.enforce.read get = (w.old slot).enforcePath at flagRead
    have addrRead := hm.authority.trans ((congrArg (fun key => prfAddr key 0) secretRead).trans
      (holds.spendAuthority slot).symm)
    change readHash get ports.address = (w.old slot).note.addressKey at addrRead
    have same : projectOld get ports = w.old slot := by
      simp only [projectOld, addrRead, valueRead, rhoRead, trapRead, secretRead, pathRead, flagRead]
    refine ⟨same, ?_, ?_⟩
    · simpa only [same, holds.nullifierIntegrity slot] using hm.nullifier
    · simpa only [same, hSigRead, holds.nonMalleability slot] using hm.mac

set_option maxHeartbeats 600000 in
private theorem slotSpec (s : Build) (hw : s.system.WellFormed) (source : Source) (slot : Slot)
    (hSig anchor : Vector Bit 256) (hSigBound : BitsBounds s hSig) (anchorBound : BitsBounds s anchor) :
    Program.Flow s (oldProgram source slot hSig anchor)
      (fun get => BitsValid get hSig ∧ BitsValid get anchor)
      (fun get => (BitsValid get hSig ∧ BitsValid get anchor) ∧ OldInputMatches source hSig anchor get)
      (OldSemantics slot hSig anchor) (OldRealizes source slot) ∧
    OldBounds ((oldProgram source slot hSig anchor).run s).2
      ((oldProgram source slot hSig anchor).run s).1 := by
  let valSrc := source.read 0 fun d => (d.2.old slot).note.value
  let secSrc := source.read 0 fun d => (d.2.old slot).secret
  let rhoSrc := source.read 0 fun d => (d.2.old slot).note.rho
  let trapSrc := source.read 0 fun d => (d.2.old slot).note.trapdoor
  let flag := source.read false fun d => (d.2.old slot).enforcePath
  let srcPath := sourcePath source slot
  let pV := valueProgram valSrc
  let v := (pV.run s).1
  let sV := (pV.run s).2
  let pS := allocBits (secretWord secSrc)
  let k := (pS.run sV).1
  let sS := (pS.run sV).2
  let pR := allocBits (hashWord rhoSrc)
  let r := (pR.run sS).1
  let sR := (pR.run sS).2
  let pT := allocBits (hashWord trapSrc)
  let t := (pT.run sR).1
  let sT := (pT.run sR).2
  let pA := addressProgram k
  let a := (pA.run sT).1
  let sA := (pA.run sT).2
  let pN := nullifierProgram k r
  let n := (pN.run sA).1
  let sN := (pN.run sA).2
  let pM := macProgram (slot != 0) k hSig
  let m := (pM.run sN).1
  let sM := (pM.run sN).2
  let pL := commitmentProgram a (valueMSB v) r t
  let l := (pL.run sM).1
  let sL := (pL.run sM).2
  let pP := pathProgram anchor l (valueLC v) (fun i => hashWord srcPath.siblings[i])
    (fun i => srcPath.position.val.testBit i.val) flag
  let sP := (pP.run sL).2
  let ports : OldPorts := ⟨v, k, r, t, a, n, m, (pP.run sL).1⟩
  have run : (oldProgram source slot hSig anchor).run s = (ports, sP) := by
    have sibs := funext (sourceSibling source slot)
    have pos := funext (sourcePosition source slot)
    unfold oldProgram
    rw [sibs, pos]
    simp only [Program.run_bind, Program.run_pure] <;> rfl
  have vv := valueProgram_verified s valSrc
  have vs := allocBits_verified sV (secretWord secSrc)
  have vr := allocBits_verified sS (hashWord rhoSrc)
  have vt := allocBits_verified sR (hashWord trapSrc)
  have bv : BitsBounds sV v := valueProgram_bounds s valSrc
  have bk : BitsBounds sS k := allocBits_bounds sV (secretWord secSrc)
  have br : BitsBounds sR r := allocBits_bounds sS (hashWord rhoSrc)
  have bt : BitsBounds sT t := allocBits_bounds sR (hashWord trapSrc)
  have hwV := vv.scoped hw
  have hwS := vs.scoped hwV
  have hwR := vr.scoped hwS
  have hwT := vt.scoped hwR
  have eST := vr.extends.trans vt.extends vr.fits
  have eVT := vs.extends.trans eST vs.fits
  have e0T := vv.extends.trans eVT vv.fits
  have kT := bitsBounds_mono bk eST
  have rT := bitsBounds_mono br vt.extends
  have va := addressProgram_verified sT hwT k kT
  have ba : BitsBounds sA a := addressProgram_inBounds sT k kT
  have hwA := va.scoped hwT
  have kA := bitsBounds_mono kT va.extends
  have rA := bitsBounds_mono rT va.extends
  have vn := nullifierProgram_verified sA hwA k r kA rA
  have bn : BitsBounds sN n := nullifierProgram_inBounds sA k r kA rA
  have hwN := vn.scoped hwA
  have eTN := va.extends.trans vn.extends va.fits
  have e0N := e0T.trans eTN (vt.fits ∘ vr.fits ∘ vs.fits ∘ vv.fits)
  have kN := bitsBounds_mono kA vn.extends
  have hhN := bitsBounds_mono hSigBound e0N
  have vm := macProgram_verified sN hwN (slot != 0) k hSig kN hhN
  have bm : BitsBounds sM m := macProgram_inBounds sN (slot != 0) k hSig kN hhN
  have hwM := vm.scoped hwN
  have eAM := vn.extends.trans vm.extends vn.fits
  have eTM := va.extends.trans eAM va.fits
  have eVM := eVT.trans eTM (vt.fits ∘ vr.fits ∘ vs.fits)
  have vM : ValueBounds sM v := by
    with_reducible exact bitsBounds_mono bv eVM
  have aM : BitsBounds sM a := bitsBounds_mono ba eAM
  have rM : BitsBounds sM r := bitsBounds_mono rA eAM
  have tM : BitsBounds sM t := bitsBounds_mono bt eTM
  have bMSB : ValueBounds sM (valueMSB v) := by
    with_reducible exact valueMSB_bounds sM v vM
  have vl : Program.Verified sM pL
      (fun g => BitsValid g a ∧ BitsValid g (valueMSB v) ∧ BitsValid g r ∧ BitsValid g t)
      (fun out g => BitsValid g out ∧ readHash g out = (readNote g a (valueMSB v) r t).commitment) := by
    with_reducible exact commitmentProgram_verified sM hwM a (valueMSB v) r t aM bMSB rM tM
  have bl : BitsBounds sL l := by
    with_reducible exact commitmentProgram_inBounds sM a (valueMSB v) r t aM bMSB rM tM
  have hwL := vl.scoped hwM
  have eML := vl.extends
  have eNL := vm.extends.trans eML vm.fits
  have eAL := vn.extends.trans eNL vn.fits
  have eTL := va.extends.trans eAL va.fits
  have eRL := vt.extends.trans eTL vt.fits
  have eSL := vr.extends.trans eRL vr.fits
  have eVL := vs.extends.trans eSL vs.fits
  have e0L := vv.extends.trans eVL vv.fits
  have vL := bitsBounds_mono bv eVL
  have kL := bitsBounds_mono bk eSL
  have rL := bitsBounds_mono br eRL
  have tL := bitsBounds_mono bt eTL
  have aL := bitsBounds_mono ba eAL
  have haL := bitsBounds_mono anchorBound e0L
  have vp := pathFlow sL hwL anchor l v haL bl vL srcPath flag
  have eLP := vp.extends
  have e0P := e0L.trans eLP (vl.fits ∘ vm.fits ∘ vn.fits ∘ va.fits ∘ vt.fits ∘
    vr.fits ∘ vs.fits ∘ vv.fits)
  have inspect (g : Lookup) (h1 : g (.primary 0) = 1) (rows : sL.RowsHold g)
      (hsig : BitsValid g hSig) :
      BitsValid g v ∧ BitsValid g k ∧ BitsValid g r ∧ BitsValid g t ∧
      (BitsValid g a ∧ readHash g a = prfAddr (readSecret g k) 0) ∧
      (BitsValid g n ∧ readHash g n = prfNf (readSecret g k) (readHash g r)) ∧
      (BitsValid g m ∧ readHash g m = prfMac (readSecret g k) slot (readHash g hSig)) ∧
      (BitsValid g l ∧ readHash g l = (readNote g a (valueMSB v) r t).commitment) := by
    have hv := vv.sound g h1 (eVL.rowsHold rows) trivial
    have hk := vs.sound g h1 (eSL.rowsHold rows) trivial
    have hr := vr.sound g h1 (eRL.rowsHold rows) trivial
    have ht := vt.sound g h1 (eTL.rowsHold rows) trivial
    have ha := va.sound g h1 (eAL.rowsHold rows) hk
    have hn := vn.sound g h1 (eNL.rowsHold rows) ⟨hk, hr⟩
    have hm := vm.sound g h1 (eML.rowsHold rows) ⟨hk, hsig⟩
    have hl := vl.sound g h1 rows ⟨ha.1, valueMSB_valid g v hv, hr, ht⟩
    exact ⟨hv, hk, hr, ht, ha, hn, ⟨hm.1, by simpa only [nonceSlot_ne_zero] using hm.2⟩, hl⟩
  have sound (g : Lookup) (h1 : g (.primary 0) = 1) (rows : sP.RowsHold g)
      (hi : BitsValid g hSig ∧ BitsValid g anchor) :
      OldSemantics slot hSig anchor ports g := by
    obtain ⟨hv, hk, hr, ht, ⟨hav, hae⟩, ⟨hnv, hne⟩, ⟨hmv, hme⟩, ⟨hlv, hle⟩⟩ :=
      inspect g h1 (eLP.rowsHold rows) hi.1
    obtain ⟨hpv, hpE, hpM⟩ := vp.sound g h1 rows ⟨hi.2, hlv⟩
    refine ⟨⟨hv, hk, hr, ht, hav, hnv, hmv, hpv⟩, hae, hne, hme, ?_, ?_⟩
    · exact fun hz => hpE (fun he => hz ((valueLC_eq_zero_iff g v h1 hv).mp he))
    · rw [hle, readNote, readNoteValue_valueMSB] at hpM
      exact hpM
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [run]; exact e0P
    · rw [run]; exact vp.fits ∘ vl.fits ∘ vm.fits ∘ vn.fits ∘ va.fits ∘ vt.fits ∘
        vr.fits ∘ vs.fits ∘ vv.fits
    · rw [run]; exact vp.scoped ∘ vl.scoped ∘ vm.scoped ∘ vn.scoped ∘ va.scoped ∘ vt.scoped ∘
        vr.scoped ∘ vs.scoped ∘ vv.scoped
    · rw [run]; exact sound
    · intro _ fits rows ⟨hi, sourceOK⟩
      rw [run]
      obtain ⟨fv, rv, hv⟩ := vv.complete hw fits rows trivial
      obtain ⟨fs, rs, hk⟩ := vs.complete hwV fv rv trivial
      obtain ⟨fr, rr, hr⟩ := vr.complete hwS fs rs trivial
      obtain ⟨ft, rt, ht⟩ := vt.complete hwR fr rr trivial
      have hkT := bitsValid_agrees (eST.agrees fs) bk hk
      have hrT := bitsValid_agrees (vt.extends.agrees fr) br hr
      obtain ⟨fa, ra, ha⟩ := va.complete hwT ft rt hkT
      have hkA := bitsValid_agrees (va.extends.agrees ft) kT hkT
      have hrA := bitsValid_agrees (va.extends.agrees ft) rT hrT
      obtain ⟨fn, rn, _⟩ := vn.complete hwA fa ra ⟨hkA, hrA⟩
      have hkN := bitsValid_agrees (vn.extends.agrees fa) kA hkA
      have hsigN := bitsValid_agrees (e0N.agrees fits) hSigBound hi.1
      obtain ⟨fm, rm, _⟩ := vm.complete hwN fn rn ⟨hkN, hsigN⟩
      have hvM := bitsValid_agrees (eVM.agrees fv) bv hv
      have haM := bitsValid_agrees (eAM.agrees fa) ba ha.1
      have hrM := bitsValid_agrees (eAM.agrees fa) rA hrA
      have htM := bitsValid_agrees (eTM.agrees ft) bt ht
      obtain ⟨fl, rl, hl⟩ := vl.complete hwM fm rm ⟨haM, valueMSB_valid _ v hvM, hrM, htM⟩
      let g := sL.assignment.get
      have readV : readAmount g v = valSrc :=
        (readAmount_agrees (eVL.agrees fv) bv).symm.trans (valueProgram_read s valSrc fits)
      have readS : readSecret g k = secSrc :=
        (readSecret_agrees (eSL.agrees fs) bk).symm.trans
          (readSecret_secretWord _ _ _ (allocatedWord_read sV (secretWord secSrc) fv))
      have readR : readHash g r = rhoSrc :=
        (readHash_agrees (eRL.agrees fr) br).symm.trans
          (readHash_hashWord _ _ _ (allocatedWord_read sS (hashWord rhoSrc) fs))
      have readT : readHash g t = trapSrc :=
        (readHash_agrees (eTL.agrees ft) bt).symm.trans
          (readHash_hashWord _ _ _ (allocatedWord_read sR (hashWord trapSrc) fr))
      have sourceL := inputMatches_agrees s source hSig anchor hSigBound anchorBound (e0L.agrees fits) sourceOK
      have hvL := bitsValid_agrees (eML.agrees fm) vM hvM
      have hkL := bitsValid_agrees (eNL.agrees fn) kN hkN
      have addressL := (va.sound g fl.one (eAL.rowsHold rl) hkL).2
      have pathInput := pathWitnessInput source slot g hSig anchor l v k r t a hvL fl.one
        sourceL readV readS readR readT addressL hl.2
      have haL' := bitsValid_agrees (e0L.agrees fits) anchorBound hi.2
      obtain ⟨fp, rp, _, pathRead, flagRead⟩ := vp.complete hwL fl rl ⟨haL', hl.1, pathInput⟩
      have agree := eLP.agrees fl
      have hm := sound _ fp.one rp ⟨bitsValid_agrees (e0P.agrees fits) hSigBound hi.1,
        bitsValid_agrees (e0P.agrees fits) anchorBound hi.2⟩
      exact ⟨fp, rp, hm, realizeOld source slot hSig anchor ports _ hm
        (inputMatches_agrees s source hSig anchor hSigBound anchorBound (e0P.agrees fits) sourceOK)
        ((readAmount_agrees agree vL).symm.trans readV)
        ((readSecret_agrees agree kL).symm.trans readS)
        ((readHash_agrees agree rL).symm.trans readR)
        ((readHash_agrees agree tL).symm.trans readT) pathRead flagRead⟩
  · rw [run]
    exact ⟨bitsBounds_mono vL eLP, bitsBounds_mono kL eLP, bitsBounds_mono rL eLP,
      bitsBounds_mono tL eLP, bitsBounds_mono aL eLP,
      bitsBounds_mono bn (eNL.trans eLP (vl.fits ∘ vm.fits)),
      bitsBounds_mono bm (eML.trans eLP vl.fits),
      pathProgram_inBounds sL hwL anchor l (valueLC v) haL bl (valueLC_bounds sL v hwL.1 vL) _ _ _⟩

/-- Composition interface: the arbitrary valuation only supplies valid old
    slot inputs, while the actual constructor additionally uses independent
    statement validity and realizes the named old note and public digests. -/
theorem oldProgram_flow (s : Build) (hw : s.system.WellFormed) (source : Source) (slot : Slot)
    (hSig anchor : Vector Bit 256) (hSigBound : BitsBounds s hSig) (anchorBound : BitsBounds s anchor) :
    Program.Flow s (oldProgram source slot hSig anchor)
      (fun get => BitsValid get hSig ∧ BitsValid get anchor)
      (fun get => (BitsValid get hSig ∧ BitsValid get anchor) ∧ OldInputMatches source hSig anchor get)
      (OldSemantics slot hSig anchor) (OldRealizes source slot) :=
  (slotSpec s hw source slot hSig anchor hSigBound anchorBound).1

theorem oldProgram_verified (s : Build) (hw : s.system.WellFormed) (slot : Slot)
    (hSig anchor : Vector Bit 256) (hSigBound : BitsBounds s hSig) (anchorBound : BitsBounds s anchor) :
    Program.Verified s (oldProgram none slot hSig anchor)
      (fun get => BitsValid get hSig ∧ BitsValid get anchor) (OldSemantics slot hSig anchor) := by
  have f := oldProgram_flow s hw none slot hSig anchor hSigBound anchorBound
  refine ⟨f.extends, f.fits, f.scoped, f.sound, ?_⟩
  intro hsc hfit hr h
  obtain ⟨hf, rows, out, _⟩ := f.complete hsc hfit hr ⟨h, trivial⟩
  exact ⟨hf, rows, out⟩

theorem oldProgram_bounds (s : Build) (hw : s.system.WellFormed) (source : Source) (slot : Slot)
    (hSig anchor : Vector Bit 256) (hSigBound : BitsBounds s hSig) (anchorBound : BitsBounds s anchor) :
    OldBounds ((oldProgram source slot hSig anchor).run s).2
      ((oldProgram source slot hSig anchor).run s).1 :=
  (slotSpec s hw source slot hSig anchor hSigBound anchorBound).2

theorem oldProgram_primaryCount (s : Build) (source : Source) (slot : Slot)
    (hSig anchor : Vector Bit 256) :
    ((oldProgram source slot hSig anchor).run s).2.primaryCount = s.primaryCount := by
  simp only [oldProgram, Program.run_bind, Program.run_pure, pathProgram_primaryCount,
    commitmentProgram_primaryCount, macProgram_primaryCount, nullifierProgram_primaryCount,
    addressProgram_primaryCount, allocBits_primaryCount, valueProgram_primaryCount]

end Zcash.Pools.Sprout.Circuit.JoinSplit
