module

public import Zcash.Pools.Sprout.Circuit.JoinSplitNewSpec
public import Zcash.Pools.Sprout.Circuit.NoteProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement

private structure NewCertificate (s : Build) (source : Source) (slot : Slot)
    (phi : Vector Bit 252) (hSig : Vector Bit 256) : Prop where
  verified : Program.Verified s (newProgram source slot phi hSig)
    (NewInputValid phi hSig) (NewMeaning slot phi hSig)
  bounds : let (ports, t) := (newProgram source slot phi hSig).run s
    NewBounds t ports
  reads : s.Fits →
    let (ports, t) := (newProgram source slot phi hSig).run s
    let note := projectNew t.assignment.get ports
    note.value = source.read 0 (fun d => (d.2.new slot).value) ∧
    note.addressKey = source.read 0 (fun d => (d.2.new slot).addressKey) ∧
    note.trapdoor = source.read 0 (fun d => (d.2.new slot).trapdoor)

private theorem runPair (p : Program α) (s : Build) : ∃ a t, p.run s = (a, t) :=
  ⟨(p.run s).1, (p.run s).2, rfl⟩

private theorem runBindAt {s t : Build} {p : Program α} {a : α} {q : α → Program β}
    (run : p.run s = (a, t)) : (p >>= q).run s = (q a).run t := by
  rw [Program.run_bind, run]

/-- Name the result and state of a stage without reducing its synthesis loop. -/
private theorem verifiedAt {s t : Build} {p : Program α} {a : α}
    {pre : Lookup → Prop} {post : α → Lookup → Prop} (run : p.run s = (a, t))
    (h : Program.Verified s p pre post) :
    Program.Verified s (fun _ => (a, t)) pre post := by
  have eq : (show Program α from fun _ => (a, t)).run s = (a, t) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  · have hh := h.extends; rwa [run] at hh
  · have hh := h.fits; rwa [run] at hh
  · have hh := h.scoped; rwa [run] at hh
  · have hh := h.sound; rwa [run] at hh
  · have hh := h.complete; rwa [run] at hh

private theorem bitsBoundsAt {s t : Build} {p : Program (Vector Bit n)} {a : Vector Bit n}
    (run : p.run s = (a, t)) (h : BitsBounds (p.run s).2 (p.run s).1) : BitsBounds t a := by
  rwa [run] at h

private theorem allocBitsAt (s : Build) (bits : Vector Bool n) {t : Build} {out : Vector Bit n}
    (run : (allocBits bits).run s = (out, t)) :
    BitsBounds t out ∧ (s.Fits → readWord t.assignment.get out = bits) := by
  constructor
  · have hb := allocBits_bounds s bits
    rwa [run] at hb
  · intro hs
    ext i hi
    have hr := allocBits_read s bits ⟨i, hi⟩ hs
    rw [run] at hr
    simpa only [readWord, Vector.getElem_map, Fin.getElem_fin] using hr

private theorem newCertificate (s : Build) (hw : s.system.WellFormed) (source : Source)
    (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) : NewCertificate s source slot phi hSig := by
  let amount := source.read 0 fun d => (d.2.new slot).value
  let addressHash := source.read 0 fun d => (d.2.new slot).addressKey
  let trapdoorHash := source.read 0 fun d => (d.2.new slot).trapdoor
  obtain ⟨value, sv, runV⟩ := runPair (valueProgram amount) s
  have vv := verifiedAt runV (valueProgram_verified s amount)
  have bv : BitsBounds sv value := by
    have hh := valueProgram_bounds s amount
    rwa [runV] at hh
  have hphiV : BitsBounds sv phi := bitsBounds_mono hphi vv.extends
  have hsigV : BitsBounds sv hSig := bitsBounds_mono hsig vv.extends
  have hwV : sv.system.WellFormed := vv.scoped hw
  with_reducible
    obtain ⟨rho, sr, runR⟩ := runPair (rhoProgram (slot != 0) phi hSig) sv
    have vr := verifiedAt runR (rhoProgram_verified sv hwV (slot != 0) phi hSig hphiV hsigV)
    have br : BitsBounds sr rho :=
      bitsBoundsAt runR (rhoProgram_inBounds sv (slot != 0) phi hSig hphiV hsigV)
  with_reducible
    obtain ⟨address, sa, runA⟩ := runPair (allocBits (hashWord addressHash)) sr
    have va := verifiedAt runA (allocBits_verified sr (hashWord addressHash))
    have ba := allocBitsAt sr (hashWord addressHash) runA
    obtain ⟨trapdoor, st, runT⟩ := runPair (allocBits (hashWord trapdoorHash)) sa
    have vt := verifiedAt runT (allocBits_verified sa (hashWord trapdoorHash))
    have bt := allocBitsAt sa (hashWord trapdoorHash) runT
  have eat := vt.extends
  have ert := va.extends.trans eat va.fits
  have evt := vr.extends.trans ert vr.fits
  have bvT : ValueBounds st value := bitsBounds_mono bv evt
  have brT : BitsBounds st rho := bitsBounds_mono br ert
  have baT : BitsBounds st address := bitsBounds_mono ba.1 eat
  have hwR : sr.system.WellFormed := vr.scoped hwV
  have hwA : sa.system.WellFormed := va.scoped hwR
  have hwT : st.system.WellFormed := vt.scoped hwA
  with_reducible have bMSB := valueMSB_bounds st value bvT
  with_reducible
    obtain ⟨commitment, t, runC⟩ := runPair (commitmentProgram address (valueMSB value) rho trapdoor) st
  let ports : NewPorts := ⟨value, address, rho, trapdoor, commitment⟩
  have run : (newProgram source slot phi hSig).run s = (ports, t) := by
    unfold newProgram
    with_reducible
      rw [runBindAt runV, runBindAt runR, runBindAt runA, runBindAt runT, runBindAt runC, Program.run_pure]
  with_reducible
    have vc := verifiedAt runC
      (commitmentProgram_verified st hwT address (valueMSB value) rho trapdoor baT bMSB brT bt.1)
  have bc : BitsBounds t commitment := by
    with_reducible
      exact bitsBoundsAt runC
        (commitmentProgram_inBounds st address (valueMSB value) rho trapdoor baT bMSB brT bt.1)
  have etc := vc.extends
  have evc := evt.trans etc (vt.fits ∘ va.fits ∘ vr.fits)
  have erc := ert.trans etc (vt.fits ∘ va.fits)
  have eac := eat.trans etc vt.fits
  have esc := vv.extends.trans evc vv.fits
  have sound (get : Lookup) (h1 : get (.primary 0) = 1) (hr : t.RowsHold get)
      (hi : NewInputValid phi hSig get) : NewMeaning slot phi hSig ports get := by
    have hv := vv.sound get h1 (evc.rowsHold hr) trivial
    have hR := vr.sound get h1 (erc.rowsHold hr) hi
    have ha := va.sound get h1 (eac.rowsHold hr) trivial
    have ht := vt.sound get h1 (etc.rowsHold hr) trivial
    have hc := vc.sound get h1 hr ⟨ha, valueMSB_valid get value hv, hR.1, ht⟩
    refine ⟨hv, ha, hR.1, ht, hc.1, ?_, ?_⟩
    · simpa only [StateT.run, projectNew, ports, nonceSlot_ne_zero] using hR.2
    · simpa only [StateT.run, readNote, projectNew, ports, readNoteValue_valueMSB] using hc.2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [run]; exact esc
    · rw [run]; exact vc.fits ∘ vt.fits ∘ va.fits ∘ vr.fits ∘ vv.fits
    · rw [run]; exact vc.scoped ∘ vt.scoped ∘ va.scoped ∘ vr.scoped ∘ vv.scoped
    · rw [run]; exact sound
    · intro _ hs hrows hi
      rw [run]
      obtain ⟨hfV, hrowsV, hv⟩ := vv.complete hw hs hrows trivial
      have hiV : NewInputValid phi hSig sv.assignment.get :=
        ⟨bitsValid_agrees (vv.extends.agrees hs) hphi hi.1,
          bitsValid_agrees (vv.extends.agrees hs) hsig hi.2⟩
      obtain ⟨hfR, hrowsR, hR⟩ := vr.complete hwV hfV hrowsV hiV
      obtain ⟨hfA, hrowsA, ha⟩ := va.complete hwR hfR hrowsR trivial
      obtain ⟨hfT, hrowsT, ht⟩ := vt.complete hwA hfA hrowsA trivial
      have hvT := bitsValid_agrees (evt.agrees hfV) bv hv
      have hrT := bitsValid_agrees (ert.agrees hfR) br hR.1
      have haT := bitsValid_agrees (eat.agrees hfA) ba.1 ha
      obtain ⟨hfC, hrowsC, _⟩ := vc.complete hwT hfT hrowsT
        ⟨haT, valueMSB_valid _ value hvT, hrT, ht⟩
      have hiC : NewInputValid phi hSig t.assignment.get :=
        ⟨bitsValid_agrees (esc.agrees hs) hphi hi.1, bitsValid_agrees (esc.agrees hs) hsig hi.2⟩
      exact ⟨hfC, hrowsC, sound _ hfC.one hrowsC hiC⟩
  · rw [run]
    exact ⟨bitsBounds_mono bvT etc, bitsBounds_mono baT etc, bitsBounds_mono brT etc,
      bitsBounds_mono bt.1 etc, bc⟩
  · intro hs
    rw [run]
    have hfV := vv.fits hs
    have hfR := vr.fits hfV
    have hfA := va.fits hfR
    have hfT := vt.fits hfA
    have hvalue : readAmount sv.assignment.get value = amount := by
      have hh := valueProgram_read s amount hs
      rwa [runV] at hh
    have haddress := readHash_hashWord _ _ addressHash (ba.2 hfR)
    have htrapdoor := readHash_hashWord _ _ trapdoorHash (bt.2 hfA)
    exact ⟨(readAmount_agrees (evc.agrees hfV) bv).symm.trans hvalue,
      (newReadHash_agrees (eac.agrees hfA) ba.1).symm.trans haddress,
      (newReadHash_agrees (etc.agrees hfT) bt.1).symm.trans htrapdoor⟩

theorem newProgram_primaryCount (s : Build) (source : Source) (slot : Slot)
    (phi : Vector Bit 252) (hSig : Vector Bit 256) :
    ((newProgram source slot phi hSig).run s).2.primaryCount = s.primaryCount := by
  unfold newProgram
  simp only [Program.run_bind, Program.run_pure, commitmentProgram_primaryCount,
    allocBits_primaryCount, rhoProgram_primaryCount, valueProgram_primaryCount]

theorem newProgram_verified (s : Build) (hw : s.system.WellFormed) (source : Source)
    (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) :
    Program.Verified s (newProgram source slot phi hSig) (NewInputValid phi hSig)
      (NewMeaning slot phi hSig) :=
  (newCertificate s hw source slot phi hSig hphi hsig).verified

theorem newProgram_bounds (s : Build) (hw : s.system.WellFormed) (source : Source)
    (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) :
    let (ports, t) := (newProgram source slot phi hSig).run s
    NewBounds t ports := (newCertificate s hw source slot phi hSig hphi hsig).bounds

theorem newProgram_sound (s : Build) (hw : s.system.WellFormed) (source : Source)
    (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) (get : Lookup)
    (h1 : get (.primary 0) = 1) (hr : ((newProgram source slot phi hSig).run s).2.RowsHold get)
    (hi : NewInputValid phi hSig get) :
    NewMeaning slot phi hSig ((newProgram source slot phi hSig).run s).1 get :=
  (newProgram_verified s hw source slot phi hSig hphi hsig).sound get h1 hr hi

private theorem note_eq {n m : Note} (ha : n.addressKey = m.addressKey) (hv : n.value = m.value)
    (hr : n.rho = m.rho) (ht : n.trapdoor = m.trapdoor) : n = m := by
  cases n
  cases m
  simp_all

/-- On a satisfying prefix, the real producers recover the very same new note
    and public commitment specified by the independent JoinSplit relation. -/
theorem newProgram_flow (s : Build) (hw : s.system.WellFormed) (source : Source)
    (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256)
    (hphi : BitsBounds s phi) (hsig : BitsBounds s hSig) :
    Program.Flow s (newProgram source slot phi hSig) (NewInputValid phi hSig)
      (fun get => NewInputValid phi hSig get ∧ NewInputMatches source phi hSig get)
      (NewMeaning slot phi hSig) (NewRealizes source slot) := by
  have cert := newCertificate s hw source slot phi hSig hphi hsig
  have v := cert.verified
  refine ⟨v.extends, v.fits, v.scoped, v.sound, ?_⟩
  intro _ hs hr ⟨hi, hm⟩
  obtain ⟨ht, htrows, htmeaning⟩ := v.complete hw hs hr hi
  refine ⟨ht, htrows, htmeaning, ?_⟩
  cases source with
  | none => exact hm
  | some data =>
    obtain ⟨p, w⟩ := data
    rcases hm with ⟨valid, hph, hhs⟩
    have ag := v.extends.agrees hs
    have hphiEq := (newReadSecret_agrees ag hphi).symm.trans hph
    have hsigEq := (newReadHash_agrees ag hsig).symm.trans hhs
    have hrho := htmeaning.rho_eq.trans
      ((congrArg₂ (fun ph sig => prfRho ph slot sig) hphiEq hsigEq).trans (valid.newRho slot).symm)
    let a := (newProgram (some (p, w)) slot phi hSig).run s
    have reads : (projectNew a.2.assignment.get a.1).value = (w.new slot).value ∧
        (projectNew a.2.assignment.get a.1).addressKey = (w.new slot).addressKey ∧
        (projectNew a.2.assignment.get a.1).trapdoor = (w.new slot).trapdoor := cert.reads hs
    have noteEq : projectNew a.2.assignment.get a.1 = w.new slot :=
      note_eq reads.2.1 reads.1 hrho reads.2.2
    exact ⟨noteEq, htmeaning.commitment_eq.trans ((congrArg Note.commitment noteEq).trans
      (valid.newCommitment slot).symm)⟩

end Zcash.Pools.Sprout.Circuit.JoinSplit
