module

public import Zcash.Pools.Sapling.Circuit.WitnessLanes
public import Zcash.Pools.Sapling.Circuit.WitnessFill

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape WitnessInputs
open Zcash.Primitives.Pedersen (pointSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits segmentMeaning)

/-- Turn equality of represented points into equality on the two physical
    coordinate ports. No curve or scalar decoding of an Output recipient. -/
theorem reads_of_point {σ : Var → Fr} {w : XY} {p : Affine}
    (h : w.read σ = (ofAffine p).val) : Reads σ w p := by
  have ex : toField (ofAffine p).val.u = p.x := by simp [ofAffine]
  have ey : toField (ofAffine p).val.v = p.y := by simp [ofAffine]
  exact ⟨(XY.read_x w σ).symm.trans ((congrArg (toField ∘ Point.u) h).trans ex),
    (XY.read_y w σ).symm.trans ((congrArg (toField ∘ Point.v) h).trans ey)⟩

theorem fits_checked {k : SaplingCircuitKind} {artifact : Artifact.Validated k} {a : Assignment}
    {input : k.Inputs} (hc : check artifact = true) (hsize : Tape.next a = auxCount k)
    (hp : a.publicInputs = k.primary input) : a.Fits artifact.system := by
  obtain ⟨_,_,hn,_⟩ := checked_schedule artifact hc
  have hlen := congrArg List.length hp
  have hzero := congrArg (·[0]?) hp
  exact ⟨by simpa only [Assignment.publicInputs, Array.length_toList, k.primary_length, artifact.primaryCount] using hlen,
    hsize.trans hn.symm, by simpa [Assignment.publicInputs, SaplingCircuitKind.primary] using hzero⟩

theorem hashSite_out (site : HashRegions.Site) (system : System) (hc : site.check system = true) :
    site.compiled.out.x = site.out.x ∧ site.compiled.out.y = site.out.y :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1

private theorem output_note_out {artifact : Artifact.Validated .output} (hc : checkCommon artifact = true) :
    let site := HashRegions.noteSite .output
    site.compiled.out.x = site.out.x ∧ site.compiled.out.y = site.out.y := by
  have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  exact hashSite_out _ _ (List.all_eq_true.mp hs _ (by simp [HashRegions.captureSites]))

set_option maxRecDepth 8192 in
private theorem output_repr_check {artifact : Artifact.Validated .output} (hc : checkCommon artifact = true) :
    let s := HashRegions.noteBaseSite .output
    s.checkPorts artifact.system (HashRegions.reprWires s) = true ∧ s.checkRange = true := by
  have hs := (Bool.and_eq_true_iff.mp hc).2
  unfold HashRegions.checkNoteRepresentations at hs
  simp only [Bool.and_true, Bool.and_eq_true] at hs
  exact hs

private theorem output_epk_bits : outputEpkBits = .aux 2058 :: (auxSpan 2059 251).toList := by
  apply List.ext_getElem (by simp [outputEpkBits,outputLayout])
  intro i hi hj
  cases i with
  | zero =>
    simp only [outputEpkBits, outputLayout, Vector.getElem_toList, auxSpan, Vector.getElem_ofFn,
      List.getElem_cons_zero, Nat.add_zero]
  | succ i =>
    simp only [outputEpkBits, outputLayout, Vector.getElem_toList, auxSpan, Vector.getElem_ofFn,
      List.getElem_cons_succ]
    congr 1
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem output_hash_end : (HashRegions.noteSite .output).compiled.next = 6813 := by decide

private theorem outputWitness_eq (w : OutputWitness) (σ : Var → Fr)
    (gd : outputLayout.diversifiedBase.read σ = w.diversifiedBase)
    (rcv : readWord σ outputLayout.valueRandomness = BitVec.ofFin w.valueRandomness)
    (v : readWord σ outputLayout.value = w.value.toBitVec)
    (ep : readWord σ outputLayout.ephemeralSecret = BitVec.ofFin w.ephemeralSecret)
    (pk : readWord σ outputLayout.recipientWord = w.transmissionKey)
    (rcm : readWord σ outputLayout.noteRandomness = BitVec.ofFin w.noteRandomness) : outputWitness σ = w := by
  cases w
  simp [outputWitness, OutputLayout.witness, gd, rcv, v, ep, pk, rcm]

attribute [local irreducible] WitnessFixed.fixedValues fixedRows
  WitnessInputs.wordValues WitnessEdwards.addFromPorts WitnessVariable.values
  HashRegions.Site.witnessValues System.Strict.ReprSite.witnessValues System.Strict.ReprSite.compile

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private structure OutputPrefixReady (t : Tape) (i : OutputInputs) (w : OutputWitness) (gd : Affine) : Prop where
  next : t.next = 2058
  primary : t.publicInputs = SaplingCircuitKind.output.primary i
  rows : ∃ f, (HashRegions.noteBaseSite .output).fragment = some f ∧ t.Checked (outputPrefixRows f)
  point : PointAt t outputLayout.diversifiedBase gd
  repr : ReprAt t (HashRegions.noteBaseSite .output) (HashRegions.reprWires (HashRegions.noteBaseSite .output)) (ofAffine gd).val
  value : WordAt t outputLayout.value w.value.toBitVec
  rcv : WordAt t outputLayout.valueRandomness (BitVec.ofFin w.valueRandomness)

private theorem outputPrefix_complete (artifact : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness)
    (gd : Affine) (gdr : (ofAffine gd).val = w.diversifiedBase)
    (hc : checkCommon artifact = true) (h : WitnessFill.OutputDomain i w) :
    OutputPrefixReady (outputPrefix i w gd) i w gd := by
  let s0 := Tape.start .output i
  let s1 := s0.value outputValueRegion w.value w.valueRandomness
  let s2 := s1.checkedPoint gd
  let site := HashRegions.noteBaseSite .output
  let s3 := s2.reprPoint site
  change OutputPrefixReady s3 i w gd
  have hp0 : s0.publicInputs = SaplingCircuitKind.output.primary i := primary_start _ _
  have one0 := one_of_primary hp0
  have cv := (output_public_readback (a := s0) h.1 hp0).1
  have cvPort : Reads s0.get outputValueRegion.publicPoint (valuePoint w.value w.valueRandomness) :=
    reads_of_point (cv.trans (h.2.2.valueCommitment.trans (valuePoint_semantics ..).symm))
  obtain ⟨n1,r1,val,rcv⟩ := value_complete .output s0 w.value w.valueRandomness one0 rfl cvPort
  have n1' : s1.next = 1263 := n1
  have e01 : s0.Extends s1 := value_extends ..
  have one1 := (e01.get_eq GadgetRows.one trivial).trans one0
  obtain ⟨r2,gdPort⟩ := point_complete s1 gd 1265 one1 (gdr ▸ h.2.2.baseNonSmall)
  have n2 : s2.next = 1284 := by rw [point_next,n1']
  have pgd : PointAt s2 site.point gd := by
    change PointAt s2 (adjacentPair 1263) gd
    simpa only [n1'] using gdPort
  have rowgd : s2.Checked [⟨1265,checkedBaseRows outputLayout.diversifiedBase 1265⟩] := by
    rw [n1'] at r2
    exact r2
  have ⟨hport,hRange⟩ := output_repr_check hc
  have hported : site.checkPorts artifact.system (HashRegions.reprWires site) = true := hport
  obtain ⟨u,v,sign,comp,sgn,portsEq,_,_,_⟩ := System.Strict.checkCompiledPorts_data site.compile site.firstRow
    artifact.system (HashRegions.reprWires site) hported
  have ports : site.ports = some (HashRegions.reprWires site) := by
    simp only [System.Strict.ReprSite.ports, comp, Bind.bind, Option.bind, pure]
    rw [sgn, portsEq]
  have sidx : s2.next = site.firstAux := n2
  have e12 : s1.Extends s2 := checkedPoint_extends ..
  have e23 : s2.Extends s3 := reprPoint_extends ..
  have one2 := (e12.get_eq GadgetRows.one trivial).trans one1
  obtain ⟨r3,reprRead⟩ := reprPoint_complete s2 site gd sidx comp ports hRange one2 pgd
  have n3 : s3.next = 2058 := by rw [reprPoint_next s2 site comp,n2]
  have hfrag : site.fragment = some ⟨site.firstRow,u.rows++v.rows⟩ := by
    simp [System.Strict.ReprSite.fragment, comp]
  have r1' : s1.Checked ([fixedBits outputValueRegion.value] ++ valueTail outputValueRegion) := r1
  have all := (((r1'.extend e12).append rowgd).extend e23).append r3
  refine ⟨n3, ?_, ⟨_,hfrag,?_⟩, pgd.extend e23, reprRead, val.extend (e12.trans e23), rcv.extend (e12.trans e23)⟩
  · simpa only [s3,s2,s1,reprPoint_primary,checkedPoint_primary,value_primary] using hp0
  · simpa only [outputPrefixRows,List.append_assoc,List.cons_append,List.nil_append] using all

private theorem keyLane_complete (s : Tape) (i : OutputInputs) (w : OutputWitness) (gd : Affine)
    (next : s.next = 2058) (hp : s.publicInputs = SaplingCircuitKind.output.primary i)
    (hd : i.Domain) (hg : (ofAffine gd).val = w.diversifiedBase)
    (hEp : i.ephemeralKey = group.scale (Int.ofNat w.ephemeralSecret.val) w.diversifiedBase)
    (hgPort : PointAt s outputLayout.diversifiedBase gd) :
    let t := outputKeyLane s w gd
    t.next = 5575 ∧ s.Extends t ∧ t.publicInputs = SaplingCircuitKind.output.primary i ∧
      t.Checked [⟨2061,outputEpkBits.map boolean⟩,⟨2313,outputEpkRows⟩] ∧
      WordAt t outputLayout.ephemeralSecret (BitVec.ofFin w.ephemeralSecret) := by
  let u := s.word 252 w.ephemeralSecret.val
  let t := u.variableWord gd outputEpkBits
  have one := one_of_primary hp
  obtain ⟨rWord,epBits⟩ := word_complete s (BitVec.ofFin w.ephemeralSecret) 2061 one
  have eb : auxSpan s.next 252 = outputLayout.ephemeralSecret := by rw [next]; rfl
  rw [eb] at rWord epBits
  have nu : u.next = 2310 := by rw [word_next,next]
  have eu : s.Extends u := word_extends ..
  have et : u.Extends t := variableWord_extends ..
  have oneu := (eu.get_eq GadgetRows.one trivial).trans one
  have onet := (et.get_eq GadgetRows.one trivial).trans oneu
  have hb : BitsAt u outputEpkBits := epBits.bits
  rw [output_epk_bits] at hb
  obtain ⟨r5,epkPort⟩ := variableWord_complete u outputLayout.diversifiedBase gd (.aux 2058)
    (auxSpan 2059 251).toList (fun _ => false) 2313 oneu (hgPort.extend eu) hb
  rw [← output_epk_bits, nu] at r5 epkPort
  have eScalar : bitsNat (outputEpkBits.map (readSelect u.get fun _ => false)) = w.ephemeralSecret.val := by
    have read := congrArg BitVec.toNat epBits.read
    rw [readWord_toNat] at read
    exact read
  rw [eScalar] at epkPort
  have epkEq : i.ephemeralKey = (ofAffine (w.ephemeralSecret.val • gd)).val := by
    rw [hEp, ← hg, ← nsmul_represented]
  let p : XY := ⟨.primary 3,.primary 4⟩
  have pub : PointAt t p (w.ephemeralSecret.val • gd) :=
    ⟨trivial,trivial,(eu.trans et).onPoint trivial trivial
      (reads_of_point ((output_public_readback hd hp).2.1.trans epkEq))⟩
  have r : t.Checked [⟨2313,outputEpkRows⟩] := by
    have hb' := r5.before ⟨2313,mulRows outputLayout.diversifiedBase 2310 outputEpkBits⟩ (by simp)
    have hr' := r5.holds ⟨2313,mulRows outputLayout.diversifiedBase 2310 outputEpkBits⟩ (by simp)
    exact Checked.single _ _ ((rowsBefore_append ..).mpr ⟨hb',bindPoint_before _ _ _ pub.x pub.y epkPort.x epkPort.y⟩)
      ((holds_append ..).mpr ⟨hr',bindPoint _ _ _ onet pub epkPort⟩)
  refine ⟨?_, eu.trans et, ?_, ((rWord.extend et).append r), epBits.extend et⟩
  · change (u.variableWord gd outputEpkBits (fun _ => false)).next = _
    rw [output_epk_bits, variableWord_next,nu,Vector.length_toList]
  · simpa only [outputKeyLane,variableWord_primary,word_primary] using hp

private theorem outputTape_complete (artifact : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness)
    (hc : check artifact = true) (h : WitnessFill.OutputDomain i w) :
    let a := outputTape i w (toAffine ⟨w.diversifiedBase,h.2.1⟩)
    a.publicInputs = SaplingCircuitKind.output.primary i ∧ outputWitness a.get = w ∧
      Satisfied artifact.system a := by
  let gd := toAffine ⟨w.diversifiedBase,h.2.1⟩
  let s0 := outputPrefix i w gd
  let s1 := outputKeyLane s0 w gd
  let s2 := s1.word 256 w.transmissionKey.toNat
  let hash := HashRegions.noteSite .output
  let s3 := s2.pedersen hash
  let s4 := s3.noteRandomization outputNoteRegion w.noteRandomness
  change s4.publicInputs = _ ∧ outputWitness s4.get = w ∧ Satisfied artifact.system s4
  have gdr : (ofAffine gd).val = w.diversifiedBase := congrArg Subtype.val (ofAffine_toAffine _)
  have common := (Bool.and_eq_true_iff.mp (check_output_sound_gate hc)).1
  have pre := outputPrefix_complete artifact i w gd gdr common h
  have ⟨n1,e01,hp1,r1,epBits⟩ := keyLane_complete s0 i w gd pre.next pre.primary h.1 gdr h.2.2.ephemeralIntegrity pre.point
  obtain ⟨r2,pkBits⟩ := word_complete s1 w.transmissionKey 5580 (one_of_primary hp1)
  have recEq : auxSpan s1.next 256 = outputLayout.recipientWord := by rw [n1]; rfl
  rw [recEq] at r2 pkBits
  have n2 : s2.next = hash.firstAux := by rw [word_next,n1]; rfl
  have e12 : s1.Extends s2 := word_extends ..
  have e02 := e01.trans e12
  have hp2 : s2.publicInputs = SaplingCircuitKind.output.primary i :=
    (word_primary s1 256 w.transmissionKey.toNat).trans hp1
  let site := HashRegions.noteBaseSite .output
  have aVal := pre.value.extend e02
  have aRepr := pre.repr.extend e02
  have aGd : PointAt s2 site.point gd := pre.point.extend e02
  have hgdRead : (site.point.read s2.get).representation = w.diversifiedBase.representation :=
    congrArg Point.representation (aGd.reads.point.trans gdr)
  have hsR : HashRegions.ReadsRepresentation site s2.get := by
    exact aRepr.repr.trans (congrArg (NoteTree.leBits 256 ∘ BitVec.toNat) (congrArg _ aGd.reads.point.symm))
  have hhBits : BitsAt s2 hash.wires := (aVal.bits.append aRepr.bits).append pkBits.bits
  have hm := HashRegions.noteMessage_bits .output s2.get hsR (by intro h; cases h)
  have hMsg : HashRegions.noteMessage .output s2.get = noteBits w.diversifiedBase.representation w.transmissionKey w.value := by
    unfold HashRegions.noteMessage
    rw [show (HashRegions.noteBase .output s2.get).representation = _ from hgdRead,
      show HashRegions.noteRecipient .output s2.get = _ from pkBits.read]
    change noteBits _ _ (UInt64.ofBitVec (readWord s2.get outputLayout.value)) = _
    rw [aVal.read]
  obtain ⟨r3,content⟩ := pedersen_complete s2 hash (HashRegions.noteMessage .output s2.get) (one_of_primary hp2)
    n2 (by decide) (by decide) hhBits (output_note_out common) hm
  rw [hMsg] at content
  have n3 : s3.next = noteRandomizationStart .output := (pedersen_next s2 hash n2).trans output_hash_end
  have hp3 : s3.publicInputs = SaplingCircuitKind.output.primary i := (pedersen_primary s2 hash).trans hp2
  have hp4 : s4.publicInputs = SaplingCircuitKind.output.primary i :=
    (noteRandomization_primary s3 outputNoteRegion w.noteRandomness).trans hp3
  have e23 : s2.Extends s3 := pedersen_extends ..
  have e34 : s3.Extends s4 := noteRandomization_extends ..
  obtain ⟨n4,r4,rcm,cmPort⟩ := noteRandomization_complete .output s3 w.noteRandomness _ (one_of_primary hp3) n3 content
  have cmEq := h.2.2.noteCommitment.trans (congrArg Point.u (notePoint_semantics ..).symm)
  have cmInput : s4.get (.primary 5) = s4.get outputNoteRegion.addition.out.x := by
    rw [primary_get hp4 5]
    change toField i.cmu = _
    have x : s4.get outputNoteRegion.addition.out.x = _ := cmPort.reads.1
    rw [cmEq, x]
    simp [ofAffine]
  have cmRows : s4.Checked [System.expose 7826 5 7819] := by
    have cmBound := cmPort.x
    refine Checked.single _ _ ?_ ?_
    · simp [System.expose, inputize, RowBefore, show Before s4.next (.aux 7819) from cmBound]
    · exact (holds_single ..).mpr ((inputize_holds _ (one_of_primary hp4) _ _).mpr cmInput)
  obtain ⟨strictFrag,hsr,r0⟩ := pre.rows
  have a1 := (r0.extend e01).append r1
  have a2 := (a1.extend e12).append r2
  have a3 := (a2.extend e23).append r3
  have all := ((a3.extend e34).append r4).append cmRows
  have hsched : outputSchedule = some
      (outputPrefixRows strictFrag ++ [⟨2061,outputEpkBits.map boolean⟩,⟨2313,outputEpkRows⟩,
        ⟨5580,outputLayout.recipientWord.toList.map boolean⟩,hash.fragment] ++
        noteTail outputNoteRegion ++ [System.expose 7826 5 7819]) := by
    unfold outputSchedule
    rw [hsr]
    rfl
  have fit := fits_checked hc (a := s4) n4 hp4
  refine ⟨hp4, ?_, satisfied_of_schedule hc hsched fit ?_⟩
  · exact outputWitness_eq w s4.get (((aGd.extend (e23.trans e34)).reads.point).trans gdr)
      (pre.rcv.extend (e02.trans (e23.trans e34))).read (aVal.extend (e23.trans e34)).read
      (epBits.extend (e12.trans (e23.trans e34))).read (pkBits.extend (e23.trans e34)).read rcm.read
  · apply Checked.holds (s := s4)
    simpa only [noteRegion, outputEpkBits, List.append_assoc, List.cons_append, List.nil_append] using all

/-- General Output completeness over the independent semantic meaning and
    exact checked layout. Every row of the returned assignment is proved. -/
theorem output_complete (artifact : Artifact.Validated .output) (input : OutputInputs) (w : OutputWitness)
    (hc : check artifact = true) (h : WitnessFill.OutputDomain input w) :
    ∃ a : Assignment, output artifact input w = .ok a ∧
      a.publicInputs = SaplingCircuitKind.output.primary input ∧ outputWitness a.get = w ∧
      Satisfied artifact.system a := by
  refine ⟨outputTape input w (toAffine ⟨w.diversifiedBase,h.2.1⟩), ?_, outputTape_complete artifact input w hc h⟩
  simp [output, hc, affine?_of_wellFormed w.diversifiedBase h.2.1]
  rfl

theorem output_check_of_ok {artifact : Artifact.Validated .output} {input : OutputInputs} {w : OutputWitness}
    {a : Assignment} (h : output artifact input w = .ok a) : check artifact = true := by
  by_cases hc : check artifact = true
  · exact hc
  · have hm : check artifact = false := Bool.eq_false_iff.mpr hc
    have refusal : output artifact input w = .error .system := by
      simp only [output, hm, Bool.not_false, ↓reduceIte]
      rfl
    rw [refusal] at h
    contradiction

theorem output_iff_assignment (artifact : Artifact.Validated .output) (input : OutputInputs) (w : OutputWitness)
    (hc : check artifact = true) (hd : input.Domain) :
    WitnessFill.OutputDomain input w ↔ ∃ a : Assignment,
      a.publicInputs = SaplingCircuitKind.output.primary input ∧ outputWitness a.get = w ∧
        Satisfied artifact.system a := by
  constructor
  · intro h
    obtain ⟨a,_,hp,hw,hs⟩ := output_complete artifact input w hc h
    exact ⟨a,hp,hw,hs⟩
  · rintro ⟨a,hp,hw,hs⟩
    rw [← hw]
    exact output_of_checked (check_output_sound_gate hc) hs hd hp

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
