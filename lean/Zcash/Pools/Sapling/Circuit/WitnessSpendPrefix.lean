module

public import Zcash.Pools.Sapling.Circuit.WitnessBuild
public import Zcash.Pools.Sapling.Circuit.WitnessLanes
public import Zcash.Pools.Sapling.Circuit.BlakeProducer

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape
open Zcash.Pools.Sapling.Circuit.System (RowFragment)

set_option maxRecDepth 8192

/-- The state before note Pedersen has the exact selected prefix rows and
    preserves the semantic witness ports, including the shared IVK/NF `nk`. -/
structure PrefixReady (s : Tape) (i : SpendInputs) (w : SpendWitness) : Prop where
  next : s.next = 30623
  primary : s.publicInputs = SaplingCircuitKind.spend.primary i
  fragments : ∃ ak nk gd pk,
    System.Strict.akSite.fragment = some ak ∧ System.Strict.nkSite.fragment = some nk ∧
    (HashRegions.noteBaseSite .spend).fragment = some gd ∧
    HashRegions.spendRecipientSite.fragment = some pk ∧ s.Checked (spendPrefixRows ak nk gd pk)
  ak : spendLayout.authorizationKey.read s.get = w.authorizationKey
  gd : spendLayout.diversifiedBase.read s.get = w.diversifiedBase
  pk : spendLayout.transmissionKey.read s.get = w.transmissionKey
  akBefore : Before s.next spendLayout.authorizationKey.x ∧ Before s.next spendLayout.authorizationKey.y
  gdBefore : Before s.next spendLayout.diversifiedBase.x ∧ Before s.next spendLayout.diversifiedBase.y
  pkBefore : Before s.next spendLayout.transmissionKey.x ∧ Before s.next spendLayout.transmissionKey.y
  randomizer : WordAt s spendLayout.randomizer (BitVec.ofFin w.randomizer)
  provingKey : WordAt s spendLayout.provingKey (BitVec.ofFin w.provingKey)
  value : WordAt s spendLayout.value w.value.toBitVec
  valueRandomness : WordAt s spendLayout.valueRandomness (BitVec.ofFin w.valueRandomness)
  gdRepr : ReprAt s (HashRegions.noteBaseSite .spend) (HashRegions.reprWires (HashRegions.noteBaseSite .spend))
    w.diversifiedBase
  pkRepr : ReprAt s HashRegions.spendRecipientSite (HashRegions.reprWires HashRegions.spendRecipientSite)
    w.transmissionKey
  nkBits : BitsAt s (System.reprPorts Blake.Spend.nkPorts)
  nkRead : ∀ j : Fin 256, Blake.Spend.nkPorts[j].read s.get = (w.nullifierKey group).getLsbD j.val

namespace Tape

theorem BitsAt.wire {s : Tape} {ports : Vector Blake.Wire n} (h : BitsAt s (System.reprPorts ports))
    (j : Fin n) : ports[j].IsBit s.get :=
  (h.boolean _ (List.mem_map.mpr ⟨ports[j], by simp, rfl⟩)).symm

/-- Read the strict little-endian point representation directly at the
    uncomplemented wires consumed by the two BLAKE calls. -/
theorem reprPort_read {s : Tape} {site : System.Strict.ReprSite} {p : Point} {ports : Vector Blake.Wire 256}
    (h : ReprAt s site (System.reprPorts ports) p) (j : Fin 256) (pol : ports[j].inverted = false) :
    ports[j].read s.get = p.representation.getLsbD j.val := by
  have hbit := congrArg (fun xs : List Bool => xs[j.val]?) h.repr
  have hleft : j.val < ((System.reprPorts ports).map (readBit ∘ s.get)).length := by simp [System.reprPorts]
  have hright : j.val < (NoteTree.leBits 256 p.representation.toNat).length := List.length_ofFn.symm ▸ j.isLt
  rw [List.getElem?_eq_getElem hleft, List.getElem?_eq_getElem hright, Option.some.injEq] at hbit
  simp only [Fin.getElem_fin] at pol
  simpa only [System.reprPorts, List.getElem_map, Vector.getElem_toList, NoteTree.leBits, List.getElem_ofFn,
    Function.comp_apply, Blake.Wire.read, pol, Bool.xor_false, Fin.getElem_fin, BitVec.getLsbD] using hbit

end Tape

private theorem extend_one {s t : Tape} (e : s.Extends t) (h : s.get one = 1) : t.get one = 1 :=
  (e.get_eq one trivial).trans h

private theorem reads_of_public {σ : Var → Fr} {loc : XY} {p : Affine}
    (h : loc.read σ = (ofAffine p).val) : Reads σ loc p := by
  have ex : toField (ofAffine p).val.u = p.x := by simp [ofAffine]
  have ey : toField (ofAffine p).val.v = p.y := by simp [ofAffine]
  exact ⟨(XY.read_x loc σ).symm.trans ((congrArg (toField ∘ Point.u) h).trans ex),
    (XY.read_y loc σ).symm.trans ((congrArg (toField ∘ Point.v) h).trans ey)⟩

private theorem fixedScalar_complete (s : Tape) (r : FixedRegion 252) (x : ScalarBits) (h1 : s.get one = 1)
    (hAux : s.next + 252 = r.mulAux) (hBits : auxSpan s.next 252 = r.bits) :
    let t := (s.word 252 x.val).fixedWord r
    t.next = r.mulAux + 750 ∧ t.Checked [fixedBits r, fixedBody r] ∧
      WordAt t r.bits (BitVec.ofFin x) ∧ PointAt t r.out (x.val • r.base) := by
  let u := s.word 252 x.val
  let t := u.fixedWord r
  change t.next = r.mulAux + 750 ∧ t.Checked [fixedBits r, fixedBody r] ∧
    WordAt t r.bits (BitVec.ofFin x) ∧ PointAt t r.out (x.val • r.base)
  have hu : u.next = r.mulAux := (word_next s 252 x.val).trans hAux
  obtain ⟨rb, bits⟩ := word_complete s (BitVec.ofFin x) r.bitRow h1
  have br : u.Checked [fixedBits r] := (congrArg (fun ws : Vector Var 252 =>
    u.Checked [⟨r.bitRow, ws.toList.map boolean⟩]) hBits).mp rb
  have bw : WordAt u r.bits (BitVec.ofFin x) := hBits ▸ bits
  have ne : r.bits.toList ≠ [] := by
    intro eq
    have hl := congrArg List.length eq
    simp only [Vector.length_toList, List.length_nil] at hl
    exact (by decide : 252 ≠ 0) hl
  have h1u : u.get one = 1 := extend_one (word_extends s 252 x.val) h1
  obtain ⟨rf, point⟩ := fixedWord_complete u r (BitVec.ofFin x) h1u hu ne bw
  have e : u.Extends t := fixedWord_extends u r
  have hn : t.next = r.mulAux + 750 := by
    change (u.fixedWord r).next = _
    rw [fixedWord_next, hu, WitnessFixed.fixedEnd_groupBits, Vector.length_toList]
    rfl
  exact ⟨hn, (br.extend e).append rf, bw.extend e, point⟩

private theorem strict_complete (s : Tape) (system : R1CS.System) (site : System.Strict.ReprSite)
    (P : Affine) (ports : List Var) (h1 : s.get one = 1) (hAux : s.next = site.firstAux)
    (hPoint : PointAt s site.point P) (hPorts : site.checkPorts system ports = true) (hRange : site.checkRange = true) :
    let t := s.reprPoint site
    t.next = site.firstAux + 774 ∧ ReprAt t site ports (ofAffine P).val ∧
      ∃ f, site.fragment = some f ∧ t.Checked [f] := by
  obtain ⟨u,v,sign,comp,head,portsEq,_,_,_⟩ := System.Strict.checkCompiledPorts_data site.compile site.firstRow
    system ports hPorts
  have hp : site.ports = some ports := by
    simp [System.Strict.ReprSite.ports, comp, head, portsEq]
  obtain ⟨rows, rep⟩ := reprPoint_complete s site P hAux comp hp hRange h1 hPoint
  refine ⟨(reprPoint_next s site comp).trans (congrArg (· + 774) hAux), rep,
    ⟨site.firstRow,u.rows ++ v.rows⟩, ?_, rows⟩
  simp [System.Strict.ReprSite.fragment, comp]

private theorem ivk_complete (s : Tape) (ak nk : Zcash.Types.Hash32) (h1 : s.get one = 1) (hAux : s.next = 3579)
    (akBits : BitsAt s (System.reprPorts Blake.Spend.akPorts)) (nkBits : BitsAt s (System.reprPorts Blake.Spend.nkPorts))
    (akRead : ∀ j : Fin 256, Blake.Spend.akPorts[j].read s.get = ak.getLsbD j.val)
    (nkRead : ∀ j : Fin 256, Blake.Spend.nkPorts[j].read s.get = nk.getLsbD j.val)
    (selection : System.checkIvkSelection = true) :
    let t := s.push (System.ivkValues s.get)
    t.next = 24539 ∧ t.Checked [System.ivkFragment] ∧ BitsAt t spendIvkBits.toList ∧
      spendIvkValue t.get = Zcash.Primitives.SaplingPRF.crhIvk ak nk := by
  let t := s.push (System.ivkValues s.get)
  have hb : ∀ j : Fin 512, Blake.Spend.ivkInput[j].IsBit s.get :=
    System.checked_appendBits s _ _ akBits.wire nkBits.wire
  have hn : t.next = 24539 := by simp [t,hAux]
  have he : t.get = overlay s.get 3579 (System.ivkValues s.get) := by
    change (s.push _).get = _
    rw [get_push, hAux]
  obtain ⟨rows,_,_⟩ := System.ivkValues_complete s.get h1 hb
  obtain ⟨bits, read⟩ := System.ivkValues_selected s.get h1 hb ak nk akRead nkRead selection
  have selected := System.checkOutputSelection_eq (System.selectOutput Blake.Spend.ivkBlock 0 251 (by decide))
    System.selectedIvkWires selection
  refine ⟨hn, Checked.single _ _ (hn ▸ System.ivkRowsBefore) (he ▸ rows), ⟨?_,?_⟩, he ▸ read⟩
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
    have hj' : j < 251 := by simpa using hj
    have before := System.ivkOutputBefore ⟨0 + j, by omega⟩ _
      (System.selectOutput_get _ _ _ _ _ selected ⟨j,hj'⟩)
    rw [hn]
    simpa only [System.selectedIvkWires, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_toList] using before
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
    have hj' : j < 251 := by simpa using hj
    rw [he]
    simpa only [System.selectedIvkWires, Blake.Wire.IsBit, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_toList]
      using (bits ⟨j,hj'⟩).symm

private theorem ivk_extend {s t : Tape} (bits : BitsAt s spendIvkBits.toList) (e : s.Extends t) :
    spendIvkValue t.get = spendIvkValue s.get := by
  apply Fin.ext
  exact congrArg bitsNat (List.map_congr_left (fun v hv => by
    unfold readSelect
    rw [e.get_eq v (bits.before v hv)]))

set_option maxHeartbeats 600000 in
/-- Produce every selected Spend row before the note commitment from the
    semantic Spend relation. No satisfying assignment or row check is used
    as a premise for the constructed advice. -/
theorem spendPrefix_complete (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (ak gd : Affine) (checked : checkSpend artifact = true) (h : SpendMeaning group Concrete.primitives i w)
    (ha : (ofAffine ak).val = w.authorizationKey) (hg : (ofAffine gd).val = w.diversifiedBase) :
    PrefixReady (spendPrefix i w ak gd) i w := by
  let s0 := Tape.start .spend i
  let s1 := s0.checkedPoint ak
  let s2 := (s1.word 252 w.randomizer.val).fixedWord spendRandomizerRegion
  let s3 := s2.addition spendRkAddition.left spendRkAddition.right
  let s4 := (s3.word 252 w.provingKey.val).fixedWord spendProofKeyRegion
  let s5 := s4.reprPoint System.Strict.akSite
  let s6 := s5.reprPoint System.Strict.nkSite
  let s7 := s6.push (System.ivkValues s6.get)
  let s8 := s7.checkedPoint gd
  let s9 := s8.variableWord gd spendIvkBits.toList spendIvkInverted
  let s10 := s9.value spendValueRegion w.value w.valueRandomness
  let gdSite := HashRegions.noteBaseSite .spend
  let pkSite := HashRegions.spendRecipientSite
  let s11 := s10.reprPoint gdSite
  let s12 := s11.reprPoint pkSite
  change PrefixReady s12 i w
  have one : s0.get GadgetRows.one = 1 := rfl
  have pub := spend_public_readback (a := s0) h.1 (primary_start _ _)
  simp only [checkSpend, Bool.and_eq_true] at checked
  obtain ⟨⟨common,_⟩, prf⟩ := checked
  have note : HashRegions.checkNoteRepresentations artifact = true := (Bool.and_eq_true_iff.mp common).2
  simp only [System.spendPrfMatches, System.checkPrfInputs, System.checkPrfRanges, Bool.and_eq_true] at prf
  have selection := prf.2
  obtain ⟨⟨akPorts,nkPorts⟩,_⟩ := prf.1.1.1.1.1
  obtain ⟨⟨akRange,nkRange⟩,_⟩ := prf.1.1.1.1.2
  simp only [HashRegions.checkNoteRepresentations, Bool.and_eq_true] at note
  obtain ⟨⟨gdPorts,gdRange⟩,⟨pkPorts,pkRange⟩⟩ := note
  obtain ⟨r1,akPoint⟩ := point_complete s0 ak 0 one (ha ▸ h.2.2.authorizationNonSmall)
  have n0 : s0.next = 0 := rfl
  rw [n0] at r1 akPoint
  change s1.Checked [⟨0, checkedBaseRows spendLayout.authorizationKey 2⟩] at r1
  have n1 : s1.next = 21 := (point_next s0 ak).trans (congrArg (· + 21) n0)
  have e01 : s0.Extends s1 := checkedPoint_extends s0 ak
  have one1 := extend_one e01 one
  obtain ⟨n2,r2,arWord,arPoint⟩ := fixedScalar_complete s1 spendRandomizerRegion w.randomizer one1
    (congrArg (· + 252) n1) (congrArg (fun n => auxSpan n 252) n1)
  have e12 : s1.Extends s2 := (word_extends s1 252 w.randomizer.val).trans
    (fixedWord_extends (s1.word 252 w.randomizer.val) spendRandomizerRegion)
  have e23 : s2.Extends s3 := addition_extends s2 spendRkAddition.left spendRkAddition.right
  have one2 := extend_one e12 one1
  have one3 := extend_one e23 one2
  obtain ⟨r3,rkPoint⟩ := addition_complete s2 spendRkAddition ak (w.randomizer.val • spendBaseAffine)
    one2 n2 (akPoint.extend e12) arPoint
  let rkPub : XY := ⟨.primary 1, .primary 2⟩
  have rkEq : i.rk = (ofAffine (ak + w.randomizer.val • spendBaseAffine)).val := by
    rw [h.2.2.spendAuthority, ← ha, ← spendBase_read]
    change group.add (ofAffine ak).val (group.scale _ (ofAffine spendBaseAffine).val) = _
    rw [← nsmul_represented]
    change Coordinates.add (ofAffine ak).val (ofAffine (w.randomizer.val • spendBaseAffine)).val = _
    rw [add_refines, toAffine_ofAffine, toAffine_ofAffine]
  have e03 := e01.trans (e12.trans e23)
  have rkAt0 : PointAt s0 rkPub (ak + w.randomizer.val • spendBaseAffine) :=
    ⟨trivial,trivial,reads_of_public (σ := s0.get) (pub.1.trans rkEq)⟩
  have rkAt := rkAt0.extend e03
  have rRk : s3.Checked [⟨1028,[inputize (.primary 1) spendRkAddition.out.x,
      inputize (.primary 2) spendRkAddition.out.y]⟩] :=
    Checked.single _ _ (bindPoint_before s3 rkPub _ rkAt.x rkAt.y rkPoint.x rkPoint.y)
      (bindPoint rkPub _ _ one3 rkAt rkPoint)
  have n3 : s3.next = 1029 := (addition_next s2 spendRkAddition.left spendRkAddition.right).trans
    (congrArg (· + 6) n2)
  obtain ⟨n4,r4,nsWord,nkPoint⟩ := fixedScalar_complete s3 spendProofKeyRegion w.provingKey one3
    (congrArg (· + 252) n3) (congrArg (fun n => auxSpan n 252) n3)
  have e34 : s3.Extends s4 := (word_extends s3 252 w.provingKey.val).trans
    (fixedWord_extends (s3.word 252 w.provingKey.val) spendProofKeyRegion)
  have e45 : s4.Extends s5 := reprPoint_extends s4 System.Strict.akSite
  have e56 : s5.Extends s6 := reprPoint_extends s5 System.Strict.nkSite
  have e46 := e45.trans e56
  have one4 := extend_one e34 one3
  have one5 := extend_one e45 one4
  have one6 := extend_one e56 one5
  obtain ⟨n5,akRepr,fAk,hAk,r5⟩ := strict_complete s4 artifact.system System.Strict.akSite ak _
    one4 n4 (akPoint.extend (e12.trans (e23.trans e34))) akPorts akRange
  obtain ⟨n6,nkRepr,fNk,hNk,r6⟩ := strict_complete s5 artifact.system System.Strict.nkSite
    (w.provingKey.val • provingBaseAffine) _ one5 n5 (nkPoint.extend e45) nkPorts nkRange
  have nkEq : (ofAffine (w.provingKey.val • provingBaseAffine)).val = Concrete.nullifierKeyPoint w.provingKey := by
    rw [Concrete.nullifierKeyPoint, nsmul_represented, ← provingBase_read]
    rfl
  rw [nkEq] at nkRepr
  have akRepr6 := akRepr.extend e56
  rw [ha] at akRepr6
  have akPol (j : Fin 256) : Blake.Spend.akPorts[j].inverted = false := by
    rw [Fin.getElem_fin, Blake.Spend.akPorts, Vector.getElem_map]
  have nkPol (j : Fin 256) : Blake.Spend.nkPorts[j].inverted = false := by
    rw [Fin.getElem_fin, Blake.Spend.nkPorts, Vector.getElem_map]
  obtain ⟨n7,r7,ivkBits,ivkRead⟩ := ivk_complete s6 w.authorizationKey.representation (w.nullifierKey group)
    one6 n6 akRepr6.bits nkRepr.bits (fun j => reprPort_read akRepr6 j (akPol j))
    (fun j => reprPort_read nkRepr j (nkPol j)) selection
  have e67 : s6.Extends s7 := push_extends s6 (System.ivkValues s6.get)
  have e78 : s7.Extends s8 := checkedPoint_extends s7 gd
  have one7 := extend_one e67 one6
  have one8 := extend_one e78 one7
  obtain ⟨r8,gdPoint⟩ := point_complete s7 gd 24590 one7 (hg ▸ h.2.2.baseNonSmall)
  have gdXY : adjacentPair s7.next = spendLayout.diversifiedBase := by rw [n7]; rfl
  rw [gdXY,n7] at r8
  change s8.Checked [⟨24590, checkedBaseRows spendLayout.diversifiedBase 24541⟩] at r8
  rw [gdXY] at gdPoint
  have n8 : s8.next = 24560 := by rw [point_next,n7]
  obtain ⟨b,bs,ivkList⟩ := List.ne_nil_iff_exists_cons.mp (show spendIvkBits.toList ≠ [] from by
    intro eq
    have hl := congrArg List.length eq
    simp only [Vector.length_toList, List.length_nil] at hl
    exact (by decide : 251 ≠ 0) hl)
  obtain ⟨r9,pkPoint⟩ := variableWord_complete s8 spendLayout.diversifiedBase gd b bs spendIvkInverted 24610
    one8 gdPoint (ivkList ▸ ivkBits.extend e78)
  have hlen : bs.length = 250 := by
    have hl := congrArg List.length ivkList
    simp only [Vector.length_toList, List.length_cons] at hl
    omega
  have n9 : s9.next = 27812 := by
    change (s8.variableWord gd spendIvkBits.toList spendIvkInverted).next = _
    rw [ivkList,variableWord_next,n8,hlen]
  rw [← ivkList,n8] at r9 pkPoint
  change s9.Checked [⟨24610, spendAddressRows⟩] at r9
  have selectedVal : spendIvkValue s8.get = Concrete.primitives.crhIvk w.authorizationKey.representation (w.nullifierKey group) :=
    (ivk_extend ivkBits e78).trans ivkRead
  let pk : Affine := (Concrete.primitives.crhIvk w.authorizationKey.representation (w.nullifierKey group)).val • gd
  have pkEq : (ofAffine pk).val = w.transmissionKey := by
    rw [h.2.2.addressIntegrity, ← hg]
    exact nsmul_represented (Concrete.primitives.crhIvk w.authorizationKey.representation (w.nullifierKey group)).val gd
  change PointAt s9 spendLayout.transmissionKey ((spendIvkValue s8.get).val • gd) at pkPoint
  have pkAt : PointAt s9 spendLayout.transmissionKey pk :=
    (congrArg (fun v : Fin (2^251) => PointAt s9 spendLayout.transmissionKey (v.val • gd)) selectedVal).mp pkPoint
  have e89 : s8.Extends s9 := variableWord_extends s8 gd spendIvkBits.toList spendIvkInverted
  have cvAt0 : PointAt s0 spendValueRegion.publicPoint (valuePoint w.value w.valueRandomness) :=
    ⟨trivial,trivial,reads_of_public (σ := s0.get)
      (pub.2.1.trans (h.2.2.valueCommitment.trans (valuePoint_semantics ..).symm))⟩
  have e09 := e03.trans (e34.trans (e46.trans (e67.trans (e78.trans e89))))
  have cvPort := (cvAt0.extend e09).reads
  have one9 := extend_one e89 one8
  obtain ⟨n10,r10,val,rcv⟩ := value_complete .spend s9 w.value w.valueRandomness one9 n9 cvPort
  change s10.Checked ([fixedBits spendValueRegion.value] ++ valueTail spendValueRegion) at r10
  have e910 : s9.Extends s10 := value_extends s9 spendValueRegion w.value w.valueRandomness
  have e1011 : s10.Extends s11 := reprPoint_extends s10 gdSite
  have e1112 : s11.Extends s12 := reprPoint_extends s11 pkSite
  have e1012 := e1011.trans e1112
  have e912 := e910.trans e1012
  have e812 := e89.trans e912
  have e612 := e67.trans (e78.trans e812)
  have one10 := extend_one e910 one9
  have one11 := extend_one e1011 one10
  obtain ⟨n11,gdRepr,fGd,hGd,r11⟩ := strict_complete s10 artifact.system gdSite gd _ one10 n10
    (gdPoint.extend (e89.trans e910)) gdPorts gdRange
  obtain ⟨n12,pkRepr,fPk,hPk,r12⟩ := strict_complete s11 artifact.system pkSite pk _ one11 n11
    (pkAt.extend (e910.trans e1011)) pkPorts pkRange
  have keys := (((((r1.extend e12).append r2).extend e23).append (r3.append rRk)).extend e34).append r4
  have hash := (((((keys.extend e45).append r5).extend e56).append r6).extend e67).append r7
  have value := (((((hash.extend e78).append r8).extend e89).append r9).extend e910).append r10
  have all := (((value.extend e1011).append r11).extend e1112).append r12
  have akFinal := akPoint.extend (e12.trans (e23.trans (e34.trans (e46.trans e612))))
  have gdFinal := gdPoint.extend e812
  have pkFinal := pkAt.extend e912
  have nkFinal := nkRepr.extend e612
  refine ⟨n12, rfl, ⟨fAk,fNk,fGd,fPk,hAk,hNk,hGd,hPk,?_⟩,
    akFinal.reads.point.trans ha, gdFinal.reads.point.trans hg, pkFinal.reads.point.trans pkEq,
    ⟨akFinal.x,akFinal.y⟩, ⟨gdFinal.x,gdFinal.y⟩, ⟨pkFinal.x,pkFinal.y⟩,
    arWord.extend (e23.trans (e34.trans (e46.trans e612))), nsWord.extend (e46.trans e612),
    val.extend e1012, rcv.extend e1012, hg ▸ gdRepr.extend e1112, pkEq ▸ pkRepr,
    nkFinal.bits, fun j => reprPort_read nkFinal j (nkPol j)⟩
  simpa only [spendPrefixRows, List.append_assoc, List.cons_append, List.nil_append] using all

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
