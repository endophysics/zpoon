module

public import Zcash.Pools.Sapling.Circuit.WitnessBuild
public import Zcash.Pools.Sapling.Circuit.WitnessLanes
public import Zcash.Pools.Sapling.Circuit.BlakeProducer

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape
open Zcash.Pools.Sapling.Circuit.System (RowFragment)
open Zcash.Primitives.Pedersen (pointSpec affine)
open Zcash.Primitives.Pedersen.Protocol (noteBits noteRandomness segmentMeaning)

/-- The selected post-commitment rows, together with the original path
    representatives and exact final semantic readbacks. -/
structure TailReady (s t : Tape) (i : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) : Prop where
  next : t.next = 98638
  primary : t.publicInputs = SaplingCircuitKind.spend.primary i
  extension : s.Extends t
  fragments : ∃ rho pack, System.Strict.rhoSite.fragment = some rho ∧
    System.nfPackFragment = some pack ∧ t.Checked (spendTailRows rho pack)
  path : (spendWitness t.get).path = w.path
  currents : spendLayout.merkle.map (·.readCurrent t.get) = currents
  anchor : t.get (.aux 76805) = toField i.anchor
  position : readWord t.get spendPositionBits = w.path.position.toBitVec
  rho : spendRhoAddition.out.read t.get = Concrete.mix w.oldCommitment w.path.position
  rhoEncoding : ∀ j : Fin 256, Blake.Spend.rhoPorts[j].read t.get =
    (Concrete.mix w.oldCommitment w.path.position).representation.getLsbD j.val
  nullifier : Blake.Spend.nfBlock.digestBits t.get = i.nullifier
  limbLo : t.get (.primary 6) = ((i.nullifier.toNat % 2^254 : Nat) : Fr)
  limbHi : t.get (.primary 7) = ((i.nullifier.toNat / 2^254 : Nat) : Fr)

private theorem path_checked (s : Tape) (w : SpendWitness) (currents : WitnessFill.Currents)
    (root : BaseField) (hash : WitnessPath.HashProducer HashRegions.Site.witnessValues)
    (next : s.next = 76805) (path : WitnessPath.Complete s.get w currents root) :
    s.Checked ((List.finRange 32).flatMap (fun j => [System.pathPrefix j, (HashRegions.merkleSite j).fragment])) := by
  have split {f : RowFragment} (hf : f ∈ (List.finRange 32).flatMap
      (fun j => [System.pathPrefix j, (HashRegions.merkleSite j).fragment])) :
      ∃ j : Fin 32, f = System.pathPrefix j ∨ f = (HashRegions.merkleSite j).fragment := by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hf
    exact ⟨j, by simpa using hj⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨j, rfl | rfl⟩ := split hf
    · apply rowsBefore_mono _ (WitnessPath.prefix_rowsBefore j)
      rw [next]
      change 33127 + 1381 * j.val ≤ 76805
      have := j.isLt
      omega
    · apply rowsBefore_mono _ (hash.rowsBefore j)
      rw [next, WitnessPath.merkle_nextAux]
      have := j.isLt
      omega
  · intro f hf
    obtain ⟨j, rfl | rfl⟩ := split hf
    · exact (path.rows j).1
    · exact (path.rows j).2

private theorem positionAt (s : Tape) (w : SpendWitness) (currents : WitnessFill.Currents)
    (root : BaseField) (next : s.next = 76805) (path : WitnessPath.Complete s.get w currents root) :
    s.WordAt spendPositionBits w.path.position.toBitVec := by
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [Vector.length_toList] at hj
    simp only [spendPositionBits, Vector.getElem_toList, Vector.getElem_map, spendLayout,
      Vector.getElem_ofFn, next, before_aux]
    omega
  · intro v hv
    have hm : s.get v ∈ spendPositionBits.toList.map s.get := List.mem_map.mpr ⟨v,hv,rfl⟩
    change s.get v ∈ (spendLayout.merkle.map (·.position)).toList.map s.get at hm
    rw [path.position] at hm
    obtain ⟨b, _, e⟩ := List.mem_map.mp hm
    rw [← e, readBit_bit]
  · have eq := congrArg (fun p : MerklePath => p.position.toBitVec) path.path
    simpa [spendWitness, SpendLayout.witness, SpendLayout.path, spendPositionBits] using eq

private theorem packBefore (s : Tape) (xs : List Var) (c : Fr) (h : ∀ v ∈ xs, Before s.next v) :
    ∀ t ∈ packLC xs c, Before s.next t.var := by
  induction xs generalizing c with
  | nil => simp [packLC]
  | cons x xs ih =>
    intro t ht
    simp only [packLC, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h x (List.mem_cons_self ..)
    · exact ih (c * 2) (fun v hv => h v (List.mem_cons_of_mem _ hv)) t ht

private theorem anchor_checked (s : Tape) (i : SpendInputs) (w : SpendWitness) (root : BaseField)
    (next : s.next = 76806) (primary : s.publicInputs = SaplingCircuitKind.spend.primary i)
    (ha : s.get (.aux 76805) = toField i.anchor) (hr : s.get (.aux 76803) = toField root)
    (value : s.WordAt spendLayout.value w.value.toBitVec) (guard : w.value = 0 ∨ root = i.anchor) :
    s.Checked [System.rootFragment, System.expose 76894 5 76805] := by
  have hb : Before s.next (.aux 76805) := by simp [next]
  have hc : Before s.next (.aux 76803) := by simp [next]
  have h1 := one_of_primary primary
  have hp : s.get (.primary 5) = toField i.anchor := primary_get primary 5
  have fields : bitsField (spendLayout.value.toList.map s.get) = (w.value.toNat : Fr) := by
    have hm : (spendLayout.value.toList.map (readBit ∘ s.get)).map bit = spendLayout.value.toList.map s.get := by
      rw [List.map_map]
      exact List.map_congr_left value.bits.boolean
    rw [← hm, bitsField_bits, ← readWord_toNat, value.read]
    rfl
  have holdRoot : Holds s.get System.rootFragment.rows := by
    change Holds s.get [GadgetRows.root (.aux 76803) (.aux 76805) spendLayout.value.toList]
    simp only [holds_single, GadgetRows.root, Constraint.Holds, LC.eval_cons,
      GadgetRows.eval_nil, one_mul, neg_mul, add_zero, eval_packLC, fields, hr, ha, ← sub_eq_add_neg]
    exact (root_row w.value (toField root) (toField i.anchor)).mpr (guard.imp id (congrArg toField))
  have beforeRoot : RowsBefore s.next System.rootFragment.rows := by
    change RowsBefore s.next [GadgetRows.root (.aux 76803) (.aux 76805) spendLayout.value.toList]
    simp only [rowsBefore_cons, rowsBefore_nil, and_true]
    exact ⟨by simp [GadgetRows.root, term, hb, hc], packBefore _ _ _ value.bits.before, by simp [GadgetRows.root]⟩
  have holdExpose : Holds s.get (System.expose 76894 5 76805).rows := by
    simp only [System.expose, holds_single, System.inputize_holds _ h1]
    exact hp.trans ha.symm
  exact (Checked.single _ _ beforeRoot holdRoot).append <| Checked.single _ _
    (by simp [System.expose, inputize, RowBefore, wire, term, hb]) holdExpose

private theorem position_complete (s : Tape) (position : UInt32) (next : s.next = 76806)
    (h1 : s.get one = 1) (word : s.WordAt spendPositionBits position.toBitVec) :
    let t := s.push (WitnessFixed.fixedValues s.get positionBaseAffine (groupBits spendPositionBits.toList))
    t.next = 76898 ∧ t.Checked [⟨76895, fixedRows positionBaseAffine 76806 (groupBits spendPositionBits.toList)⟩] ∧
      t.PointAt spendPositionOut (position.toNat • positionBaseAffine) := by
  let vals := WitnessFixed.fixedValues s.get positionBaseAffine (groupBits spendPositionBits.toList)
  let t := s.push vals
  have get : t.get = overlay s.get 76806 vals := by rw [get_push, next]
  have endIdx : WitnessFixed.fixedEnd 76806 (groupBits spendPositionBits.toList) = 76898 := by
    rw [WitnessFixed.fixedEnd_groupBits, Vector.length_toList]
    decide
  have nt : t.next = 76898 := by rw [next_push, next, WitnessFixed.fixedValues_size, endIdx]
  have bw (v) (hv : v ∈ spendPositionBits.toList) : Before 76806 v := next ▸ word.bits.before v hv
  have rows := WitnessFixed.fixed_bits_rows s.get positionBaseAffine 76806 _ h1 word.bits.boolean bw
  have br := WitnessFixed.fixed_bits_before positionBaseAffine 76806 _ bw
  have ne : spendPositionBits.toList ≠ [] := by intro h; have := congrArg List.length h; simp at this
  have read := WitnessFixed.fixed_bits_reads s.get positionBaseAffine 76806 _ h1 word.bits.boolean bw ne
  rw [← readWord_toNat, word.read] at read
  have groupNe : groupBits spendPositionBits.toList ≠ [] := by
    generalize spendPositionBits.toList = xs at ne ⊢
    fun_cases groupBits xs <;> simp_all
  have out := WitnessFixed.fixed_out_before 76806 (groupBits spendPositionBits.toList) groupNe
  rw [endIdx] at br out
  exact ⟨nt, Checked.single _ _ (nt ▸ br) (get ▸ rows), ⟨nt ▸ out.1, nt ▸ out.2, get ▸ read⟩⟩

private theorem mix_affine (cm : Affine) (pos : UInt32) :
    (ofAffine (cm + pos.toNat • positionBaseAffine)).val = Concrete.mix (ofAffine cm).val pos := by
  unfold Concrete.mix Zcash.Primitives.Pedersen.Protocol.mix
  change _ = Coordinates.add (ofAffine cm).val (group.scale _ Concrete.primitives.positionBase)
  rw [← positionBase_read]
  change _ = Coordinates.add (ofAffine cm).val (group.scale _ (ofAffine positionBaseAffine).val)
  rw [← nsmul_represented, add_refines, toAffine_ofAffine, toAffine_ofAffine]

private theorem wire_mem {n : Nat} (ports : Vector Blake.Wire n) (i : Fin n) :
    ports[i].var ∈ System.reprPorts ports := List.mem_map.mpr ⟨ports[i], by simp, rfl⟩

private theorem rho_polarity (i : Fin 256) : Blake.Spend.rhoPorts[i].inverted = false := by
  rw [Fin.getElem_fin, Blake.Spend.rhoPorts, Vector.getElem_map]

private theorem rho_port_read {s : Tape} {p : Point}
    (read : s.ReprAt System.Strict.rhoSite (System.reprPorts Blake.Spend.rhoPorts) p) (i : Fin 256) :
    Blake.Spend.rhoPorts[i].read s.get = p.representation.getLsbD i.val := by
  have hi := congrArg (fun xs : List Bool => xs[i.val]?) read.repr
  have hleft : i.val < ((System.reprPorts Blake.Spend.rhoPorts).map (readBit ∘ s.get)).length := by
    simp [System.reprPorts]
  have hright : i.val < (NoteTree.leBits 256 p.representation.toNat).length := by simp
  rw [List.getElem?_eq_getElem hleft, List.getElem?_eq_getElem hright, Option.some.injEq] at hi
  have pol := rho_polarity i
  simp only [Fin.getElem_fin] at pol
  simpa only [System.reprPorts, List.getElem_map, Vector.getElem_toList, NoteTree.leBits, List.getElem_ofFn,
    Function.comp_apply, Blake.Wire.read, pol, Bool.xor_false, Fin.getElem_fin, BitVec.getLsbD] using hi

private theorem cast_base (n : Nat) : toField (baseOfNat n) = (n : Fr) := ZMod.natCast_mod _ _

private def beforeNfRows (rho : RowFragment) : List RowFragment :=
  (List.finRange 32).flatMap (fun j => [System.pathPrefix j, (HashRegions.merkleSite j).fragment]) ++
    [System.rootFragment, System.expose 76894 5 76805,
      ⟨76895, fixedRows positionBaseAffine 76806 (groupBits spendPositionBits.toList)⟩,
      ⟨spendRhoAddition.row, spendRhoAddition.rows⟩, rho]

private structure BeforeNfReady (s q : Tape) (i : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) (root : BaseField) : Prop where
  next : q.next = 77678
  extension : s.Extends q
  rows : ∃ f, System.Strict.rhoSite.fragment = some f ∧ q.Checked (beforeNfRows f)
  path : WitnessPath.Complete q.get w currents root
  anchor : q.get (.aux 76805) = toField i.anchor
  position : q.WordAt spendPositionBits w.path.position.toBitVec
  rho : ∃ p : Affine, q.PointAt spendRhoAddition.out p ∧
    (ofAffine p).val = Concrete.mix w.oldCommitment w.path.position
  rhoBits : q.BitsAt (System.reprPorts Blake.Spend.rhoPorts)
  rhoEncoding : ∀ j : Fin 256, Blake.Spend.rhoPorts[j].read q.get =
    (Concrete.mix w.oldCommitment w.path.position).representation.getLsbD j.val

private theorem spendTailBeforeNf_complete (artifact : Artifact.Validated .spend) (s : Tape) (i : SpendInputs)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField)
    (checked : checkSpend artifact = true) (h : SpendRelation group Concrete.primitives i w)
    (next : s.next = 32613) (primary : s.publicInputs = SaplingCircuitKind.spend.primary i)
    (cm : spendLayout.oldCommitment.read s.get = w.oldCommitment)
    (val : Tape.WordAt s spendLayout.value w.value.toBitVec)
    (path : PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings currents.toList root)
    (guard : w.value = 0 ∨ root = i.anchor)
    (hHash : WitnessPath.HashProducer HashRegions.Site.witnessValues) :
    BeforeNfReady s (spendTailBeforeNf s i w currents) i w currents root := by
  let p := s.push (WitnessPath.values HashRegions.Site.witnessValues s.get w currents)
  let a := p.push #[toField i.anchor]
  let m := a.push (WitnessFixed.fixedValues a.get positionBaseAffine (groupBits spendPositionBits.toList))
  let r := m.addition spendRhoAddition.left spendRhoAddition.right
  let q := r.reprPoint System.Strict.rhoSite
  change BeforeNfReady s q i w currents root
  have h1 := one_of_primary primary
  have ep : s.Extends p := push_extends ..
  have ea : p.Extends a := push_extends ..
  have em : a.Extends m := push_extends ..
  have er : m.Extends r := addition_extends ..
  have eq : r.Extends q := reprPoint_extends ..
  have np : p.next = 76805 := by rw [next_push, next, WitnessPath.values_size _ _ _ _ hHash]
  have na : a.next = 76806 := by rw [next_push, np]; rfl
  have cp : WitnessPath.Complete p.get w currents root := by
    have old : s.get spendLayout.oldCommitment.x = toField w.oldCommitment.u := by
      rw [← cm, XY.read_x]
    rw [get_push, next]
    exact WitnessPath.complete _ _ _ _ _ hHash h1 old path
  have ap : a.get (.aux 76805) = toField i.anchor := by
    rw [get_push, np]
    exact WitnessEdwards.overlay_at _ _ _ 0 (by change 0 < 1; decide)
  have ar : a.get (.aux 76803) = toField root :=
    (ea.get_eq _ (by simp [np])).trans cp.root
  have ac := anchor_checked a i w root na primary ap ar (val.extend (ep.trans ea)) guard
  have pos := (positionAt p w currents root np cp).extend ea
  obtain ⟨nm, mc, mp⟩ := position_complete a w.path.position na h1 pos
  let old := pointSpec (noteBits w.diversifiedBase.representation w.transmissionKey.representation w.value)
    segmentMeaning + w.noteRandomness.val • affine noteRandomness
  have oldEq : (ofAffine old).val = w.oldCommitment :=
    (notePoint_semantics _ _ _ _).trans h.noteCommitment.symm
  have orig : s.PointAt spendLayout.oldCommitment old := by
    refine ⟨by simp [next, spendLayout, adjacentPair], by simp [next, spendLayout, adjacentPair], ?_⟩
    have hp := cm.trans oldEq.symm
    refine ⟨?_, ?_⟩
    · rw [← XY.read_x spendLayout.oldCommitment s.get, hp]
      exact congrArg (fun p : Affine => p.x) (toAffine_ofAffine old)
    · rw [← XY.read_y spendLayout.oldCommitment s.get, hp]
      exact congrArg (fun p : Affine => p.y) (toAffine_ofAffine old)
  obtain ⟨rc, rp⟩ := addition_complete m spendRhoAddition old (w.path.position.toNat • positionBaseAffine)
    h1 nm (orig.extend ((ep.trans ea).trans em)) mp
  have nr : r.next = System.Strict.rhoSite.firstAux := by rw [addition_next, nm]; rfl
  have rhoMeaning : (ofAffine (old + w.path.position.toNat • positionBaseAffine)).val =
      Concrete.mix w.oldCommitment w.path.position := by rw [mix_affine, oldEq]
  have prf := (Bool.and_eq_true_iff.mp checked).2
  simp only [System.spendPrfMatches, System.checkPrfInputs, System.checkPrfRanges, Bool.and_eq_true] at prf
  obtain ⟨⟨⟨⟨⟨ports, ranges⟩, _⟩, _⟩, _⟩, _⟩ := prf
  obtain ⟨u, v, sign, comp, sgn, port, _, _, _⟩ := System.Strict.checkCompiledPorts_data
    _ _ artifact.system _ ports.2
  have pc : System.Strict.rhoSite.ports = some (System.reprPorts Blake.Spend.rhoPorts) := by
    simp [System.Strict.ReprSite.ports, comp, sgn, port]
  obtain ⟨qc, qr⟩ := reprPoint_complete r System.Strict.rhoSite _ nr comp pc ranges.2 h1 rp
  have nq : q.next = 77678 := by rw [reprPoint_next r _ comp, nr]; rfl
  have rhoFragment : System.Strict.rhoSite.fragment = some ⟨System.Strict.rhoSite.firstRow, u.rows ++ v.rows⟩ := by
    simp [System.Strict.ReprSite.fragment, comp]
  have pToQ := ((ea.trans em).trans er).trans eq
  have aToQ := (em.trans er).trans eq
  have pathQ := cp.transfer hHash (fun v hv => pToQ.get_eq v (np ▸ hv))
  refine ⟨nq, ep.trans pToQ, ?_, pathQ, ?_, pos.extend aToQ, ?_, qr.bits, ?_⟩
  · refine ⟨_, rhoFragment, ?_⟩
    have pc := path_checked p w currents root hHash np cp
    have all := (((((pc.extend ea).append ac).extend em).append mc).extend er).append rc
    simpa only [beforeNfRows, List.append_assoc, List.cons_append, List.nil_append] using (all.extend eq).append qc
  · exact (aToQ.get_eq _ (by simp [na])).trans ap
  · exact ⟨_, rp.extend eq, rhoMeaning⟩
  · intro j
    rw [← rhoMeaning]
    exact rho_port_read qr j

private theorem pack_exists (artifact : Artifact.Validated .spend) (checked : checkSpend artifact = true) :
    ∃ pack, System.nfPackFragment = some pack := by
  have prf := (Bool.and_eq_true_iff.mp checked).2
  simp only [System.spendPrfMatches, Bool.and_eq_true] at prf
  have packOk := prf.1.2
  obtain ⟨lo, hi, hlo, hhi, _⟩ := System.checkPack_data artifact.system _ _ packOk
  refine ⟨⟨98775, [System.packOutput 6 lo, System.packOutput 7 hi]⟩, ?_⟩
  change System.packFragment (System.selectOutput Blake.Spend.nfBlock 0 254 (by decide))
    (System.selectOutput Blake.Spend.nfBlock 254 2 (by decide)) = _
  rw [hlo, hhi]
  rfl

private theorem joinTailRows (s : Tape) (rho pack : RowFragment) (h : s.Checked (beforeNfRows rho))
    (hn : s.Checked [System.nfFragment, pack]) : s.Checked (spendTailRows rho pack) := by
  unfold beforeNfRows spendTailRows at *
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.append hn

private theorem nf_checked (s q : Tape) (i : SpendInputs)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField)
    (pack : RowFragment) (hp : System.nfPackFragment = some pack)
    (h : SpendRelation group Concrete.primitives i w)
    (primary : q.publicInputs = SaplingCircuitKind.spend.primary i)
    (nkBits : s.BitsAt (System.reprPorts Blake.Spend.nkPorts))
    (nk : ∀ j : Fin 256, Blake.Spend.nkPorts[j].read s.get = (w.nullifierKey group).getLsbD j.val)
    (ready : BeforeNfReady s q i w currents root) :
    let t := q.push (System.nfValues q.get)
    t.Checked [System.nfFragment, pack] ∧ Blake.Spend.nfBlock.digestBits t.get = i.nullifier := by
  let t := q.push (System.nfValues q.get)
  have nt : t.next = 98638 := by rw [next_push, ready.next, System.nfValues_size]
  have qb := nkBits.extend ready.extension
  have nkr (j : Fin 256) : Blake.Spend.nkPorts[j].read q.get = (w.nullifierKey group).getLsbD j.val := by
    unfold Blake.Wire.read
    rw [ready.extension.get_eq _ (nkBits.before _ (wire_mem _ j))]
    exact nk j
  have qBits : ∀ j : Fin 512, Blake.Spend.nfInput[j].IsBit q.get :=
    System.checked_appendBits q _ _ (fun j => (qb.boolean _ (wire_mem _ j)).symm)
      (fun j => (ready.rhoBits.boolean _ (wire_mem _ j)).symm)
  have digestEq : i.nullifier = Zcash.Primitives.SaplingPRF.prfNf (w.nullifierKey group)
      (Concrete.mix w.oldCommitment w.path.position).representation := h.nullifierIntegrity
  have low : q.get (.primary 6) = ((i.nullifier.toNat % 2^254 : Nat) : Fr) :=
    (primary_get primary 6).trans (cast_base _)
  have high : q.get (.primary 7) = ((i.nullifier.toNat / 2^254 : Nat) : Fr) :=
    (primary_get primary 7).trans (cast_base _)
  have p6 : q.get (.primary 6) =
      (((Zcash.Primitives.SaplingPRF.prfNf (w.nullifierKey group)
        (Concrete.mix w.oldCommitment w.path.position).representation).toNat % 2^254 : Nat) : Fr) := by
    simpa only [← digestEq] using low
  have p7 : q.get (.primary 7) =
      (((Zcash.Primitives.SaplingPRF.prfNf (w.nullifierKey group)
        (Concrete.mix w.oldCommitment w.path.position).representation).toNat / 2^254 : Nat) : Fr) := by
    simpa only [← digestEq] using high
  have ht : t.get = overlay q.get 77678 (System.nfValues q.get) := by rw [get_push, ready.next]
  have ⟨rows, digest⟩ := System.nfPackValues_complete q.get (one_of_primary primary) qBits _ _ nkr ready.rhoEncoding
    p6 p7 hp
  have rows1 : Holds t.get System.nfFragment.rows := by
    intro r hr
    rw [ht]
    exact rows r (List.mem_append_left _ hr)
  have rows2 : Holds t.get pack.rows := by
    intro r hr
    rw [ht]
    exact rows r (List.mem_append_right _ hr)
  have nb : RowsBefore t.next System.nfFragment.rows := by rw [nt]; exact System.nfRowsBefore
  have pb : RowsBefore t.next pack.rows := by rw [nt]; exact System.nfPackRowsBefore hp
  have nfChecked : t.Checked [System.nfFragment, pack] :=
    (Checked.single _ _ nb rows1).append (Checked.single _ _ pb rows2)
  refine ⟨nfChecked, ?_⟩
  exact (congrArg (Blake.Spend.nfBlock.digestBits) ht).trans (digest.trans digestEq.symm)

private theorem finishTail (s q t : Tape) (i : SpendInputs)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField)
    (pack : RowFragment) (hp : System.nfPackFragment = some pack)
    (hHash : WitnessPath.HashProducer HashRegions.Site.witnessValues)
    (ready : BeforeNfReady s q i w currents root)
    (primary : t.publicInputs = SaplingCircuitKind.spend.primary i)
    (e : q.Extends t) (nt : t.next = 98638) (nfChecked : t.Checked [System.nfFragment, pack])
    (digest : Blake.Spend.nfBlock.digestBits t.get = i.nullifier) : TailReady s t i w currents := by
  have low : t.get (.primary 6) = ((i.nullifier.toNat % 2^254 : Nat) : Fr) :=
    (primary_get primary 6).trans (cast_base _)
  have high : t.get (.primary 7) = ((i.nullifier.toNat / 2^254 : Nat) : Fr) :=
    (primary_get primary 7).trans (cast_base _)
  have ct := WitnessPath.Complete.transfer hHash ready.path
    (fun v hv => e.get_eq v (before_mono (by rw [ready.next]; exact Nat.le_add_right 76805 873) hv))
  have curr : spendLayout.merkle.map (·.readCurrent t.get) = currents :=
    Vector.toList_inj.mp (by simpa only [Vector.toList_map] using ct.currents)
  obtain ⟨p, rhoAt, rhoMeaning⟩ := ready.rho
  have rhoRead := (rhoAt.extend e).reads.point.trans rhoMeaning
  have rhoEncoded (j : Fin 256) : Blake.Spend.rhoPorts[j].read t.get =
      (Concrete.mix w.oldCommitment w.path.position).representation.getLsbD j.val := by
    unfold Blake.Wire.read
    rw [e.get_eq _ (ready.rhoBits.before _ (wire_mem _ j))]
    exact ready.rhoEncoding j
  refine ⟨nt, primary, ready.extension.trans e, ?_, ct.path, curr, ?_, (ready.position.extend e).read,
    rhoRead, rhoEncoded, digest, low, high⟩
  · obtain ⟨f, hf, rows⟩ := ready.rows
    exact ⟨f, pack, hf, hp, joinTailRows t f pack (rows.extend e) nfChecked⟩
  · exact (e.get_eq _ (by simp [ready.next])).trans ready.anchor

/-- Produce and verify every allocation and row after the old commitment,
    including the path and both nullifier limbs even when the value is zero. -/
theorem spendTail_complete (artifact : Artifact.Validated .spend) (s : Tape) (i : SpendInputs)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField)
    (checked : checkSpend artifact = true) (h : SpendRelation group Concrete.primitives i w)
    (next : s.next = 32613) (primary : s.publicInputs = SaplingCircuitKind.spend.primary i)
    (cm : spendLayout.oldCommitment.read s.get = w.oldCommitment)
    (val : Tape.WordAt s spendLayout.value w.value.toBitVec)
    (nkBits : Tape.BitsAt s (System.reprPorts Blake.Spend.nkPorts))
    (nk : ∀ j : Fin 256, Blake.Spend.nkPorts[j].read s.get = (w.nullifierKey group).getLsbD j.val)
    (path : PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings currents.toList root)
    (guard : w.value = 0 ∨ root = i.anchor)
    (hHash : WitnessPath.HashProducer HashRegions.Site.witnessValues) :
    TailReady s (spendTail s i w currents) i w currents := by
  let q := spendTailBeforeNf s i w currents
  let t := q.push (System.nfValues q.get)
  change TailReady s t i w currents
  have ready : BeforeNfReady s q i w currents root :=
    spendTailBeforeNf_complete artifact s i w currents root checked h next primary cm val path guard hHash
  have primaryQ : q.publicInputs = SaplingCircuitKind.spend.primary i := by
    simpa only [q, spendTailBeforeNf, reprPoint_primary, addition_primary, primary_push] using primary
  have primaryT : t.publicInputs = SaplingCircuitKind.spend.primary i :=
    (primary_push q (System.nfValues q.get)).trans primaryQ
  obtain ⟨pack, hp⟩ := pack_exists artifact checked
  obtain ⟨rows, digest⟩ := nf_checked s q i w currents root pack hp h primaryQ nkBits nk ready
  have nt : t.next = 98638 := by rw [next_push, ready.next, System.nfValues_size]
  exact finishTail s q t i w currents root pack hp hHash ready primaryT (push_extends q _) nt rows digest

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
