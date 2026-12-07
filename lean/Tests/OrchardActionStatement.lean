import Zcash.Pools.Orchard.Statement.Balance

namespace Tests.OrchardActionStatement

open Zcash.Types
open Zcash.Pools.Orchard.Historical (CircuitRevision)
open Zcash.Pools.Orchard.Statement

private def planeX : BaseField := ⟨pallasQ - 1, by decide⟩
private def pointA : Point := .affine planeX 2 (by decide) (by decide) (by decide)
private def pointB : Point := .affine planeX (baseOfNat (pallasQ - 2)) (by decide) (by decide) (by decide)
private def pointC : Point := .affine
  (baseOfNat 0x1c0000000000000000000000000000000efee2ee4411acfc1303c567b0000003)
  (baseOfNat 0x2b00000000000000000000000000000017076ec9563fb75e8aea5cdf3bfffffc)
  (by decide) (by decide) (by decide)
private def unitA : NonidentityPoint := ⟨pointA, by decide⟩
private def unitB : NonidentityPoint := ⟨pointB, by decide⟩
private def unitC : NonidentityPoint := ⟨pointC, by decide⟩

private def bits (b : BaseField) : ScalarBits :=
  ⟨b.val, Nat.lt_trans b.isLt (by decide : pallasQ < 2^255)⟩

private theorem bits_mod (b : BaseField) : baseOfNat (bits b).val = b :=
  Fin.ext (Nat.mod_eq_of_lt b.isLt)

/-- Model-only clause probes. These operations are deliberately simple and
are not claims of native verification, soundness, or even `GroupLaws`. The
points and the input ranges themselves are the protocol's actual domains. -/
private def tag (p : Point) : Nat := if p = pointA then 1 else if p = pointB then 2 else 0
private def tagged (n : Nat) : Point :=
  match n % 3 with
  | 1 => pointA
  | 2 => pointB
  | _ => .identity

private def modelGroup : GroupOps where
  add a b := tagged (tag a + tag b)
  neg a := tagged (3 - tag a)
  scale s a := tagged ((if s.val = pointC.extract.val then 2 else s.val) * tag a)
  valueBase := pointA
  randomnessBase := pointB
  spendBase := pointA

private def modelPrimitives (oldNote : Option Point := some pointB)
    (newNote : Option Point := some pointC) (ivk : Option Point := some pointC)
    (merkle : Option NonidentityPoint := some unitA) : Primitives where
  groupHash _ message := if message = "r" then pointB else pointA
  sinsemillaCommit domain r _ :=
    if domain = "z.cash:Orchard-NoteCommit" then
      if r = 1 then oldNote else if r = 2 then newNote else none
    else if domain = "z.cash:Orchard-CommitIvk" && r == 3 then ivk else none
  sinsemillaHashToPoint _ _ := merkle
  poseidon nk rho := if nk = 3 ∧ rho = 5 then planeX else 0

private def modelPath : MerklePath := ⟨List.replicate 32 19, by decide, 5⟩
private def modelWitness : AuxiliaryInputs where
  path := modelPath
  oldBase := unitA
  oldTransmission := unitB
  oldValue := 3
  rhoOld := 5
  psiOld := 2
  rcmOld := ⟨pallasR + 1, by decide⟩
  cmOld := pointB
  alpha := ⟨pallasR + 1, by decide⟩
  ak := unitA
  nk := 3
  rivk := ⟨pallasR + 3, by decide⟩
  newBase := unitA
  newTransmission := unitB
  newValue := 2
  psiNew := 6
  rcmNew := ⟨pallasR + 2, by decide⟩
  rcv := ⟨pallasR + 1, by decide⟩

private def modelInputs (cross : Option Bool := some true) : PublicInputs where
  anchor := planeX
  cv := .identity
  nullifier := 0
  rk := pointB
  cmx := pointC.extract
  enableSpends := true
  enableOutputs := true
  disableCrossAddress := cross

private theorem modelMerkle (level : Nat) (a b : ScalarBits) :
    (modelPrimitives).merkleCRH level a b = planeX := rfl

private theorem constantPathTarget {position level leaf siblings anchor allowZero}
    (h : MerkleWalk (modelPrimitives) allowZero position level leaf siblings anchor) :
    anchor = if siblings.isEmpty then leaf else planeX := by
  induction siblings generalizing position level leaf with
  | nil => exact h.symm
  | cons sibling rest ih =>
    obtain ⟨a, b, _, _, step⟩ := h
    have next : (if position % 2 = 0 then modelPrimitives.merkleCRH level a b
        else modelPrimitives.merkleCRH level b a) = planeX := by simp [modelMerkle]
    rw [next] at step
    rcases step with ex | restWalk
    · exact ((by decide : planeX ≠ 0) ex.2).elim
    · simpa using ih restWalk

private theorem modelWalk (position level : Nat) (leaf : BaseField) (siblings : List BaseField) :
    MerkleWalk (modelPrimitives) false position level leaf (siblings ++ [19]) planeX := by
  induction siblings generalizing position level leaf with
  | nil =>
    refine ⟨bits leaf, bits 19, bits_mod _, bits_mod _, Or.inr ?_⟩
    change (if position % 2 = 0 then modelPrimitives.merkleCRH level (bits leaf) (bits 19)
      else modelPrimitives.merkleCRH level (bits 19) (bits leaf)) = planeX
    simp [modelMerkle]
  | cons sibling rest ih =>
    refine ⟨bits leaf, bits sibling, bits_mod _, bits_mod _, Or.inr ?_⟩
    have next : (if position % 2 = 0 then modelPrimitives.merkleCRH level (bits leaf) (bits sibling)
        else modelPrimitives.merkleCRH level (bits sibling) (bits leaf)) = planeX := by
      simp [modelMerkle]
    rw [next]
    exact ih _ _ _

private theorem enableZeroShortcut {p position level leaf siblings anchor}
    (ordinary : MerkleWalk p false position level leaf siblings anchor) :
    MerkleWalk p true position level leaf siblings anchor := by
  induction siblings generalizing position level leaf with
  | nil => exact ordinary
  | cons sibling rest ih =>
    obtain ⟨a, b, ha, hb, step⟩ := ordinary
    exact ⟨a, b, ha, hb, Or.inr (ih (step.resolve_left fun ex => Bool.noConfusion ex.1))⟩

private theorem normalModelAt (revision : CircuitRevision) (cross : Option Bool)
    (arity : (modelInputs cross).CircuitDomain revision) :
    ActionRelation modelGroup (modelPrimitives) revision (modelInputs cross) modelWitness where
  domain := arity
  oldNoteCommitmentIntegrity := Or.inl (by decide)
  merklePathValidity := Or.inr (enableZeroShortcut (modelWalk 5 0 planeX (List.replicate 31 19)))
  valueCommitmentIntegrity := by change (modelInputs).cv = _; decide
  nullifierIntegrity := by change (modelInputs).nullifier = _; decide
  spendAuthority := by change (modelInputs).rk = _; decide
  diversifiedAddressIntegrity := Or.inr ⟨pointC.extract, by decide, by decide⟩
  newNoteCommitmentIntegrity := Or.inl (by
    change modelWitness.newCommitment (modelPrimitives) (modelInputs) = some (modelInputs).cmx
    decide)
  enableSpendCondition := Or.inr rfl
  enableOutputCondition := Or.inr rfl
  crossAddressCondition _ := Or.inr ⟨rfl, rfl⟩

theorem modelPreNu62 :
    ActionRelation modelGroup (modelPrimitives) .insecurePreNu62 (modelInputs none) modelWitness :=
  normalModelAt .insecurePreNu62 none rfl

theorem modelFixedPreNu63 :
    ActionRelation modelGroup (modelPrimitives) .fixedPostNu62 (modelInputs none) modelWitness :=
  normalModelAt .fixedPostNu62 none rfl

theorem modelPostNu63 :
    ActionRelation modelGroup (modelPrimitives) .postNu63 (modelInputs) modelWitness :=
  normalModelAt .postNu63 (some true) rfl

theorem instanceOrderAndArity :
    let inputs : PublicInputs :=
      { modelInputs none with
        anchor := 11
        nullifier := 13
        cmx := 17
        cv := .identity
        rk := pointB
        enableSpends := false
        enableOutputs := true }
    let expected : List BaseField := [11, 0, 0, 13, planeX, baseOfNat (pallasQ - 2), 17, 0, 1]
    inputs.instanceValues = expected ∧
    { inputs with disableCrossAddress := some false }.instanceValues = expected ++ [0] ∧
    { inputs with disableCrossAddress := some true }.instanceValues = expected ++ [1] ∧
    inputs.CircuitDomain .insecurePreNu62 ∧ inputs.CircuitDomain .fixedPostNu62 ∧
    ¬ inputs.CircuitDomain .postNu63 := by decide

theorem fieldBoundary :
    decodeBase (BitVec.ofNat 256 (pallasQ - 1)) = some planeX ∧
    decodeBase (BitVec.ofNat 256 pallasQ) = none ∧ decodeBase 0 = some 0 := by decide

theorem pointEncodingsAndNonidentity :
    Point.Decodes 0 .identity ∧ (modelInputs).Admitted .postNu63 ∧
    Point.Decodes (BitVec.ofNat 256 (pallasQ - 1)) pointA ∧
    Point.Decodes (BitVec.ofNat 256 (pallasQ - 1 + 2^255)) pointB ∧
    ¬ Point.Decodes (BitVec.ofNat 256 (pallasQ - 1)) pointB ∧
    ¬ { modelInputs with rk := .identity }.Admitted .postNu63 := by
  decide

theorem noncanonicalPointX (pt : Point) : ¬ Point.Decodes (BitVec.ofNat 256 pallasQ) pt := by
  intro h
  exact (by decide : ¬ Hash32.value (BitVec.ofNat 256 pallasQ) % 2^255 < pallasQ)
    (Point.decodes_x_bound h)

theorem nonCurveXStillAField : decodeBase 0 = some 0 ∧
    ¬ (∃ point : NonidentityPoint, point.val.extract = 0) := by
  refine ⟨rfl, ?_⟩
  intro ⟨point, eq⟩
  exact point.property ((Point.extract_eq_zero_iff _).mp eq)

theorem nonexceptionalConclusions :
    modelWitness.oldCommitment (modelPrimitives) = some modelWitness.cmOld ∧
    modelWitness.newCommitment (modelPrimitives) (modelInputs) = some (modelInputs).cmx ∧
    (∃ ivk : BaseField, modelWitness.incomingViewingKey (modelPrimitives) = some ivk ∧
      modelWitness.oldTransmission.val = modelGroup.scale ivk.canonicalScalar modelWitness.oldBase.val) ∧
    modelWitness.path.Ordinary (modelPrimitives) modelWitness.cmOld.extract (modelInputs).anchor :=
  ⟨modelPostNu63.oldNote_of_nonexceptional (by decide),
    modelPostNu63.newNote_of_nonexceptional (by decide),
    modelPostNu63.receiver_of_nonexceptional (by decide),
    modelPostNu63.ordinaryPath (by decide) (fun level a b => by rw [modelMerkle]; decide)⟩

/-- Commitment and address separations change only the corresponding model
primitive outcome. An ordinary wrong value is not an exceptional result. -/
theorem oldNoteSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives (oldNote := some .identity)) .postNu63
      (modelInputs) modelWitness := fun h => (by decide : ¬ _) h.oldNoteCommitmentIntegrity

theorem newNoteSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives (newNote := some .identity)) .postNu63
      (modelInputs) modelWitness := fun h => (by decide : ¬ _) h.newNoteCommitmentIntegrity

theorem addressSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives (ivk := some .identity)) .postNu63
      (modelInputs) modelWitness := by
  intro bad
  obtain ⟨ivk, value, address⟩ := bad.receiver_of_nonexceptional (by decide)
  have ivkZero : ivk = 0 := Option.some.inj value.symm
  subst ivk
  exact (by decide : pointB ≠ .identity) address

theorem merkleSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63
      { modelInputs with anchor := 9 } modelWitness := by
  intro bad
  exact (by decide : (9 : BaseField) ≠ planeX) (constantPathTarget (bad.path_of_nonzero (by decide)))

theorem commitmentSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63 { modelInputs with cv := pointA } modelWitness :=
  fun h => (by decide : ¬ _) h.valueCommitmentIntegrity

theorem nullifierSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63 { modelInputs with nullifier := 1 } modelWitness :=
  fun h => (by decide : ¬ _) h.nullifierIntegrity

theorem spendAuthoritySeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63 { modelInputs with rk := pointA } modelWitness :=
  fun h => (by decide : ¬ _) h.spendAuthority

theorem enableSpendSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63
      { modelInputs with enableSpends := false } modelWitness :=
  fun h => (by decide : ¬ _) h.enableSpendCondition

theorem enableOutputSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63
      { modelInputs with enableOutputs := false } modelWitness :=
  fun h => (by decide : ¬ _) h.enableOutputCondition

theorem exceptionalCommitmentsAndAddress :
    ActionRelation modelGroup (modelPrimitives (oldNote := none) (newNote := none) (ivk := none)) .postNu63
      { modelInputs with cmx := 23 } modelWitness :=
  { modelPostNu63 with
    oldNoteCommitmentIntegrity := Or.inr (by decide)
    diversifiedAddressIntegrity := Or.inl (by decide)
    newNoteCommitmentIntegrity := Or.inr (by decide) }

theorem exceptionalMerkleHash :
    ActionRelation modelGroup (modelPrimitives (merkle := none)) .postNu63
      { modelInputs with anchor := 9 } modelWitness :=
  { modelPostNu63 with merklePathValidity := Or.inr <|
      ⟨bits planeX, bits 19, bits_mod _, bits_mod _, Or.inl ⟨rfl, rfl⟩⟩ }

private def dummyWitness : AuxiliaryInputs := { modelWitness with oldValue := 0, newValue := 0 }
private def dummyInputs : PublicInputs := { modelInputs with anchor := 9, cv := pointB }

/-- Spend is explicitly enabled, membership would fail, but old value is 0. -/
theorem dummyEnabledSpend : ActionRelation modelGroup (modelPrimitives) .postNu63 dummyInputs dummyWitness :=
  { modelPostNu63 with
    merklePathValidity := Or.inl rfl
    valueCommitmentIntegrity := by decide
    enableSpendCondition := Or.inr rfl
    enableOutputCondition := Or.inr rfl }

theorem dummyWithDisabledFlags :
    ActionRelation modelGroup (modelPrimitives) .postNu63
      { dummyInputs with enableSpends := false } dummyWitness ∧
    ActionRelation modelGroup (modelPrimitives) .postNu63
      { dummyInputs with enableOutputs := false } dummyWitness :=
  ⟨{ dummyEnabledSpend with enableSpendCondition := Or.inl rfl },
    { dummyEnabledSpend with enableOutputCondition := Or.inl rfl }⟩

/-- Both receiver components matter, independently, even when both note
values are zero. Changing either component succeeds only with permission. -/
theorem crossAddressSeparatesDummyBase :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63 dummyInputs { dummyWitness with newBase := unitB } :=
  fun h => (by decide : pointA ≠ pointB) (h.sameReceiver_of_restricted rfl rfl).1

theorem crossAddressSeparatesDummyTransmission :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63 dummyInputs
      { dummyWitness with newTransmission := unitA } :=
  fun h => (by decide : pointB ≠ pointA) (h.sameReceiver_of_restricted rfl rfl).2

theorem crossAddressPermittedDummyPostNu63 : ActionRelation modelGroup (modelPrimitives) .postNu63
    { dummyInputs with disableCrossAddress := some false }
    { dummyWitness with newBase := unitB, newTransmission := unitA } :=
  { dummyEnabledSpend with domain := rfl, crossAddressCondition := fun _ => Or.inl rfl }

theorem crossAddressPermittedDummyPreNu63 : ActionRelation modelGroup (modelPrimitives) .fixedPostNu62
    { dummyInputs with disableCrossAddress := none }
    { dummyWitness with newBase := unitB, newTransmission := unitA } :=
  { dummyEnabledSpend with domain := rfl, crossAddressCondition := fun h => CircuitRevision.noConfusion h }

theorem authorizationKeyBothSigns : ActionRelation modelGroup (modelPrimitives) .postNu63
    { modelInputs with rk := pointA } { modelWitness with ak := unitB, alpha := 2 } :=
  { modelPostNu63 with spendAuthority := by decide }

/-- The accepted model uses representatives above r for every trapdoor and
randomizer. A note difference can exceed either endpoint of the public signed domain. -/
theorem valueAndRandomnessDomains :
    let max : UInt64 := 18446744073709551615
    let upper := { modelWitness with oldValue := max, newValue := 0 }
    let lower := { modelWitness with oldValue := 0, newValue := max }
    upper.net = noteMax ∧ lower.net = -noteMax ∧ ¬ SignedBalance upper.net ∧ ¬ SignedBalance lower.net ∧
    pallasR < modelWitness.rcv.val ∧ modelWitness.rcv.toScalar = 1 ∧
    pallasR < modelWitness.rcmOld.val ∧ pallasR < modelWitness.rcmNew.val ∧
    pallasR < modelWitness.rivk.val ∧ pallasR < modelWitness.alpha.val := by
  unfold SignedBalance
  decide

theorem canonicalScalarSeparates :
    let alias : ScalarBits := ⟨pointC.extract.val + pallasQ, by decide⟩
    baseOfNat alias.val = pointC.extract ∧
    modelGroup.scale pointC.extract.canonicalScalar pointA = pointB ∧
    modelGroup.scale alias.toScalar pointA = .identity := by decide

theorem nullifierReducesInBaseFieldBeforeLift :
    (modelPrimitives).deriveNullifier modelGroup 3 5 2 pointB = 0 ∧
    (modelGroup.add (modelGroup.scale (scalarOfInt ((pallasQ : Int) + 1)) pointA) pointB).extract ≠ 0 := by
  decide

/-- New rho is neither an unconstrained auxiliary nor an encryption seed:
changing the public nullifier changes exactly the rho chunk of the note message. -/
theorem newNoteRhoIsPublicNullifier :
    let observed : Primitives :=
      { modelPrimitives with
        sinsemillaCommit := fun _ _ input =>
          if (input.toNat >>> 576) % 2^255 = 29 then some pointC else some pointB }
    modelWitness.newCommitment observed { modelInputs with nullifier := 29 } = some pointC.extract ∧
    modelWitness.newCommitment observed { modelInputs with nullifier := 31 } = some planeX := by decide

theorem noteCommitMessageOrder :
    (noteCommitInput pointA pointB 0x8877665544332211 23 29).toNat =
      (pallasQ - 1) + ((pallasQ - 1 + 2^255) <<< 256) +
        (0x8877665544332211 <<< 512) + (23 <<< 576) + (29 <<< 831) := by decide

/-- Two ordered Merkle layers recognize an alias for the first sibling, not
its reduced LE encoding. The first direction bit is one; the next is zero. -/
private def orderedMerkle : Primitives := { modelPrimitives with
  sinsemillaHashToPoint := fun domain input =>
    if domain = "z.cash:Orchard-MerkleCRH" ∧
        input.toNat = (pallasQ + 4) * 2^10 + (9 <<< 265) then some unitA
    else if input.toNat = 1 + (pallasQ - 1) * 2^10 + (7 <<< 265) then some unitC
    else if input.toNat % 2^10 = 0 then some unitC else some unitA }

theorem merkleOrderAndNoncanonical :
    MerkleWalk orderedMerkle false 1 0 9 [4, 7] pointC.extract ∧
    orderedMerkle.merkleCRH 0 4 9 ≠ planeX ∧
    orderedMerkle.merkleCRH 0 9 ⟨pallasQ + 4, by decide⟩ ≠ planeX := by
  refine ⟨⟨9, ⟨pallasQ + 4, by decide⟩, by decide, by decide, Or.inr <|
    ⟨bits planeX, 7, by decide, by decide, Or.inr ?_⟩⟩, by decide, by decide⟩
  change orderedMerkle.merkleCRH 1 (bits planeX) 7 = pointC.extract
  decide

theorem bindingKeySignAndMultiplicity :
    modelGroup.bindingKey [pointA] 1 = .identity ∧
    modelGroup.bindingKey [pointA] (-1) ≠ .identity ∧
    modelGroup.bindingKey [pointA, pointB] 0 = .identity ∧
    modelGroup.bindingKey [pointA] 0 ≠ modelGroup.bindingKey [pointA, pointB] 0 ∧
    modelGroup.bindingKey [pointA, pointB, pointB] 0 ≠ modelGroup.bindingKey [pointA, pointB] 0 ∧
    modelGroup.bindingKey [pointC, pointA, pointB, pointA] 0 ≠ modelGroup.bindingKey [pointA, pointB] 0 := by
  decide

/-- The net balance can be zero while a present Action transfers a nonzero
value and the derived binding key is nonidentity. -/
theorem presentZeroCanHaveGrossFlow :
    let w := { modelWitness with oldValue := 7, newValue := 7 }
    let i := { modelInputs with cv := pointB }
    ActionRelation modelGroup (modelPrimitives) .postNu63 i w ∧
      totalNet [w] = 0 ∧ w.oldValue = 7 ∧ w.newValue = 7 ∧
      modelGroup.bindingKey [i.cv] 0 ≠ .identity := by
  refine ⟨{ modelPostNu63 with
    merklePathValidity := Or.inr (modelPostNu63.path_of_nonzero (by decide))
    valueCommitmentIntegrity := by decide
    enableSpendCondition := Or.inr rfl
    enableOutputCondition := Or.inr rfl }, ?_⟩
  decide

/-- Two opposite balance errors can disappear in a combined key check while
both component keys differ from their exact expected keys (model only). -/
theorem oppositePoolErrorsMustNotCancel :
    let correct := modelGroup.bindingKey [pointA] 1
    let first := modelGroup.bindingKey [pointA] 0
    let second := modelGroup.bindingKey [pointA] 2
    first ≠ correct ∧ second ≠ correct ∧
      modelGroup.add first second = modelGroup.add correct correct := by decide

theorem residualSharpSingleAction :
    let max : UInt64 := 18446744073709551615
    let upper := { modelWitness with oldValue := max, newValue := 0 }
    let lower := { modelWitness with oldValue := 0, newValue := max }
    residual [upper] (-(2^63)) = noteMax + 2^63 ∧
      residual [lower] (2^63 - 1) = -noteMax - 2^63 + 1 := by decide

theorem smallModelNoWrapRequired : ∃ d : Int, d % 7 = 0 ∧ d ≠ 0 := ⟨7, by decide, by decide⟩

end Tests.OrchardActionStatement
