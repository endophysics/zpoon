module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalHistorical
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalSpend

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Circuit (outputWitness spendWitness)
open Zcash.Primitives.Blake2b256.Model (hash)
open SaplingInputs Authorization.Shielded
open SaplingAuthorization (componentOf)
open SaplingCircuit SaplingEquationCircuit

structure LocalCreatorReturns where
  historical : SaplingGroth16.LocalTranscript → Option Assignments
  oldSuffix : MixedShielded.OldRow → List Receipt → Option (List OutputWitness)
  v7 : V7CircuitTranscript → Option Assignments

/-- Original-edge local authorization and scoped extractor laws. The setup
association and matrix checks apply to both historical and V7 extraction. -/
structure LocalCreatorLaws (m : Meaning) (localKeys : SaplingGroth16.Keys) (past : Branch.Path)
    (returns : LocalCreatorReturns) (artifact) (old : List CheckedHistory.AcceptedOccurrence)
    (suffix : List SuffixOccurrence) (pos : Nat) (leaf : BaseField) : Prop where
  historical : ∀ {site edge}, SaplingOutputAt m.sha hash old pos leaf site →
    past.records.reverse[site.blockIndex]? = some edge →
    StateInvariant edge.before ∧ Branch.LocalObserved (Selection.primitives (ProtocolPedersen.meaning m)) localKeys edge
  historicalExtract : ∀ {site edge accepted checked input} {origin : SaplingOutputAt m.sha hash old pos leaf site},
    HistoricalLocalOutput (past := past) (keys := localKeys) origin edge accepted checked input →
    SaplingCircuit.ProofExtraction (selection localKeys artifact) returns.historical checked.transcript
      checked.plan checked.proofBytes
  oldSuffix : ∀ {e i j v row o build c work replies a trees mmr oldLeaves job slot answer inputs},
    ModernOutputAt m past suffix pos leaf e i j (.old v.supported) row o build c work replies a trees mmr oldLeaves →
    OldOutputsAt c.prepared work.plan replies.shielded i v row job slot answer m.shielded inputs →
    (componentOf v).outputs[j]? = some o →
    OldOutputExtraction m.shielded job answer.receipts inputs returns.oldSuffix
  v7Extract : ∀ {e i j tx row o build c work replies a trees mmr oldLeaves v s bs slot b rep answer x},
    ModernOutputAt m past suffix pos leaf e i j (.v7 tx) row o build c work replies a trees mmr oldLeaves →
    (use : V7BundleAt c.prepared work.plan replies.shielded i tx row v s bs slot b rep answer m.shielded) →
    V7OutputAt b rep answer j o x →
    SaplingCircuit.ProofExtraction (selection localKeys artifact) returns.v7 use.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b)

/-- Creator evidence keeps its indexed route and the assignment return, not
just an existential witness that happened to have the same commitment. -/
inductive LocalCreator (m : Meaning) (localKeys : SaplingGroth16.Keys) (past : Branch.Path)
    (returns : LocalCreatorReturns) (artifact) (old : List CheckedHistory.AcceptedOccurrence)
    (suffix : List SuffixOccurrence) (pos : Nat) (leaf : BaseField) : OutputWitness → Prop where
  | historical {site edge accepted checked input assignment raw bytes}
      {origin : SaplingOutputAt m.sha hash old pos leaf site}
      (use : HistoricalLocalOutput (past := past) (keys := localKeys) origin edge accepted checked input)
      (returned : returns.historical checked.transcript = some assignment)
      (satisfied : SatisfiedRows artifact checked.plan assignment)
      (atRaw : assignment.outputs[site.index]? = some raw)
      (proof : checked.proofBytes.outputs site.index = some bytes)
      (valid : (selection localKeys artifact).Checked .output input bytes)
      (meaning : OutputMeaning Coordinates.group Concrete.primitives input (outputWitness raw.get)) :
      LocalCreator m localKeys past returns artifact old suffix pos leaf (outputWitness raw.get)
  | oldSuffix {e i j v row o build c work replies a trees mmr oldLeaves job slot answer inputs assignment input span w}
      (origin : ModernOutputAt m past suffix pos leaf e i j (.old v.supported) row o build c work replies a trees mmr oldLeaves)
      (use : OldOutputsAt c.prepared work.plan replies.shielded i v row job slot answer m.shielded inputs)
      (returned : returns.oldSuffix job answer.receipts = some assignment)
      (indexed : (componentOf v).outputs[j]? = some o ∧
        inputs[j]? = some input ∧ (componentOf v).outputProofs[j]? = some span)
      (opening : SaplingOutputOpening (algorithms m.shielded).outputProof v.bytes j leaf input span assignment w) :
      LocalCreator m localKeys past returns artifact old suffix pos leaf w
  | v7 {e i j tx row o build c work replies a trees mmr oldLeaves v s bs slot b rep answer x assignment raw}
      (origin : ModernOutputAt m past suffix pos leaf e i j (.v7 tx) row o build c work replies a trees mmr oldLeaves)
      (use : V7BundleAt c.prepared work.plan replies.shielded i tx row v s bs slot b rep answer m.shielded)
      (selected : V7OutputAt b rep answer j o x)
      (returned : returns.v7 use.circuitTranscript = some assignment)
      (satisfied : SatisfiedRows artifact (v7CircuitPlan b rep) assignment)
      (atRaw : assignment.outputs[j]? = some raw)
      (proof : localKeys.Computed .output (rep.output x) (x.proof.extract b.source.owner.authCursor.bytes))
      (commitment : (rep.output x).cmu = leaf)
      (meaning : OutputMeaning Coordinates.group Concrete.primitives (rep.output x) (outputWitness raw.get)) :
      LocalCreator m localKeys past returns artifact old suffix pos leaf (outputWitness raw.get)

/-- Read the creator from the same existing historical-prefix / suffix cut.
The V7 checker supplies row truth; it is not an extraction premise. -/
theorem PhysicalOutput.openLocal {m past old suffix pos leaf localKeys returns artifact}
    (origin : PhysicalOutput m past old suffix pos leaf)
    (laws : LocalCreatorLaws m localKeys past returns artifact old suffix pos leaf)
    (v7 : ∀ {p plan es i tx row v s bs k b rep e},
      V7BundleAt p plan es i tx row v s bs k b rep e m.shielded → V7Proofs localKeys b rep)
    (matrices : checkSystems artifact = true) (setup : (selection localKeys artifact).Setup) :
    ∃ creator, LocalCreator m localKeys past returns artifact old suffix pos leaf creator := by
  cases origin with
  | historical source withinPath =>
    obtain ⟨edge, accepted, checked, input, picked⟩ :=
      historicalLocalOutput source withinPath (fun _ atEdge => laws.historical source atEdge)
    obtain ⟨assignment, raw, returned, sat, atRaw, _, _, bytes, exactProof, valid, meaning⟩ :=
      picked.openCircuit matrices setup (laws.historicalExtract picked)
    exact ⟨_, .historical picked returned sat atRaw exactProof valid meaning⟩
  | @modern e i j tx row o build c work replies a trees mmr oldLeaves origin =>
    have step := origin.step
    have atRow := origin.rowAt
    have installed := origin.output
    rcases acceptedFormat step installed.transaction atRow with ⟨v,b,rfl,body⟩ | ⟨tx,joined,digests,rfl,body⟩
    · obtain ⟨job,k,answer,inputs,use,atEffect⟩ := oldOutputsAtOriginal step installed.transaction atRow body installed.output
      obtain ⟨assignment,input,proof,w,returned,atInput,atProof,opening⟩ :=
        use.outputOpening (laws.oldSuffix origin use atEffect) installed.output installed.encoded
      exact ⟨w,.oldSuffix origin use returned ⟨atEffect,atInput,atProof⟩ opening⟩
    · have output := installed.output
      rw [ProtocolPedersen.originalSaplingOutputs,body] at output
      cases own : joined.shielded.sapling with
      | none => simp [own] at output
      | some creator =>
        obtain ⟨s,bs,k,b,rep,answer,use,bEq⟩ := v7BundleAt step installed.transaction atRow body own
        obtain ⟨x, selectedOutput⟩ := use.outputAt (by simpa only [own,Option.elim_some,bEq] using output)
        have checked := v7 use
        obtain ⟨assignment, returned, sat, ordered⟩ :=
          checked.circuitOrdered use.saplingSource matrices setup (laws.v7Extract origin use selectedOutput)
        have atInput : (v7CircuitPlan b rep).outputs[j]? = some (rep.output x) := by
          simp [v7CircuitPlan, List.getElem?_map, selectedOutput.plan]
        obtain ⟨raw, atRaw, _⟩ := sat.outputs.atLeft atInput
        obtain ⟨w, atW, meaning⟩ := ordered.outputs.atLeft atInput
        have projected : (projectAssignment assignment).outputs[j]? = some (outputWitness raw.get) := by
          simp [projectAssignment, List.getElem?_map, atRaw]
        rw [Option.some.inj (atW.symm.trans projected)] at meaning
        have cmu := selectedOutput.input.cmu
        rw [← installed.encoded, decodeBase_encodeBase] at cmu
        exact ⟨_, .v7 origin use selectedOutput returned sat atRaw (checked.outputProof j x selectedOutput.plan)
          (Option.some.inj cmu).symm meaning⟩

theorem LocalCreator.statement {m localKeys past returns artifact old suffix pos leaf w}
    (creator : LocalCreator m localKeys past returns artifact old suffix pos leaf w) :
    ∃ input, input.cmu = leaf ∧ OutputMeaning Coordinates.group Concrete.primitives input w := by
  cases creator with
  | historical use _ _ _ _ _ meaning => exact ⟨_, use.commitment, meaning⟩
  | oldSuffix _ _ _ _ opening => exact ⟨_, opening.commitment, opening.meaning⟩
  | v7 _ _ _ _ _ _ _ cmu meaning => exact ⟨_, cmu, meaning⟩

variable {m past recent q child c work replies i j tx row v s bs k b rep e effect x a artifact returns assignment raw}
  {accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a}

theorem CircuitSpend.ordinary {old suffix localKeys model}
    (spent : CircuitSpend accepted (artifact := artifact) returns assignment raw)
    (anchor : AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix)
    (positive : (spendWitness raw.get).value ≠ 0)
    (laws : LocalCreatorLaws m localKeys past model artifact old suffix (spendWitness raw.get).path.position.toNat
      (spendWitness raw.get).oldCommitment.u)
    (v7 : ∀ {p plan es i tx row v s bs k b rep e},
      V7BundleAt p plan es i tx row v s bs k b rep e m.shielded → V7Proofs localKeys b rep)
    (matrices : checkSystems artifact = true) (setup : (selection localKeys artifact).Setup)
    (noCollision : ¬ PathDiscrepancy old suffix (spendWitness raw.get))
    (opening : ∀ creator, LocalCreator m localKeys past model artifact old suffix (spendWitness raw.get).path.position.toNat
        (spendWitness raw.get).oldCommitment.u creator →
      ¬ SaplingOpening.ExtractionAmbiguity creator (spendWitness raw.get) ∧
      ¬ SaplingOpening.BindingFailure creator (spendWitness raw.get)) :
    ∃ creator, LocalCreator m localKeys past model artifact old suffix (spendWitness raw.get).path.position.toNat
        (spendWitness raw.get).oldCommitment.u creator ∧ SaplingOpening.Agrees creator (spendWitness raw.get) := by
  have origin := (spent.physicalOrigin anchor positive).resolve_right noCollision
  obtain ⟨creator, verified⟩ := origin.openLocal laws v7 matrices setup
  obtain ⟨input, same, meaning⟩ := verified.statement
  have alternatives := SaplingOpening.openingOrFailure meaning spent.meaning
    (cmu := encodeBase (spendWitness raw.get).oldCommitment.u)
    ((decodeBase_encodeBase _).trans (congrArg some same.symm)) rfl
  have excluded := opening creator verified
  exact ⟨creator, verified, alternatives.resolve_right (fun failure => failure.elim excluded.1 excluded.2)⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
