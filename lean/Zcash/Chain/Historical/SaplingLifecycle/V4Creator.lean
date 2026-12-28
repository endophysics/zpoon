module

public import Zcash.Chain.Historical.SaplingV4Proofs
public import Zcash.Chain.Historical.SaplingLifecycle.Creator
public import Zcash.Validation.Historical.SaplingV4Meaning

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical
open SaplingAuthorization (Algorithms Plan Witnesses Ordered spendKey outputKey)

/-- The extractor is indexed by the exact V4 plan, original occurrence, and
paired receipt. The V5/V6 transcript cannot be used for this return. -/
structure Transcript where
  source : Occurrence
  receipt : Receipt
  plan : Plan

def Transcript.batch (t : Transcript) : SaplingV4Batch := SaplingV4.batch t.plan t.source

structure VerifiedProofs (alg : Algorithms) (t : Transcript) : Prop where
  spend : ∀ (index : Nat) (i : SpendInputs), t.plan.spends[index]? = some i →
    ∃ call, t.batch.spends[index]? = some call ∧ call.inputs = i.instanceValues.map Fin.val ∧
      alg.spendProof spendKey i.instanceValues call.proof
  output : ∀ (index : Nat) (i : OutputInputs), t.plan.outputs[index]? = some i →
    ∃ call, t.batch.outputs[index]? = some call ∧ call.inputs = i.instanceValues.map Fin.val ∧
      alg.outputProof outputKey i.instanceValues call.proof

/-- Proof-only extraction; binding extraction and security are separate. -/
structure ProofModel where
  native : Native
  proofs : Transcript → Option Witnesses

structure ProofEvents (model : ProofModel) (alg : Algorithms) (t : Transcript) : Prop where
  adapter : AdapterMeaning model.native t.source t.receipt
  sound : BatchSound model.native alg t.source.job t.batch
  extraction : VerifiedProofs alg t → ∃ w, model.proofs t = some w ∧
    Ordered Coordinates.group Concrete.primitives t.plan w

end Zcash.Validation.Historical.SaplingV4

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling
open Zcash.Chain.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open MixedBlockValidation (Accepted)
open SaplingAuthorization (Plan Rows Ordered outputKey)
open SaplingHistory (OutputSite)

theorem AcceptedV4SaplingUse.operations {sha hash before raw time result ordinal tx view source receipt plan native}
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (adapter : SaplingV4.AdapterMeaning native source receipt) :
    native.queued source.job (SaplingV4.batch plan source) ∧ native.validated source.job (SaplingV4.batch plan source) :=
  adapter _ use.shape.1.1 use.observed use.shape.1.2.1

theorem AcceptedV4SaplingUse.verifiedProofs {sha hash before raw time result ordinal tx view source receipt plan native alg}
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (adapter : SaplingV4.AdapterMeaning native source receipt)
    (sound : SaplingV4.BatchSound native alg source.job (SaplingV4.batch plan source)) :
    SaplingV4.VerifiedProofs alg ⟨source, receipt, plan⟩ := by
  obtain ⟨queued, validated⟩ := use.operations adapter
  constructor
  · intro index i found
    obtain ⟨_, _, related, row⟩ := use.inputs.spendAt found
    exact ⟨_, row, rfl, (sound.spend queued validated index _ i plan.message row rfl related.rk.valid rfl rfl).1⟩
  · intro index i found
    obtain ⟨_, _, _, row⟩ := use.inputs.outputAt found
    exact ⟨_, row, rfl, sound.output queued validated index _ i row rfl⟩

/-- The exact original V4 Output, decoded public inputs and native call,
with the transaction and receipt at their accepted block ordinal. -/
structure ConcreteV4OutputAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (time : Nat) (result : Accepted) (ordinal index : Nat)
    (tx : Transaction) (view : Zcash.Transaction.V4.View) (cmu : Hash32)
    (source : SaplingV4.Occurrence) (receipt : Receipt) (plan : Plan) (inputs : OutputInputs)
    (row : WireV4.Output.View) : Prop where
  site : OutputSite raw result.commitments.projection.view ordinal index cmu
  use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan
  atRow : source.transaction.saplingOutputs[index]? = some row
  indexed : plan.outputs[index]? = some inputs
  related : SaplingV4.OutputSource Coordinates.group row inputs
  encoded : row.cmu = cmu
  nativeRow : (SaplingV4.batch plan source).outputs[index]? = some (SaplingV4.outputCall raw inputs row)

theorem ConcreteV4OutputAt.commitment {sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row}
    (atOutput : ConcreteV4OutputAt sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row) :
    decodeBase cmu = some inputs.cmu :=
  atOutput.encoded ▸ atOutput.related.cmu

/-- The V4 commitment readback is for the same index as the installed leaf and
as the Output proof call. It does not go through a V5-shaped component. -/
theorem FixedSaplingStep.concreteV4Output {sha hash blocks before raw time result ordinal index}
    {tx : Transaction} {view : Zcash.Transaction.V4.View} {cmu : Hash32}
    (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (selected : tx.saplingCommitments[index]? = some cmu) :
    ∃ source receipt plan inputs row,
      ConcreteV4OutputAt sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row := by
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingCommitments with
    | nil => simp [h] at selected
    | cons => simp [semanticHasSaplingBundle, h]
  obtain ⟨source, receipt, plan, use⟩ := observed.observation.saplingV4Use history.mixed.poolHistory.1 atTx indexed present
  have original := use.composition.original.1.commitments.projection
  have outputs := (SaplingHistory.transactionReadback original atTx indexed).2
  have foundRow : (source.transaction.saplingOutputs.map (·.cmu))[index]? = some cmu := by
    simpa [outputs, SaplingHistory.sourceCommitments, SaplingTreeOccurrences.outputs, List.map_map,
      Function.comp_def, use.transaction] using selected
  rw [List.getElem?_map] at foundRow
  cases atRow : source.transaction.saplingOutputs[index]? with
  | none => simp [atRow] at foundRow
  | some row =>
    have cmuEq : row.cmu = cmu := by simpa [atRow] using foundRow
    obtain ⟨inputs, found, related⟩ := use.inputs.outputs.atLeft atRow
    have nativeRow := use.inputs.outputAt found
    obtain ⟨actual, actualAt, _, call⟩ := nativeRow
    have same := Option.some.inj (actualAt.symm.trans atRow)
    subst actual
    rw [use.original.bytes] at call
    exact ⟨source, receipt, plan, inputs, row, SaplingHistory.outputReadback original atTx selected,
      use, atRow, found, related, cmuEq, call⟩

/-- Extract from the exact V4 batch once, selecting its physical Output index.
There is no creator binding-extraction or balance premise. -/
theorem ConcreteV4OutputAt.extract {sha hash before raw time result ordinal index tx view cmu
    source receipt plan inputs row model alg}
    (selected : ConcreteV4OutputAt sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row)
    (events : SaplingV4.ProofEvents model alg ⟨source, receipt, plan⟩) :
    ∃ assignment, model.proofs ⟨source, receipt, plan⟩ = some assignment ∧
      Ordered Coordinates.group Concrete.primitives plan assignment ∧
      inputs.Admitted Coordinates.group ∧ alg.outputProof outputKey inputs.instanceValues (row.proofSpan.extract raw) ∧
      ∃ opening, assignment.outputs[index]? = some opening ∧ OutputMeaning Coordinates.group Concrete.primitives inputs opening := by
  have verified := selected.use.verifiedProofs events.adapter events.sound
  obtain ⟨assignment, returned, ordered⟩ := events.extraction verified
  obtain ⟨call, atCall, _, proof⟩ := verified.output index inputs selected.indexed
  have same := Option.some.inj (atCall.symm.trans selected.nativeRow)
  subst call
  exact ⟨assignment, returned, ordered, ⟨selected.related.cv.external, selected.related.ephemeral.external⟩,
    proof, ordered.outputs.atLeft selected.indexed⟩

end Zcash.Validation.Historical.UtxoProvenance
