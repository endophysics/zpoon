import Zcash.Validation.Historical.Ironwood.Acceptance
import Zcash.Block.Supported.Proofs

/-! Read the actual shared buffer by transaction ordinal and pool. The SDK
matrix is a comparison target, never a source of Actions or of ownership. -/
namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Bundle CircuitRevision)
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Validation.Historical.Ironwood.Replay

private def actionInput (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    (a : ActionView) : Option PublicInputs := do
  let cv ← Zcash.Primitives.Pallas.decode a.cv
  let nf ← decodeBase a.nullifier
  let rk ← Zcash.Primitives.Pallas.decode a.rk
  let cmx ← decodeBase a.cmx
  let epk ← Zcash.Primitives.Pallas.decode a.ephemeralKey
  guard (rk ≠ .identity ∧ epk ≠ .identity)
  return ⟨anchor, cv, nf, rk, cmx, V6Projection.Body.enableSpends flags,
    V6Projection.Body.enableOutputs flags, restriction⟩

private theorem actionInput_eq {anchor flags restriction a sig use}
    (h : SourceAction anchor flags restriction a sig use) :
    actionInput anchor flags restriction a = some use.inputs := by
  have cv := (Zcash.Primitives.Pallas.decode_iff _ _).mpr h.cv
  have rk := (Zcash.Primitives.Pallas.decode_iff _ _).mpr h.rk
  have epk := (Zcash.Primitives.Pallas.decode_iff _ _).mpr h.ephemeral
  unfold actionInput
  rw [cv, h.nullifier, rk, h.cmx, epk, ← h.anchor, ← h.spend, ← h.output, ← h.crossAddress]
  simp [h.rkNonidentity, h.ephemeralNonidentity]

private theorem readRows {anchor flags restriction actions signatures uses}
    (rows : SourceRows anchor flags restriction actions signatures uses) :
    actions.mapM (actionInput anchor flags restriction) = some (uses.map ActionUse.inputs) := by
  induction actions generalizing signatures uses with
  | nil => cases signatures <;> cases uses <;> simp_all [SourceRows]
  | cons a rest ih =>
    cases signatures with
    | nil => cases uses <;> simp [SourceRows] at rows
    | cons sig sigs =>
      cases uses with
      | nil => simp [SourceRows] at rows
      | cons use tail =>
        simp [List.mapM_cons, actionInput_eq rows.1, ih rows.2]

private def transactionView : Zcash.Transaction.Supported.View → Option TxView
  | .v5 v => some (.v5 v)
  | .v6 v => some (.v6 v)
  | _ => none

private theorem transactionView_supported (tx : TxView) : transactionView tx.supported = some tx := by
  cases tx <;> rfl

/-- Parse exactly one entire block; never search for an equal proof or row.
Policy selection belongs to the accepted parent, not the transaction format. -/
def inputAt (raw : ByteArray) (ordinal : Nat) (pool : Pool) (rev : CircuitRevision) : Option Input := do
  let block ← (Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩).toOption
  let tx ← transactionView (← block.transactions[ordinal]?)
  let component ← tx.region pool
  let tail ← component.tail
  let anchor ← decodeBase tail.anchor
  let rows ← component.actions.mapM (actionInput anchor tail.flags (pool.crossAddress rev tail.flags))
  return ⟨rev, rows, tail.proof.extract raw⟩

variable {group : GroupOps} {decoder : PointDecoder} {hash : Blake2b256.Interpretation}
  {algorithms : Algorithms} {source : Occurrence} {raw : ByteArray} {plan : Plan}
  {sha : Sha256.Interpretation} {before : State} {receivedAt ordinal : Nat}
  {result : MixedBlockValidation.Accepted} {pool : Pool}

/-- The non-JSON input equation, including the order of every row. The
mixed-step wire theorem recovers the exact decoded block; Pallas decoding
is unique even when the native plan used another faithful implementation. -/
theorem SelectedUse.inputAt_eq
    (selected : SelectedUse group decoder hash algorithms source result.prepared
      result.commitments.projection raw result.receipts plan)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before) :
    inputAt raw source.job.txIndex source.pool .postNu63 = some (input source plan) := by
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ result.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨_, _, wire, _, _, assembled⟩ := (observed.poolComposition parent).1.original.1.commitments.projection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  have parsed := (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr framed
  have orig := selected.accepted.original
  have rows := readRows selected.accepted.inputs.rows
  have revision : source.revision = .postNu63 := selected.revision
  rw [revision] at rows
  simp [inputAt, parsed, Except.toOption, orig.original, transactionView_supported, orig.selected.region,
    orig.selected.tail, selected.accepted.inputs.anchor, rows, input, revision, Occurrence.proofBytes, orig.bytes]

/-- Retained worker observations are data, not a proof of native truth. A
positive comparison can only upgrade the accepted occurrence named here. -/
structure Observation where
  raw : ByteArray
  ordinal : Nat
  pool : Pool
  revision : CircuitRevision
  blockAccepted : Bool
  receiptAccepted : Bool
  signaturesAccepted : Bool

def Observation.owns (r : Observation) (raw : ByteArray) (ordinal : Nat) (pool : Pool)
    (rev : CircuitRevision) : Bool :=
  decide (r.raw = raw ∧ r.ordinal = ordinal ∧ r.pool = pool ∧ r.revision = rev) &&
    r.blockAccepted && r.receiptAccepted && r.signaturesAccepted

/-- The runtime returns the source-derived input only on joint success.
`formalOfMixedStep` supplies the logical interpretation of that result. -/
def publish (r : Observation) (raw : ByteArray) (ordinal : Nat) (pool : Pool)
    (rev : CircuitRevision) (tap : Boundary) : Option Input :=
  if r.owns raw ordinal pool rev then
    (inputAt raw ordinal pool rev).filter fun b => decide (runInput b tap = .formalAccept)
  else none

theorem publish_sound {r : Observation} {tap : Boundary} {rev : CircuitRevision} {b : Input}
    (checked : publish r raw ordinal pool rev tap = some b) :
    r.owns raw ordinal pool rev = true ∧ inputAt raw ordinal pool rev = some b ∧
    Supported b ∧ tap.matchesInput b = true ∧ tap.description = postNu63.description ∧
    tap.Transcript ∧ b.Accepted postNu63 := by
  unfold publish at checked
  split at checked
  · rename_i owns
    obtain ⟨same, ok⟩ := Option.filter_eq_some_iff.mp checked
    exact ⟨owns, same, runInput_sound (of_decide_eq_true ok)⟩
  · contradiction

/-- Public adoption. All evidence about acceptance, including signature
meaning, comes from the original mixed observation and its provider.
No Action list, plan, replay equality, or proof consequence is a premise. -/
theorem formalOfMixedStep {native : HistoricalPrimitives} {tx : Transaction} {bundle : Bundle}
    {r : Observation} {tap : Boundary} {b : Input}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (policy : pool.revision result.prepared.era = some .postNu63)
    (checked : publish r raw ordinal pool .postNu63 tap = some b) :
    ∃ source plan, source.pool = pool ∧ source.job.txIndex = ordinal ∧ b = input source plan ∧
      FormalUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan ∧
      tap.matchesInput (input source plan) = true ∧ tap.description = postNu63.description ∧ tap.Transcript := by
  obtain ⟨source, plan, owner, index, _, _, selected⟩ :=
    selectedOfMixedStep observed parent provider adapter atTx present policy
  obtain ⟨_, read, _, columns, key, transcript, accepted⟩ := publish_sound checked
  have fromPlan := selected.inputAt_eq observed parent
  rw [index, owner] at fromPlan
  have same := Option.some.inj (read.symm.trans fromPlan)
  subst b
  exact ⟨source, plan, owner, index, rfl, selected.check_iff.mp
    ((Input.check_iff selected.supported _).mpr accepted), columns, key, transcript⟩

end Zcash.Validation.Historical.Ironwood
