module

public import Zcash.Runtime.Historical.ScriptSigningCapacity
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Chain.Historical.UtxoSpendable
import all Zcash.Runtime.Historical.ScriptTrace
import all Init.System.ST

@[expose] public section
namespace Zcash.Runtime.Historical.ScriptSigningCapacity
open Lean Zcash.Primitives.Blake2b256 Zcash.Validation.Historical
open Zcash.Pools.Transparent.Script

/-- The nonlocal exchange records each checked frontier, not a reconstruction
of a transaction's batches from independent digests. -/
def captureNative (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (requests : List Batch.Request) : IO (List Batch.Reply) := do
  let replies ← backend.blake requests
  batches.modify (·.push replies)
  return replies

/-- Workspace for retaining the one delivered list, with no change to the
provider's idle state. It does not assert availability of the provider. -/
def RecordAvailable {backend : ScriptBackend.Backend} (provider : ScriptBackend.BlakeProvider backend)
    (batches : ScriptTrace.Batches) : Prop :=
  ∀ rows s, provider.idle s → ∃ t,
    (batches.modify (·.push rows) : IO Unit) s = .ok () t ∧ provider.idle t

private theorem capture_ready {backend : ScriptBackend.Backend} {provider : ScriptBackend.BlakeProvider backend}
    {batches : ScriptTrace.Batches} (record : RecordAvailable provider batches) :
    ScriptBlakeSchedule.ExchangeReady ConcreteBlake.exchange (captureNative backend batches) provider.idle := by
  intro requests legal w ready
  obtain ⟨mid, ran, idle⟩ := ScriptBackend.blake_complete provider legal ready
  obtain ⟨t, saved, done⟩ := record (ConcreteBlake.exchange requests) mid idle
  refine ⟨t, ?_, done⟩
  change EST.bind (backend.blake requests) _ w = _
  simp only [EST.bind,ran]
  change EST.bind (batches.modify (·.push (ConcreteBlake.exchange requests)) : IO Unit) _ mid = _
  simp only [EST.bind,saved]
  rfl

/-- Actual native `ScriptTrace.answer` signing continuation. The parent cut
and the same candidate preparation determine all inherited and earlier
in-block scripts. Neither request legality nor a prior IO result is supplied.
The pure digest identifies the ready arm; legacy SHA uses a different arm. -/
theorem checked_native_verify {backend : ScriptBackend.Backend} (provider : ScriptBackend.BlakeProvider backend)
    {batches : ScriptTrace.Batches} (record : RecordAvailable provider batches)
    {sha raw projection} {prepared : Prepared} {j tx primitives blocks receivedAt}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (history : CheckedHistory.ExecutionHistory Model.hash primitives blocks prepared.before)
    (preparedOk : prepareBlock prepared.before projection.block receivedAt = .ok prepared)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (context : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    {inp input events result} {coin : Output} (inputSite : tx.supported.inputs[input]? = some inp)
    (run : VM.Evaluation (ScriptExecution.context tx input inp) (inp.scriptSig.extract tx.bytes)
      coin.scriptPubKey events result)
    {ordinal trial digest verdict} (site : events[ordinal]? = some (.verify trial digest verdict))
    {job} (jobBound : job < 2 ^ 64) {w} (ready : provider.idle w)
    (signing : IO.Ref (Array VM.Event)) (identity : Json) (localSha : Bool)
    (hash160 : Option (IO.Ref (Array VM.Event))) (profile : ScriptLocal.Profile) :
    let answer := ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job j.txIndex tx
      j.previousOutputs input ordinal trial
    let ctx := Json.mkObj [("source", identity), ("job", toJson job), ("transaction", toJson j.txIndex),
      ("version", toJson (ScriptExecution.version tx)), ("branch", toJson tx.branch), ("input", toJson input),
      ("ordinal", toJson ordinal)]
    ∃ t, provider.idle t ∧ ScriptDigest.messageM (captureNative backend batches) job j.txIndex tx
        j.previousOutputs input ordinal trial w = .ok answer t ∧
      ∀ d : Digest, answer = .ok (.ready d) →
        ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input identity ordinal
          (.verify trial .empty false) false localSha hash160 profile w =
          (if profile.verify.isSome then ScriptBackend.ownedFor backend profile ctx (.verify trial d.val false)
           else backend.call ctx (.verify trial d.val false)) t := by
  obtain ⟨initial, traced, spendable⟩ := UtxoProvenance.checked_prepared_spendable history preparedOk
  have shape := (prepareBlock_success_admission _ _ _ _ preparedOk).shape
  obtain ⟨t, ran, idle⟩ := selected_message source shape selected traced context spendable inputSite run site
    ConcreteBlake.exchange ConcreteBlake.exchange_truth _ (capture_ready record) jobBound ready
  refine ⟨t,idle,ran,?_⟩
  intro d pureDigest
  rw [pureDigest] at ran
  unfold ScriptTrace.answer
  change EST.bind (ScriptDigest.messageM (captureNative backend batches) job j.txIndex tx j.previousOutputs
    input ordinal trial) _ w = _
  simp only [EST.bind,ran]

end Zcash.Runtime.Historical.ScriptSigningCapacity
