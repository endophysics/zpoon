import Zcash.Runtime.Historical.ScriptTraceCapacity

namespace Downstream.NativeScriptCapacity
open Lean Zcash.Runtime.Historical ScriptSigningCapacity
open Zcash.Primitives.Blake2b256 Zcash.Validation.Historical Zcash.Pools.Transparent.Script

/-- A reached signing site with a known pure digest resumes verification of
that same trial, after recording its complete ordered native frontiers. -/
theorem signing_continuation {backend : ScriptBackend.Backend} (provider : ScriptBackend.BlakeProvider backend)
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
    (hash160 : Option (IO.Ref (Array VM.Event))) (profile : ScriptLocal.Profile)
    (d : Digest) (computed : ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job j.txIndex tx
      j.previousOutputs input ordinal trial = .ok (.ready d)) :
    let ctx := Json.mkObj [("source", identity), ("job", toJson job), ("transaction", toJson j.txIndex),
      ("version", toJson (ScriptExecution.version tx)), ("branch", toJson tx.branch), ("input", toJson input),
      ("ordinal", toJson ordinal)]
    ∃ t, provider.idle t ∧ ScriptTrace.answer backend batches signing job j.txIndex tx
      j.previousOutputs input identity ordinal (.verify trial .empty false) false localSha hash160 profile w =
        (if profile.verify.isSome then ScriptBackend.ownedFor backend profile ctx (.verify trial d.val false)
         else backend.call ctx (.verify trial d.val false)) t := by
  obtain ⟨t,idle,_,resume⟩ := checked_native_verify provider record source history preparedOk selected
    context inputSite run site jobBound ready signing identity localSha hash160 profile
  exact ⟨t,idle,resume d computed⟩

#print axioms signing_continuation
#print axioms ScriptBackend.blake_complete

end Downstream.NativeScriptCapacity
