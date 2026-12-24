module

import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
import all Tests.ConcreteBlakeDependencies
import all Tests.ConcreteBlakeRuntime
import Zcash.Transaction.Identity.PreV5.Concrete
import Zcash.Validation.Historical.ConcreteShaProofs
import Zcash.Runtime.Historical.MixedBlockProbe
meta import Zcash.Runtime.Historical.MixedBlockProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.ConcreteBlakeDependencies
import all Tests.ConcreteBlakeRuntime
import all Tests.PrivateHistory
import all Zcash.Meta.CompilerLowering
import all Zcash.Pools.Orchard.Recovery.Concrete
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.Recovery.Concrete
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Pools.Transparent.Script.VM.CoreProofs
import all Zcash.Pools.Transparent.Script.VM.CryptoProofs
import all Zcash.Pools.Transparent.Script.VM.DemandProofs
import all Zcash.Pools.Transparent.Script.VM.EndProofs
import all Zcash.Pools.Transparent.Script.VM.IfProofs
import all Zcash.Pools.Transparent.Script.VM.LocalProofs
import all Zcash.Pools.Transparent.Script.VM.PlainProofs
import all Zcash.Pools.Transparent.Script.VM.Proofs
import all Zcash.Pools.Transparent.Script.VM.PushProofs
import all Zcash.Pools.Transparent.Script.VM.SigningProofs
import all Zcash.Pools.Transparent.Script.VM.SkipProofs
import all Zcash.Pools.Transparent.Script.VM.TimeProofs
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Primitives.Blake2b512.Exec
import all Zcash.Primitives.Blake2b512.Model
import all Zcash.Primitives.Blake2b512.Spec
import all Zcash.Primitives.Sha256.Batch.Concrete
import all Zcash.Primitives.Sha256.Batch.Local
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Bridge
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Primitives.Sha256.Model
import all Zcash.Primitives.Sha256.Proofs
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Runtime.Historical.SaplingTreePureReplay
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptProbe
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Transaction.Identity.PreV5.Concrete
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.ConcreteRecovery
import all Zcash.Validation.Historical.ConcreteShaExec
import all Zcash.Validation.Historical.ConcreteShaProofs
import all Zcash.Validation.Historical.ScriptExecutionProofs
import all Zcash.Validation.Historical.ScriptShaExec
import all Zcash.Validation.Historical.ScriptShaProofs
-- END generated private audit imports

namespace Tests.ConcreteShaDependencies
open Lean Elab Command
open Tests.ConcreteBlakeDependencies Tests.ConcreteBlakeRuntime
open Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Transaction.Identity

run_cmd do
  let env ← getEnv
  let forbidden := [``Sha256.Interpretation, ``Sha256.Batch.Truthful, ``Blake2b256.Interpretation,
    ``Blake2b256.Batch.Truthful, ``HistoricalProviderContract, ``SourceNativeJob, ``ExactNativeMeanings,
    ``CheckedHistory.ExactRemainingNativeMeanings, ``ScriptExecution.Truthful]
  let checks := [
    (``Sha256.hash_eq_model, [``Sha256.Fips.Fast.sha256_eq_impl, ``Sha256.Fips.Bridge.sha256_bridge,
      ``Sha256.Fips.Spec.sha256_bytes, ``Sha256.Fips.Fast.sha256]),
    (``Sha256.double_eq_model, [``Sha256.hash_eq_model, ``Sha256.double]),
    (``Sha256.lengthBytes_no_wrap, [``Sha256.bitLength_no_wrap, ``Sha256.Fips.Impl.lengthBytes]),
    (``Sha256.bytes_bits_roundtrip, [``Sha256.Fips.Spec.bytesOfBits_bitsOfBytes]),
    (``Sha256.Batch.localExchange_iff, [``Sha256.Batch.localExchange_truth, ``Sha256.hash_eq_model]),
    (``PreV5.original_batch, [``PreV5.decodeExact_iff, ``Sha256.Batch.localExchange_truth]),
    (``ConcreteSha.validateExact_source, [``ConcreteBlake.Step.source, ``Sha256.hash_eq_model,
      ``MixedBlockValidation.checkConcreteRecovery, ``ConcreteSha.validateExact]),
    (``ConcreteSha.validateExactM_installed, [``ConcreteBlake.staged_success_pure, ``Sha256.Batch.localExchange_truth,
      ``ConcreteSha.prepareObservedM, ``ConcreteSha.finishObservedM, ``ScriptSha.check]),
    (``ConcreteSha.Installed.input_source, [``ScriptExecution.input_source, ``ScriptSha.truthful,
      ``ScriptSha.primitives, ``ScriptSha.residualMeaning]),
    (``ScriptSha.signing_dispatch, [``Sha256.double_eq_model, ``ScriptSha.localAnswer]),
    (``ScriptSha.hash160_binding, [``ScriptSha.primitives, ``Sha256.hash])]
  for (claim, needed) in checks do
    let some (.thmInfo info) := env.find? claim | throwError "not a theorem: {claim}"
    if forbiddenPremise forbidden info.type then throwError "covered provider premise: {claim}"
    let used := dependencies env claim
    for n in needed do
      unless used.contains n do throwError "{claim} omitted {n}"
    let axioms ← collectAxioms claim
    for axiomName in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName}: {claim}"
    logInfo m!"CONCRETE_SHA_TYPE {claim}: {info.type}"
    IO.println s!"CONCRETE_SHA_AUDIT {claim} {info.type.hash}; axioms {axioms}"
  let actor := calls env ``MixedBlockProbe.run
  for (root, required) in [
      (`Zcash.Runtime.Historical.MixedBlockProbe.serveCheckedHistory,
        [``ConcreteSha.prepareObservedM, ``ConcreteSha.finishObservedM, ``SaplingTreePureReplay.shaExact,
         ``MixedBlockValidation.publishState, ``ScriptTrace.Capture.shaBound,
         `Zcash.Runtime.Historical.MixedBlockProbe.completeTimed,
         ``Zcash.Runtime.LegacyIdentity.envelope, `Zcash.Runtime.Historical.MixedBlockProbe.recordSha]),
      (``ConcreteSha.prepareObservedM, [``Sha256.Batch.localExchange, ``MixedBlockValidation.prepareExactM,
        ``Sha256.Batch.check, ``Sha256.hash]),
      (``ConcreteSha.finishObservedM, [``ScriptSha.check, ``MixedBlockValidation.finishMConcreteRecovery,
        ``ScriptExecution.checkM]),
      (``SaplingTreePureReplay.shaExact, [``ConcreteSha.validateExact, ``Sha256.hash, ``Blake2b256.hash]),
      (``ScriptTrace.answer, [``ScriptBackend.Backend.callSha, ``ScriptSha.localAnswer,
        ``ScriptSha.providerRequest, ``ScriptSha.associate, ``Sha256.double, ``ScriptBackend.Backend.call]),
      (``Sha256.hash, [``Sha256.Fips.Fast.sha256])] do
    let some entry := actor.toList.find? (fun n => visible n == root) | throwError "actor omitted {root}"
    let reached := calls env entry
    for n in required do
      unless reached.toList.any (fun dep => visible dep == n) do throwError "{root} omitted {n}"
    IO.println s!"CONCRETE_SHA_PATH {root} {required}"
  for root in [``MixedBlockProbe.run, ``Sha256.hash, ``Sha256.Model.hash, ``ConcreteSha.validateExactM,
               ``PreV5.decodeLocal] do
    let used := calls env root
    for n in used do
      let some info := env.find? n | throwError "missing implementation: {n}"
      if Zcash.Meta.unreviewedRuntime env n info then throwError "unreviewed substitution: {n}"
      if let .defnInfo d := info then
        if d.value.hasSorry then throwError "admitted body: {n}"
      if (`Zcash.Primitives.Sha256).isPrefixOf (visible n) then
        if let .opaqueInfo _ := info then throwError "opaque SHA execution bridge: {n}"
    IO.println s!"CONCRETE_SHA_RUNTIME {root} {used.toList.length}"

-- Use the actor's timing combinator, not a threshold on the machine under test.
#eval show IO Unit from do
  for accepted in [true, false] do
    let events ← IO.mkRef ([] : List String)
    let mark := fun s => events.modify (· ++ [s])
    let clock := do mark "clock"; pure (19 : Nat)
    let replay := do mark (if accepted then "replay" else "refusal"); pure accepted
    let publish := fun value => do mark "publish"; pure value
    let (checked, installed, elapsed) ← MixedBlockProbe.completeTimed clock 10 replay publish
    let first := if accepted then "replay" else "refusal"
    unless checked == accepted && installed == accepted && elapsed == 9 &&
        (← events.get) == [first, "publish", "clock"] do
      throw (IO.userError "validation timing ordering control failed")
    IO.println s!"CONCRETE_SHA_TIMING {first} publish clock {elapsed}"

end Tests.ConcreteShaDependencies
