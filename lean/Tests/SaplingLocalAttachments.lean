module

import Zcash.Primitives.Sha256.Batch.Local
import Zcash.Runtime.Historical.BranchRuntime
import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Validation.Historical.ConcreteSinsemilla
import Zcash.Validation.Historical.SaplingGroth16.LocalFinishProofs
meta import Zcash.Primitives.Sha256.Batch.Local
meta import Zcash.Runtime.Historical.BranchRuntime
meta import Zcash.Validation.Historical.ConcretePedersen
meta import Zcash.Validation.Historical.ConcreteSinsemilla
meta import Zcash.Validation.Historical.SaplingGroth16.LocalFinish

namespace Tests.SaplingLocalAttachments

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingGroth16

-- Consume the public conclusions on the actual returned receipts, without
-- assuming that the caller or any transport supplied a clean inventory.
example {keys state cursor time provider accepted}
    (done : validateExactLocal keys Sha256.hash Blake2b256.hash Sinsemilla.tree Pedersen.Protocol.tree
      state cursor time provider = .ok accepted)
    {receipt : Receipt} (present : receipt ∈ accepted.result.receipts) :
    receipt.saplingV4Authorization = none ∧ receipt.saplingAuthorization = none :=
  (validateExactLocal_sound done).noSaplingAttachments receipt present

example {keys job noteJob scope receipts accepted}
    (done : finishLocalM (m := Id) keys ConcreteBlake.exchange ConcreteBlake.historyExchange
      ConcreteSinsemilla.exchange ConcretePedersen.exchange job noteJob scope receipts = .ok accepted)
    {receipt : Receipt} (present : receipt ∈ accepted.result.receipts) :
    receipt.saplingV4Authorization = none ∧ receipt.saplingAuthorization = none :=
  finishLocalM_noSaplingAttachments ConcreteBlake.exchange ConcreteBlake.historyExchange
    ConcreteSinsemilla.exchange ConcretePedersen.exchange done present

#print axioms validateExactLocal_sound
#print axioms stagedLocal_success_source
#print axioms finishLocalM_noSaplingAttachments

private def exact {ε α} (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError label)

private def require (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def readBatch {α} (path : System.FilePath) (attachment : Receipt → Option α) : IO α := do
  let rows ← exact s!"invalid donor finalize: {path}"
    (Protocol.decodeFinalizeFrame (← IO.FS.readFile path).trimAscii.toString)
  let some batch := rows.findSome? (fun row =>
    if row.ok && row.job.kind == .sapling then attachment row else none)
    | throw (IO.userError s!"no successful Sapling batch: {path}")
  return batch

/-- The captured H1 block has no Sapling authorization job but does need a
real Script transcript. Inject each genuine donor batch only *after* decoding,
so the public typed finishers themselves must reject the unrelated payload. -/
public def run (genesis candidateFile v4File modernFile : System.FilePath) (native : String) : IO Unit := do
  let (profile, block, genesisReceipt) ← exact "genesis decode" <|
    Protocol.decodeGenesisLine (← IO.FS.readFile genesis).trimAscii.toString
  let before ← exact "genesis initialization" (initializeGenesis profile block genesisReceipt)
  let candidate ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile candidateFile)).bind BranchProbe.candidate)
  let data := candidate.source
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨data.raw, 0, data.raw.size⟩
  let scope ← exact "H1 pure prepare" <|
    MixedBlockValidation.prepare Sha256.hash Blake2b256.hash before cursor data.receivedAt
  let stagedScope ← exact "H1 staged prepare" <|
    MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange 1
      before cursor data.receivedAt
  let captured ← ScriptTrace.capture native 1 scope.commitments.projection scope.prepared candidate.receipts true
  let rows := captured.receipts
  require (rows.length > 1 && rows.any (·.scriptExecution.isSome) &&
    rows.map (·.job) == scope.prepared.jobs && rows.map (·.job) == MixedBlockValidation.residualJobs scope)
    "expected H1's actually captured, wholly residual receipt inventory"
  let v4Batch ← readBatch v4File Receipt.saplingV4Authorization
  let modernBatch ← readBatch modernFile Receipt.saplingAuthorization
  let keys : Keys := ⟨← exact "Spend verifying key" (Groth16.selectedKey .spend),
    ← exact "Output verifying key" (Groth16.selectedKey .output)⟩
  let pureLocal := fun rs => validateExactLocal keys Sha256.hash Blake2b256.hash Sinsemilla.tree
    Pedersen.Protocol.tree before cursor data.receivedAt (fun _ => rs)
  let stagedLocal := finishLocalM (m := Id) keys ConcreteBlake.exchange ConcreteBlake.historyExchange
    ConcreteSinsemilla.exchange ConcretePedersen.exchange 1 1 stagedScope
  let pureNative := MixedBlockValidation.finish Blake2b256.hash Sinsemilla.tree Pedersen.Protocol.tree scope
  let stagedNative := MixedBlockValidation.finishM (m := Id) ConcreteBlake.exchange ConcreteBlake.historyExchange
    ConcreteSinsemilla.exchange ConcretePedersen.exchange 1 1 stagedScope
  let localPure ← exact "unchanged pure local H1 refused" (pureLocal rows)
  let localStaged ← exact "unchanged staged local H1 refused" (stagedLocal rows)
  let nativePure ← exact "unchanged pure native H1 refused" (pureNative rows)
  let nativeStaged ← exact "unchanged staged native H1 refused" (stagedNative rows)
  for accepted in [localPure.result, localStaged.result, nativePure, nativeStaged] do
    require (accepted.receipts == rows && accepted.after.height == 1 &&
      accepted.after.tip == scope.prepared.block.hash) "H1 installation or receipt association changed"
  IO.println s!"H1 healthy: pure/staged local and native accepted all {rows.length} unchanged receipts"
  for (row, ordinal) in rows.zipIdx do
    let v4 := rows.set ordinal { row with saplingV4Authorization := some v4Batch }
    let modern := rows.set ordinal { row with saplingAuthorization := some modernBatch }
    for (poisoned, expected) in [(v4, MixedBlockValidation.Error.saplingV4Inputs .association),
        (modern, .saplingInputs .association)] do
      for verdict in [pureLocal poisoned, stagedLocal poisoned] do
        let .error (.validation error) := verdict
          | throw (IO.userError s!"local finisher did not refuse attachment at ordinal {ordinal}")
        require (decide (error = expected)) s!"local refusal did not reach attachment gate at ordinal {ordinal}"
      for verdict in [pureNative poisoned, stagedNative poisoned] do
        let .error error := verdict
          | throw (IO.userError s!"native finisher did not refuse attachment at ordinal {ordinal}")
        require (decide (error = expected)) s!"native refusal did not reach attachment gate at ordinal {ordinal}"
  IO.println "V4 and modern foreign batches: pure/staged local and native gave association refusals at every ordinal"

end Tests.SaplingLocalAttachments

public def main : List String → IO Unit
  | [genesis, candidate, v4, modern, native] => Tests.SaplingLocalAttachments.run genesis candidate v4 modern native
  | _ => throw (IO.userError "expected GENESIS H1_CANDIDATE H8_FINALIZE H108_FINALIZE NATIVE")
