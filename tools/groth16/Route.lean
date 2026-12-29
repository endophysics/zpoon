module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.Gate
import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Validation.Historical.ConcreteSinsemilla
import Zcash.Validation.Historical.SaplingGroth16.Route
meta import Zcash.Runtime.Historical.MixedBlockProbe
meta import Zcash.Runtime.Historical.RedJubjub.Gate
meta import Zcash.Validation.Historical.ConcretePedersen
meta import Zcash.Validation.Historical.ConcreteSinsemilla
meta import Zcash.Validation.Historical.SaplingGroth16.Route

open Lean Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Runtime.Historical Zcash.Runtime.Historical.MixedBlockProbe
open Zcash.Runtime.Historical.RedJubjub (authorizeGroth16)

namespace Groth16RouteCheck

private def exact {ε α} (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError label)

private def checkedResult (label : String) (value : Except SaplingGroth16.Error MixedBlockValidation.Accepted) :
    IO MixedBlockValidation.Accepted :=
  match value with
  | .error (.validation error) => throw (IO.userError s!"{label}: {(validationFailure error).failure}")
  | _ => exact label value

private def ensure (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

private structure Case where
  request : Request
  time : Nat
  finalize : Json
  receipts : List Receipt

private def readCase (fixture : System.FilePath) : IO Case := do
  let attempt ← IO.ofExcept <| (Json.parse (← IO.FS.readFile fixture)) >>= (·.getObjVal? "retainedAttempt")
  let request ← exact "retained request framing" (decode (← IO.ofExcept (attempt.getObjVal? "request")))
  let time ← IO.ofExcept (attempt.getObjValAs? Nat "receivedAt")
  let finalize ← IO.ofExcept (attempt.getObjVal? "finalize")
  let receipts ← exact "retained finalize framing" (Protocol.decodeFinalizeFrame finalize.compress)
  return ⟨request, time, finalize, receipts⟩

private def key (kind : Zcash.Pools.Sapling.SaplingCircuitKind) :=
  (Groth16.selectedKey kind).mapError reprStr

/-- Check each reached genuine bundle directly from its retained raw block;
no full checked history replay is implied by these per-occurrence results. -/
private def occurrences (keys : SaplingGroth16.Keys) (data : Case) : IO (Nat × Nat) := do
  let projection ← exact "genuine block decode" <|
    MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash data.request.cursor
  let mut spends := 0
  let mut outputs := 0
  for receipt in data.receipts do
    let some source := SaplingAuthorization.select projection receipt.job | continue
    let localResult ← exact "receipt-independent original inventory" (SaplingGroth16.checkOriginal keys source)
    let plan := localResult.signatures.plan
    let batch := plan.batch source
    ensure (receipt.ok && receipt.saplingAuthorization == some batch) "native batch/source association"
    spends := spends + plan.spends.length
    outputs := outputs + plan.outputs.length
    if let some inputs := plan.outputs.head? then
      let some span := source.component.outputProofs.head? | throw (IO.userError "first original Output proof missing")
      let proof := span.extract source.transaction.bytes
      match Groth16.checkSaplingProof keys.output { inputs with cmu := 0 } proof with
      | .error .equation => pure ()
      | _ => throw (IO.userError "wrong canonical input failed to reach the equation")
    if !receipt.job.previousOutputs.isEmpty then
      let foreign := { receipt with job := { receipt.job with previousOutputs := [] } }
      let .error .association := SaplingGroth16.compareBundle keys.verify source foreign
        | throw (IO.userError "foreign previous-output context was not rejected by association")
    emit [("case", toJson data.request.id), ("txIndex", toJson source.job.txIndex), ("format", toJson batch.format),
      ("spendProofs", toJson batch.spends.length), ("outputProofs", toJson batch.outputs.length),
      ("comparison", toJson "entire native combined batch matched"), ("wrongOutputInput", toJson "equation")]
  ensure (outputs > 0) "no executed Output case"
  return (spends, outputs)

private def pureFinish (keys : SaplingGroth16.Keys) :=
  SaplingGroth16.finish keys Blake2b256.hash Sinsemilla.tree Pedersen.Protocol.tree

private def stagedFinish (keys : SaplingGroth16.Keys) (job : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :=
  SaplingGroth16.finishM (m := Id) keys ConcreteBlake.exchange ConcreteBlake.historyExchange
    ConcreteSinsemilla.exchange ConcretePedersen.exchange job job scope receipts

private def prepared (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (time : Nat) :=
  MixedBlockValidation.prepare Sha256.hash Blake2b256.hash state cursor time

private def runtimeFinish (history : History.Backend) (trees : TreeBackends) (keys : SaplingGroth16.Keys)
    (data : Case) (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    IO (Except Refusal MixedBlockValidation.Accepted × Json) := do
  let rounds ← IO.mkRef #[]
  let notes ← IO.mkRef #[]
  let readback ← IO.mkRef (.arr #[])
  let gate := checkSignatures data.finalize scope scope.prepared.jobs none (some (authorizeGroth16 keys)) none (some readback) false
  let result ← (finish history trees rounds notes (fun batch => pure (ConcreteBlake.exchange batch))
    job scope rows (authorization := some gate)).run
  return (result, Json.mkObj [("originalInventory", ← readback.get), ("historyTrace", .arr (← rounds.get)),
    ("noteTreeTrace", .arr (← notes.get)), ("saplingTreeTrace", .arr (← trees.saplingTrace.get))])

private def checkedStep (history : History.Backend) (trees : TreeBackends) (keys : SaplingGroth16.Keys)
    (parent : State) (data : Case) : IO Unit := do
  let original ← exact "source preparation from restored H107" (prepared parent data.request.cursor data.time)
  let some source := original.prepared.jobs.findSome? (SaplingAuthorization.select original.commitments.projection)
    | throw (IO.userError "expected original output-only bundle")
  let [span] := source.component.outputProofs | throw (IO.userError "expected one original Output proof")
  ensure (source.component.spendProofs.isEmpty) "not the output-only source case"

  -- Simulate a provider claiming success for an independently changed proof.
  -- This is a refusal control, not a second native or accepted observation.
  let raw := data.request.cursor.bytes
  let bytes := raw.set! span.start (raw[span.start]! &&& 0x7f)
  let bad ← exact "changed proof must reach original checked preparation" <|
    prepared parent { data.request.cursor with bytes } data.time
  let falseSuccess := data.receipts.map fun receipt =>
    { receipt with
      job := { receipt.job with rawSha256 := bad.prepared.block.rawSha256 }
      saplingAuthorization := receipt.saplingAuthorization.map fun batch =>
        { batch with outputs := batch.outputs.map fun output => { output with proof := span.extract bytes } } }
  let .ok () := SaplingAuthorization.check Blake2b256.hash bad.commitments.projection falseSuccess
    | throw (IO.userError "the dishonest batch must exactly describe the changed original proof")
  let refused := pureFinish keys bad falseSuccess
  let stagedRefused := stagedFinish keys data.request.job bad falseSuccess
  let .error (.disagreement job (.proof .output 0 (.proof _))) := refused
    | throw (IO.userError "native positive rescued or hid the invalid original Output in pure finish")
  let .error (.disagreement stagedJob (.proof .output 0 (.proof _))) := stagedRefused
    | throw (IO.userError "native positive rescued or hid the invalid original Output in staged finish")
  let some expectedJob := bad.prepared.jobs.find? (·.kind == .sapling)
    | throw (IO.userError "no prepared Sapling job for the changed proof")
  ensure (job == stagedJob && job == expectedJob) "different refused source job"
  let (declined, refusalReadback) ← runtimeFinish history trees keys data data.request.job bad falseSuccess
  let .error reason := declined | throw (IO.userError "runtime finisher accepted native false success")
  ensure (reason.failure == ("disagreement", "groth16-proof")) "runtime failure attribution"
  let retained := MixedBlockValidation.publishState parent declined
  ensure (sameStateFields parent retained && sameStateFields parent (MixedBlockValidation.publishState parent refused) &&
    sameStateFields parent (MixedBlockValidation.publishState parent stagedRefused)) "refusal changed the restored parent"
  emit [("phase", "refused"), ("kind", toJson reason.failure.1), ("code", toJson reason.failure.2),
    ("detail", reason.detail.getD .null), ("parent", stateJson retained true false true), ("readback", refusalReadback)]

  let next ← exact "healthy preparation from pure/staged retained parent" <|
    MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange
      (data.request.job + 1) retained data.request.cursor data.time
  let (attempt, observations) ← runtimeFinish history trees keys data (data.request.job + 1) next data.receipts
  let executed ← IO.ofExcept (attempt.mapError fun error => s!"runtime continuation: {error.failure}")
  -- Pure replay consumes the same enrichments, including the actual native
  -- Script transcript captured before the staged authorization gate.
  let result ← checkedResult "healthy pure continuation" (pureFinish keys original executed.receipts)
  let staged ← checkedResult "healthy staged continuation" <|
    stagedFinish keys (data.request.job + 1) next executed.receipts
  let installed := MixedBlockValidation.publishState retained attempt
  ensure (sameCompletion result.completion staged.completion && sameCompletion result.completion executed.completion &&
    sameStateFields result.after staged.after && sameStateFields result.after installed &&
    installed.height == parent.height + 1 && installed.tip == original.prepared.block.hash) "pure/staged installed state differs"
  let noProof := executed.receipts.map fun receipt =>
    { receipt with
      saplingAuthorization := receipt.saplingAuthorization.map fun batch => { batch with outputs := [] } }
  let .error (.batchMismatch _) := stagedFinish keys (data.request.job + 2) next noProof
    | throw (IO.userError "incomplete native inventory reached publication")
  emit [("phase", "continued"), ("status", "accepted"), ("height", toJson installed.height),
    ("installed", stateJson installed true false true), ("runtimeReadback", observations),
    ("pureStagedEqual", toJson true), ("truncatedProofReceipt", "refused")]

public def run (fixtures parentFrames : System.FilePath) (blake native : String) : IO Unit := do
  let keys : SaplingGroth16.Keys := ⟨← IO.ofExcept (key .spend), ← IO.ofExcept (key .output)⟩
  let outputOnly ← readCase (fixtures / "h108.accepted.json")
  let h425 ← readCase (fixtures / "h425.accepted.json")
  let mixed ← readCase (fixtures / "h429.accepted.json")
  let h432 ← readCase (fixtures / "h432.accepted.json")
  let (spend425, _) ← occurrences keys h425
  let (spend429, _) ← occurrences keys mixed
  let (spend432, _) ← occurrences keys h432
  ensure (spend425 == 0 && spend429 > 0 && spend432 > 0) "wrong genuine proof inventory cases"
  let backend ← History.Backend.create blake
  try
    let parent ← loadParent backend parentFrames
    ensure (parent.height == 107) "fixture is not the restored H107 parent"
    let trees ← TreeBackends.create native
    try
      checkedStep backend trees keys parent outputOnly
    finally
      trees.stop
  finally
    backend.stop

end Groth16RouteCheck

public def main : List String → IO Unit
  | [fixtures, parentFrames, blake, native] => Groth16RouteCheck.run fixtures parentFrames blake native
  | _ => throw (IO.userError "expected FIXTURES H107_COMPATIBILITY_PREFIX BLAKE_BATCH NATIVE")
