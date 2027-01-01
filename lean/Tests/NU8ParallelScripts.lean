module

import all Zcash.Runtime.NU8ParallelVM

open Lean Zcash.Network.Historical Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Authorization
open Zcash.Runtime Zcash.Runtime.Historical

/-- Component probe over original typed-coin requests. The parallel lane calls
its production per-input callbacks and prefix reducers without constructing
an acceptance plan or claiming anything about the wave schedule. -/
private def runPrefix (work : α → IO (NU8ParallelPool.Entry β)) (jobs : List α) : IO (List β) := do
  let mut done := #[]
  for job in jobs do
    let entry ← work job
    done := done.push entry.value
    if entry.stop then break
  return done.toList

private def unwrap (label : String) : Except ε α → IO α
  | .ok result => pure result
  | .error _ => throw (IO.userError label)

private def evaluate (parallel legacy : Bool) (script : ScriptBackend.Backend) (pq : V7PQ.Backend)
    (base : Consensus) (request : Json) : IO Json := do
  let (id, p, q) ← unwrap "typed-coin transport" (TypedCoinInput.decodeRequest base request)
  if TypedCoinInput.overLimit q then throw (IO.userError s!"{id}: source limit")
  let out ← IO.ofExcept ((Authorization.submit p q).2.mapError fun e => IO.userError (reprStr e))
  let binding := Legacy.binding p q
  if legacy then
    let attempt ← if parallel then do
        let outcomes ← runPrefix
          (fun j => NU8ParallelVM.legacyTask script.path id q.parameters.job j script.script) (Legacy.jobs out)
        unwrap s!"{id}: parallel legacy collection" (NU8ParallelVM.legacyPrefix outcomes)
      else do
        let some attempt ← V7LegacyProbe.collect script id q.parameters.job out
          | throw (IO.userError s!"{id}: serial legacy limit")
        pure attempt
    return ← V7LegacyProbe.response id q.parent attempt (Legacy.finish p q out ⟨binding, attempt.records⟩)
  unless PQ.supported out do throw (IO.userError s!"{id}: unsupported PQ source")
  let session : PQ.Session := ⟨binding, pq.identity⟩
  let attempt ← if parallel then do
      let outcomes ← runPrefix (NU8ParallelVM.pqTask pq id session) (PQ.jobs out)
      unwrap s!"{id}: parallel PQ collection" (NU8ParallelVM.pqPrefix outcomes)
    else unwrap s!"{id}: serial PQ collection" (← (V7PQ.collect pq id session out).run)
  let common := [("id", toJson id), ("parent", TypedCoinReport.renderParent q.parent)]
  match PQ.finish session out ⟨session, attempt.records⟩ with
  | .error (.script j i reason) =>
    unless attempt.failure == some (j, i, reason) do throw (IO.userError s!"{id}: PQ refusal report")
    return .mkObj (common ++ [("error", .str "script"), ("attempts", .arr attempt.observations)])
  | .error _ => throw (IO.userError s!"{id}: PQ replay failed")
  | .ok covered =>
    if attempt.failure.isSome then throw (IO.userError s!"{id}: unexpected PQ refusal report")
    let proposal ← unwrap s!"{id}: PQ proposal" (TypedCoinReport.report id q.parent covered.proposal)
    return .mkObj (common ++ [("scope", .str "conditional-pq"), ("proposal", proposal),
      ("coverage", .arr attempt.observations)])

public def main (args : List String) : IO Unit := do
  let [lane, family, legacyPath, pqPath, binary, lock, lockPath] := args
    | throw (IO.userError "expected serial|parallel legacy|pq legacy-provider pq-provider binary-sha256 lock-sha256 lock-path")
  unless (lane == "serial" || lane == "parallel") && (family == "legacy" || family == "pq") do
    throw (IO.userError "unknown lane or family")
  let raw ← FeesProfile.load
  let base ← unwrap "invalid configured-regtest-nu7 base"
    (Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus)
  let script ← ScriptBackend.Backend.create legacyPath
  let pq : V7PQ.Backend := ⟨pqPath, ⟨binary, lock⟩, lockPath, true, .native⟩
  let reader ← Frames.Reader.ofStream (← IO.getStdin) (16 * 1024 * 1024)
  let out ← IO.getStdout
  try
    repeat
      let some line ← unwrap "test request framing" (← reader.readFrame) | break
      let request ← unwrap "test request JSON" (Json.parse line)
      let reply ← evaluate (lane == "parallel") (family == "legacy") script pq base request
      out.putStrLn reply.compress
      out.flush
  finally script.stop
