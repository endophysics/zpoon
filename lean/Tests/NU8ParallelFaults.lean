module

import Init.System.Promise
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ParallelVM

open Zcash.Experimental.NU8.Authorization Zcash.Network.Historical
open Zcash.Runtime.Historical

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime
open Zcash.Encoding.Fields (Cursor)

namespace Tests.NU8ParallelFaults

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

/-- A model of reply admission, not a way to make the pool accept a receipt.
The real pool's futures carry their owner and slot in their types. -/
private structure Key where
  session : Nat
  generation : Nat
  parent : Nat
  build : Nat
  occurrence : Nat
  retry : Nat := 0
  deriving BEq

private structure Reply where
  key : Key
  value : String
  cost : Nat
  deriving BEq

private structure Store where
  expected : List Key
  replies : List Reply := []

private def Store.receive (s : Store) (r : Reply) : Except String Store := do
  unless s.expected.contains r.key do throw "foreign"
  if s.replies.any (fun x => x.key == r.key) then throw "duplicate"
  return {s with replies := r :: s.replies}

private def Store.finish (s : Store) : Except String (List Reply) :=
  s.expected.mapM fun k => match s.replies.find? (fun r => r.key == k) with
    | some r => .ok r
    | none => .error "missing"

private def failedAs (expected : String) : Except String α → Bool
  | .error actual => actual == expected
  | .ok _ => false

private def Store.retryAt (s : Store) (old : Key) : Except String Store := do
  unless s.expected.contains old do throw "foreign"
  if s.replies.any (fun r => r.key == old) then throw "already committed"
  return {s with expected := s.expected.map fun k => if k == old then {k with retry := k.retry + 1} else k}

private def permutations (xs : List Reply) : List (List Reply) :=
  match xs with
  | [a,b,c] => [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]
  | _ => []

private def logical (ordered : List Reply) : List (Nat × String) × Nat :=
  let successes := ordered.takeWhile (fun r => r.value == "sample")
  let reached := successes ++ (ordered[successes.length]?).toList
  (reached.map fun r => (r.key.occurrence,r.value), (reached.map (·.cost)).sum)

private def modelCheck (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

private def model : Except String Unit := do
  let a : Key := ⟨7,10,593,1,1,0⟩
  let b := {a with occurrence := 2}
  let c := {a with occurrence := 3}
  let empty : Store := ⟨[a,b,c],[]⟩
  let samples : List Reply := [⟨a,"sample",2⟩,⟨b,"sample",2⟩,⟨c,"sample",2⟩]
  let faults := fun later => [⟨a,"sample",2⟩,⟨b,"semantic",3⟩,⟨c,later,5⟩]
  for input in [samples, faults "provider", faults "semantic"] do
    for order in permutations input do
      let done ← order.foldlM Store.receive empty
      let logicalOrder ← done.finish
      modelCheck (logicalOrder == input) "completion order changed source association"
      if input != samples then
        modelCheck (logical logicalOrder == ([(1,"sample"),(2,"semantic")],5) &&
          (logicalOrder.map (·.cost)).sum == 10) "logical prefix was charged speculative work"
  let delayed : Reply := ⟨c,"sample",2⟩
  let waiting ← empty.receive delayed
  modelCheck (failedAs "missing" waiting.finish) "missing early slot was accepted"
  modelCheck (failedAs "duplicate" (waiting.receive delayed)) "duplicate receipt was accepted"
  modelCheck (failedAs "already committed" (waiting.retryAt c)) "already committed slot was retried"
  let current ← waiting.retryAt a
  let fresh := {a with retry := 1}
  modelCheck (failedAs "foreign" (current.receive ⟨a,"sample",2⟩)) "abandoned retry was accepted"
  let done ← current.receive ⟨b,"sample",2⟩ >>= (·.receive ⟨fresh,"sample",2⟩)
  modelCheck (done.finish.toOption == some [⟨fresh,"sample",2⟩,⟨b,"sample",2⟩,delayed]) "out-of-order retry lost a receipt"
  -- Same parent and same occurrences on a later attempt: none of the old replies owns it.
  let next := {a with generation := 11}
  let resumed : Store := ⟨[next],[]⟩
  for key in [a, {next with build := 2}, {next with session := 8}, {next with parent := 594}] do
    modelCheck (failedAs "foreign" (resumed.receive ⟨key,"sample",2⟩)) "foreign owner was admitted"
  let healthy ← resumed.receive ⟨next,"sample",2⟩
  modelCheck (healthy.finish.toOption == some [⟨next,"sample",2⟩]) "healthy new attempt did not finish"

private structure ProbeJob where
  occurrence : Nat
  input : Nat
  source : Cursor
  payload : Nat

private def ProbeJob.site (j : ProbeJob) : Nat × Nat := (j.occurrence,j.input)

private structure Sample where
  site : Nat × Nat
  payload : Nat
  tag : String
  deriving BEq

private def sample (j : ProbeJob) (tag := "sample") : Sample := ⟨j.site,j.payload,tag⟩

/-- Noncryptographic operations with deliberately identical payloads. Counters
are test work units; no result from these callbacks reaches acceptance. -/
private def entry (j : ProbeJob) (tag := "sample") : NU8ParallelPool.Entry Sample where
  value := sample j tag
  status := tag
  observation := toJson j.source.position
  stop := tag != "sample"
  operations := 2 + j.occurrence
  requestBytes := 11 + j.occurrence
  responseBytes := 21 + j.occurrence
  retainedBytes := 1

private structure Row where
  occurrence : Nat
  input : Nat
  slot : Nat
  speculative : Bool
  status : String
  operations : Nat
  requestBytes : Nat
  responseBytes : Nat
  retainedBytes : Nat
  dispatchNs : Nat
  startNs : Nat
  endNs : Nat
  joinNs : Nat
  extra : Json
  deriving FromJson

private def Row.work (r : Row) : Nat × Nat × Nat × Nat :=
  (r.operations,r.requestBytes,r.responseBytes,r.retainedBytes)

private def rows (p : NU8ParallelPool.Pool) : IO (Array Row) := do
  IO.ofExcept ((← p.report).getObjValAs? (Array Row) "tasks")

private def observe (p : NU8ParallelPool.Pool) (jobs : List ProbeJob)
    (work : ProbeJob → IO (NU8ParallelPool.Entry Sample)) (cap : Nat := 64) :
    IO (Except String (List Sample) × List Row) := do
  let offset := (← rows p).size
  let result ← NU8ParallelPool.run p "fault-control" jobs ProbeJob.site work cap
  let observed ← rows p
  return (result, (observed.extract offset observed.size).toList)

private def awaitGate (deadline : Nat) (signal : IO.Promise Unit) : IO Unit := do
  while !(← IO.hasFinished signal.result?) do
    if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "parallel callback gate timed out")
    IO.sleep 1

private def pick (xs : Array α) (index : Nat) : IO α := do
  let some item := xs[index]? | throw (IO.userError "controlled slot outside first wave")
  return item

private def checkSites (scenario : String) (observed : List Row) (sites : List (Nat × Nat)) : IO Unit := do
  let actual := observed.map (fun r => (r.occurrence,r.input))
  let slots := observed.map (·.slot)
  let expected := List.range sites.length
  unless actual == sites && slots == expected do
    throw (IO.userError s!"{scenario}: expected sites {sites} slots {expected}, observed {actual} slots {slots}")
  check (observed.all fun r => r.dispatchNs ≤ r.startNs && r.startNs ≤ r.endNs && r.endNs ≤ r.joinNs)
    s!"{scenario}: reported work did not finish before join"

/-- All callbacks must overlap. Control their release order with promises;
the scheduler can still preempt a callback between release and return. -/
private def racing (pool : NU8ParallelPool.Pool) (jobs : List ProbeJob) (order : Array Nat)
    (later : String) : IO Unit := do
  let ready ← (Array.range 4).mapM fun _ => IO.Promise.new (α := Unit)
  let released ← (Array.range 4).mapM fun _ => IO.Promise.new (α := Unit)
  let releaseOrder ← IO.mkRef (#[] : Array Nat)
  let deadline := (← IO.monoMsNow) + 3000
  let (result,observed) ← observe pool jobs fun j => do
    if j.input != 0 then return entry j
    let i := j.occurrence
    let self ← pick ready i
    self.resolve ()
    for gate in ready do awaitGate deadline gate
    let rank := order.toList.idxOf i
    if rank != 0 then
      awaitGate deadline (← pick released (← pick order (rank - 1)))
    releaseOrder.modify (·.push i)
    (← pick released i).resolve ()
    match i with
    | 1 => return entry j "semantic"
    | 2 => return entry j later
    | 3 => throw (IO.userError "controlled crash before receipt")
    | _ => return entry j
  checkSites s!"racing {later}" observed [(0,0),(1,0),(2,0),(3,0)]
  let [a,b,c,d] := observed | throw (IO.userError "failed wave was not exactly drained")
  check (result.toOption == some [⟨(0,0),17,"sample"⟩,⟨(1,0),17,"semantic"⟩])
    "a speculative failure displaced the source-order semantic refusal"
  check (observed.map (·.speculative) == [false,false,true,true] &&
    observed.map (·.status) == ["sample","semantic",later,"worker-error"] &&
    observed.map Row.work == [(2,11,21,1),(3,12,22,1),(4,13,23,1),(0,0,0,0)] &&
    a.extra == .null && b.extra == .null && c.extra == toJson (jobs[2]?.map (·.source.position)) &&
    d.extra == .null)
    "logical and speculative counters/observations were not separated"
  check (max (max a.startNs b.startNs) (max c.startNs d.startNs) <
      min (min a.endNs b.endNs) (min c.endNs d.endNs)) "independent callbacks never overlapped"
  check ((← releaseOrder.get) == order) s!"racing {later}: callback release order changed"

private def capacityRefused (plan : Parallel.Plan) (workers : Nat) : IO Unit := do
  let candidate := {plan with owner := {plan.owner with limits := {plan.owner.limits with workers}}}
  match ← (NU8ParallelPool.create candidate).toBaseIO with
  | .error (.userError "parallel capacity") => pure ()
  | _ => throw (IO.userError s!"pool admitted worker width {workers}")

private def exercises (plan : Parallel.Plan) : IO Unit := do
  let [a,b,c,d] := plan.owner.candidate.prepared.block.view.transactions
    | throw (IO.userError "expected four source occurrences from the curated H601 block")
  let jobs : List ProbeJob := [⟨0,0,a.source,17⟩,⟨1,0,b.source,17⟩,⟨2,0,c.source,17⟩,⟨3,0,d.source,17⟩]
  -- This last site is reachable only if the first two waves stay open.
  let allJobs := jobs ++ [⟨0,1,a.source,17⟩]
  let pool ← NU8ParallelPool.create plan
  racing pool allJobs #[2,3,1,0] "provider"
  racing pool allJobs #[3,2,0,1] "operational"
  racing pool allJobs #[0,1,2,3] "semantic"
  let (failed,failedRows) ← observe pool allJobs fun j => do
    if j.occurrence == 0 then throw (IO.userError "controlled earliest crash")
    return entry j
  checkSites "earliest crash" failedRows [(0,0),(1,0),(2,0),(3,0)]
  check (failedAs "parallel worker" failed && failedRows.map (·.speculative) == [false,true,true,true] &&
    failedRows.map (·.status) == ["worker-error","sample","sample","sample"])
    "first worker exception was not surfaced and drained"
  let fresh := jobs.map fun j => {j with payload := 19}
  let (continued,continuedRows) ← observe pool fresh (fun j => pure (entry j))
  checkSites "fresh continuation" continuedRows [(0,0),(1,0),(2,0),(3,0)]
  check (continued.toOption == some [⟨(0,0),19,"sample"⟩,⟨(1,0),19,"sample"⟩,
      ⟨(2,0),19,"sample"⟩,⟨(3,0),19,"sample"⟩] &&
    continuedRows.all (fun r => !r.speculative && r.status == "sample"))
    "healthy continuation lost equal payloads at separate source sites or reused a failed result"
  check (a.source.position < b.source.position && b.source.position < c.source.position &&
    c.source.position < d.source.position) "test sites are not distinct original transactions"
  capacityRefused plan 0
  capacityRefused plan 9
  let narrow ← NU8ParallelPool.create {plan with owner := {plan.owner with limits := {plan.owner.limits with workers := 2}}}
  let (unbounded,allRows) ← observe narrow allJobs (fun j => pure (entry j)) 0
  checkSites "unbounded retention (cap 0)" allRows [(0,0),(1,0),(2,0),(3,0),(0,1)]
  check (unbounded.toOption == some (allJobs.map fun j => sample j) &&
    allRows.all (fun r => !r.speculative && r.retainedBytes == 1))
    "cap zero cut the unbounded run or lost the extra input"
  IO.eprintln s!"NU8ParallelFaults: cap 0 sites {allRows.map fun r => (r.occurrence,r.input)}"
  let (tiny,tinyRows) ← observe narrow allJobs (fun j => pure (entry j)) 1
  checkSites "retention cap 1" tinyRows [(0,0),(1,0)]
  check (tiny.toOption == some ((jobs.take 2).map fun j => sample j) &&
    tinyRows.all (fun r => !r.speculative && r.retainedBytes == 1))
    "cap one dropped the offending second record or launched a second wave"
  let (limited,limitedRows) ← observe narrow allJobs (fun j => pure (entry j)) 2
  checkSites "retention cap 2" limitedRows [(0,0),(1,0),(2,0),(3,0)]
  check (limited.toOption == some ((jobs.take 3).map fun j => sample j) &&
    limitedRows.map (·.speculative) == [false,false,false,true] &&
    limitedRows.map (·.retainedBytes) == [1,1,1,1]) "retained cap is not inclusive or failed to drain"
  let [_,last,first,_] := limitedRows | throw (IO.userError "missing bounded wave")
  check (last.joinNs ≤ first.dispatchNs) "next wave was queued before the previous wave drained"

/-- Refusal at a singleton CHECKSIG must retire the worker, not produce a
negative VM verdict. Reissue the exact job to a fresh native session; only
its new event list may be replayed against the original signing message. -/
private def singletonRetry (plan : Parallel.Plan) (native : String) : IO Unit := do
  let p := plan.owner.candidate.prepared
  let input :: _ := Legacy.jobs p.proposal | throw (IO.userError "missing H601 legacy job")
  let site := fun (j : Legacy.Job) => (j.occurrence, j.context.inputIndex)
  let run := fun (path : String) => do
    let pool ← NU8ParallelPool.create plan
    let id := s!"{plan.owner.session}:{plan.owner.candidate.original.input.job}"
    let .ok replies ← NU8ParallelPool.run pool "legacy" [input] site
        (fun j => NU8ParallelVM.legacyTask path id p.request.parameters.job j) V7LegacyProbe.maxBytes
      | throw (IO.userError "singleton task failed to join")
    let #[row] ← rows pool | throw (IO.userError "singleton issued other jobs")
    check (!row.speculative && (row.occurrence, row.input) == site input) "singleton task owner"
    return (NU8ParallelVM.legacyPrefix replies, row)
  -- The executable is a file, so a child path deterministically refuses spawn.
  let (.error (.operational detail), refused) ← run (native ++ "/unavailable")
    | throw (IO.userError "unavailable singleton did not report a capability failure")
  check (detail.startsWith "script capability: " && refused.status == "operational" && refused.retainedBytes == 0)
    "missing executable was misclassified or retained a record"
  let (.ok attempt, retry) ← run native | throw (IO.userError "healthy singleton provider failed")
  check (refused.joinNs ≤ retry.dispatchNs && retry.operations > refused.operations)
    "retry preceded task retirement or reused the interruption"
  let [record] := attempt.records | throw (IO.userError "wrong singleton response cardinality")
  check (record.events.any fun event => match event with | .verify .. => true | _ => false)
    "singleton did not reach the native signature check"
  match Legacy.scan [input] [record], attempt.reported with
  | .ok (), none => check (retry.status == "ok") "healthy task was not admitted"
  | .error (.script tx index cause), some report =>
    check (retry.status == "rejected" && report == (tx, index, cause)) "changed negative site on retry"
  | _, _ => throw (IO.userError "singleton replay association, message or verdict mismatch")

private def exchange (session : Nat) (native pq shielded : String) (probe : Parallel.Plan → IO Unit)
    (b : Backend IO) : Backend IO :=
  {b with collect := fun c p => do
    if c.original.before.height + 1 == 601 then
      let k := NU8MixedShieldedWire.productionLimits
      let limits : Parallel.Limits := {
        workers := 4
        oldTranscriptBytes := NU8OldScript.maxTranscriptBytes
        shielded := ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩ }
      let plan := Parallel.Plan.ofPrepared session
        ⟨native,pq,"crates/bonsai-native/Cargo.lock",b.build,.native,shielded,"native"⟩ limits c p
      try probe plan catch err =>
        IO.eprintln s!"NU8ParallelFaults: {err}"
        throw err
      b.milestone "fault-pool:checked"
    b.collect c p}

private def unwrap (label : String) : Except ε α → IO α
  | .ok result => pure result
  | .error _ => throw (IO.userError label)

/-- Component witness: the retained first-negative vector has three CHECKSIG
inputs. Unlike H601's second legacy input (OP_TRUE), its second input can
actually suspend on a provider. The H601 pool supplies a real prepared owner;
the vector jobs are test-only and never enter the block's authorization. -/
private def vmPrecedence (plan : Parallel.Plan) (profile native faultPath : String) (vectors : List Json) : IO Json := do
  let [negative, positive] := vectors | throw (IO.userError "expected original negative/retry VM vectors")
  let raw ← FeesProfile.loadAt profile
  let base ← IO.ofExcept (Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus)
  let resolve := fun vector => do
    let (id, p, q) ← unwrap "VM vector request" (TypedCoinInput.decodeRequest base vector)
    let out ← unwrap "VM vector proposal" (Authorization.submit p q).2
    return (id, p, q, out)
  let (id, p, q, out) ← resolve negative
  let (freshId, freshP, freshQ, fresh) ← resolve positive
  let jobs := Legacy.jobs out
  let freshJobs := Legacy.jobs fresh
  let site := fun (j : Legacy.Job) => (j.occurrence, j.context.inputIndex)
  check (jobs.map site == [(1,0),(1,1),(1,2)] && freshJobs.map site == jobs.map site)
    "original negative/retry VM sites"
  let job := q.parameters.job
  let s ← ScriptBackend.Backend.create native
  let serial ← try
    let some result ← V7LegacyProbe.collect s id job out
      | throw (IO.userError "serial VM vector transcript limit")
    pure result
  finally s.stop
  let render := fun id p q out (r : V7LegacyProbe.Attempt) =>
    V7LegacyProbe.response id q.parent r (Legacy.finish p q out ⟨Legacy.binding p q, r.records⟩)
  let expected ← render id p q out serial
  check ((expected.getObjValAs? String "error").toOption == some "script" &&
    serial.reported == some (1,0,.falseTop)) "serial vector did not reach the first real CHECKSIG negative"
  let pool ← NU8ParallelPool.create plan
  let ready ← (Array.range 2).mapM fun _ => IO.Promise.new (α := Unit)
  let deadline := (← IO.monoMsNow) + 3000
  let parallel ← unwrap "parallel VM pool" (← NU8ParallelPool.run pool "legacy" jobs site (fun input => do
      (← pick ready input.context.inputIndex).resolve ()
      for gate in ready do awaitGate deadline gate
      let path := if input.context.inputIndex == 1 then faultPath else native
      NU8ParallelVM.legacyTask path id job input) V7LegacyProbe.maxBytes)
    >>= fun values => unwrap "parallel VM prefix" (NU8ParallelVM.legacyPrefix values)
  let observed ← rows pool
  checkSites "real VM precedence" observed.toList [(1,0),(1,1)]
  let #[first,later] := observed | throw (IO.userError "real VM wave not drained")
  check (first.status == "rejected" && !first.speculative &&
    later.status == "provider" && later.speculative && later.operations > 0 &&
    max first.startNs later.startNs < min first.endNs later.endNs)
    "first real VM refusal did not retire the later interrupted provider"
  let actual ← render id p q out parallel
  check (actual == expected) "speculative provider fault displaced the serial VM refusal"
  let next ← NU8ParallelPool.create plan
  let recovered ← unwrap "healthy VM pool" (← NU8ParallelPool.run next "legacy" freshJobs site
      (fun input => NU8ParallelVM.legacyTask native freshId freshQ.parameters.job input) V7LegacyProbe.maxBytes)
    >>= fun values => unwrap "healthy VM prefix" (NU8ParallelVM.legacyPrefix values)
  let healthy ← render freshId freshP freshQ fresh recovered
  check ((healthy.getObjValAs? String "scope").toOption == some "conditional-legacy")
    "healthy original VM vector did not authorize"
  return .mkObj [("serial",expected),("parallel",actual),("healthy",healthy),
    ("wave",← pool.report),("healthyWave",← next.report)]

private def vmProbe (profile native pq shielded vectors faultPath reportPath : String) :
    IO (Backend IO → Backend IO) := do
  let done ← IO.mkRef false
  let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
  let vectors ← IO.ofExcept (Json.parse (← IO.FS.readFile vectors) >>= fromJson? (α := List Json))
  return fun (b : Backend IO) => {b with collect := fun c p => do
    if c.original.before.height + 1 == 601 && !(← done.get) then
      let k := NU8MixedShieldedWire.productionLimits
      let limits : Parallel.Limits := {
        workers := 2
        oldTranscriptBytes := NU8OldScript.maxTranscriptBytes
        shielded := ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩ }
      let plan := Parallel.Plan.ofPrepared session
        ⟨native,pq,"crates/bonsai-native/Cargo.lock",b.build,.native,shielded,"native"⟩ limits c p
      try
        IO.FS.writeFile reportPath ((← vmPrecedence plan profile native faultPath vectors).compress ++ "\n")
        done.set true
      catch err =>
        IO.eprintln s!"NU8ParallelFaults: {err}"
        throw err
    b.collect c p}

public def _root_.main (args : List String) : IO Unit := do
  IO.ofExcept model
  match args with
  | ["--model"] => IO.println "NU8ParallelFaults: all bounded reply schedules and admission controls passed"
  | [mode,profile,init,advance,sha,blake,native,pq,binSha,lockSha,shielded] =>
    unless mode == "--live" || mode == "--singleton" do throw (IO.userError "unknown live pool control")
    -- This is a separate session for the test pools, not the retained controller's session.
    let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
    NU8Acceptance.runWith ["--legacy-h600",profile,init,advance,sha,blake,native,pq,binSha,lockSha,shielded]
      (exchange session native pq shielded (if mode == "--singleton" then (singletonRetry · native) else exercises)) .historical
  | "--precedence-vm" :: vectors :: faultPath :: reportPath ::
      ["--parallel","2","--legacy-h600",profile,init,advance,sha,blake,native,pq,binSha,lockSha,shielded] =>
    -- The hook only adds a component test; the real block uses its original collector.
    let probe ← vmProbe profile native pq shielded vectors faultPath reportPath
    NU8Acceptance.runWith ["--parallel","2","--legacy-h600",profile,init,advance,sha,blake,native,pq,binSha,lockSha,shielded]
      probe .historical
  | _ => throw (IO.userError "expected --model, --live, --singleton, or --precedence-vm with original vectors and providers")

end Tests.NU8ParallelFaults
