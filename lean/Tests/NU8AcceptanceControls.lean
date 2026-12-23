module

import Zcash.Runtime.NU8Acceptance
import Tests.NU8AcceptanceConsumers

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime.NU8Acceptance Zcash.Types
open Zcash.Experimental.NU8.Authorization.Shielded

/-- Exchange just the messages at the two genuine Action sites, not their
roles, keys, signatures or verdicts. -/
private def swapSites (e : MixedShielded.Evidence) : MixedShielded.Evidence :=
  match e.receipts with
  | proof :: a :: b :: tail =>
    match a.call.args,b.call.args with
    | .signature x i u,.signature y j v =>
      { e with receipts := proof :: {a with call := {a.call with args := .signature x j u}} ::
        {b with call := {b.call with args := .signature y i v}} :: tail }
    | _,_ => e
  | _ => e

private def damage (fault : String) (r : Answers) : Answers :=
  let t := r.scripts
  let j := r.recovery.job
  match fault with
  | "old" => {r with old := {r.old with records := []}}
  | "parent" =>
    let l := t.legacy
    {r with scripts := {t with legacy := {l with scope := {l.scope with reserve := l.scope.reserve + 1}}}}
  | "pq-cost" =>
    let pq := {t.pq with records := t.pq.records.map fun recd => {recd with body := none, calls := []}}
    {r with scripts := {t with pq}}
  | "revision" => {r with recovery := {r.recovery with job := {j with revision := "foreign"}}}
  | "messages" => {r with shielded := r.shielded.map swapSites}
  | "omitted" => {r with shielded := []}
  | "summary" =>
    let recoveredOutputs := r.recovery.recoveredOutputs.map fun o => {o with value := o.value + 1}
    {r with recovery := {r.recovery with recoveredOutputs}}
  | "recovery-esk" =>
    let traces := r.recovery.ironwoodRecovery.map fun t =>
      {t with calls := t.calls.map fun c =>
        if c.role == "esk" then
          {c with output := ByteArray.empty.push (c.output[0]! ^^^ 1) ++
            c.output.extract 1 c.output.size}
        else c}
    {r with recovery := {r.recovery with ironwoodRecovery := traces}}
  | _ => r

private def inject (plan : List (Nat × String)) (mode : IO.Ref String)
    (saved : IO.Ref (Option Economics.Replies)) (b : Backend IO) : Backend IO :=
  {b with
    header := fun req => do
      mode.set ((plan.lookup req.job).getD "")
      b.header req
    collect := fun c p => do
      match ← b.collect c p with
      | .error e => return .error e
      | .ok r =>
        let fault ← mode.get
        if fault == "late" then saved.set (some r.recovery)
        if fault == "consumers" then
          Tests.NU8AcceptanceConsumers.consumers b.build c r
          b.milestone "separated:pq=1/0,recovered=2/1"
        if fault == "dispatch" then
          Tests.NU8AcceptanceConsumers.dispatch p r
          b.milestone "separated:old=invalid/ok"
        if fault == "retired" then
          let some old ← saved.get | throw (IO.userError "missing retired receipt")
          b.milestone s!"retired:{old.job.generation}"
          return .ok {r with recovery := old}
        if ["old","parent","pq-cost","revision","messages","omitted","summary","recovery-esk"].contains fault then
          b.milestone ("injected:" ++ fault)
        return .ok (damage fault r)
    compare := fun h => do
      let result ← b.compare h
      match (← mode.get).splitOn "=" with
      | [tag,value] =>
        let some n := value.toNat? | throw (IO.userError "expected alternate MMR root")
        unless n < 2 ^ 256 && n != h.root.toNat do throw (IO.userError "non-separating MMR control")
        let root := BitVec.ofNat 256 n
        b.milestone s!"comparison:{tag}:{n}"
        match tag with
        | "root" => return .ok (some {h with root})
        | "reset" => return .ok (some {h with root, leafCount := 1, nodeCount := 1})
        | _ => throw (IO.userError "unknown comparison")
      | ["late"] =>
        b.milestone "comparison:late"
        return .error (.operational "late comparison unavailable")
      | _ => return result }

public def main (args : List String) : IO Unit := do
  let basis :: faults :: rest := args | throw (IO.userError "expected basis and generation:control list")
  let input ← match basis with
    | "historical" => pure Basis.historical
    | "supplied-funded" => pure Basis.suppliedFunded
    | _ => throw (IO.userError "unknown basis")
  let mut plan := []
  for item in faults.splitOn "," do
    if item == "" then continue
    let [index,tag] := item.splitOn ":" | throw (IO.userError "invalid exchange control")
    let some n := index.toNat? | throw (IO.userError "invalid generation")
    plan := (n, tag) :: plan
  runWith rest (inject plan (← IO.mkRef "") (← IO.mkRef none)) input
