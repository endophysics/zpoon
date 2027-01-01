module

public import Zcash.Experimental.NU8.Acceptance.Ready

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Authorization

namespace Tests.NU8AcceptanceConsumers

/-- Relocate Policy.charge, changing only the contribution of the validated
PQ records. The association, interval and total-limit checks still run. -/
private def unmetered (p : Policy.Prepared) (records : List PQ.Record) : Except String Policy.Charges := do
  let source := p.flight.context.source
  let xs := p.flight.transactions
  let out := p.proposal
  if !Policy.rowsAgree source xs out.rows || !PQ.supported out ||
      records.map PQ.Record.input != PQ.jobs out then throw "association"
  if !source.Valid || !Policy.intervals source source.position records then throw "interval"
  let c : Policy.Charges := ⟨Policy.staticLegacy xs, (out.rows.map Policy.p2shRow).sum, 0,
    (records.map fun r => r.resource.dynamic).sum, (records.map fun r => r.input.span.length).sum⟩
  if c.total ≤ 20000 then return c else throw "sigops"

/-- The expected charge and the two outputs (including the zero) are fixed
by the original H602 fixture, not derived from the two changed consumers. -/
public def consumers (build : PQ.Build) (c : Economics.Candidate) (r : Answers) : IO Unit := do
  let p := c.prepared
  let .ok actual := Policy.finish p build r.scripts | throw (IO.userError "policy prerequisite")
  let .ok changed := unmetered p r.scripts.pq.records | throw (IO.userError "unmetered prerequisites")
  unless actual.charges == ⟨0, 0, 1, 1, 7858⟩ && changed == ⟨0, 0, 0, 1, 7858⟩ &&
      actual.charges.total == 1 && changed.total == 0 do throw (IO.userError "PQ omission not separated")
  let .ok _ := Economics.checkRecovery c.job r.recovery | throw (IO.userError "recovery prerequisite")
  unless c.job.actions.length == 2 && r.recovery.recoveredOutputs.map (·.value) == [5, 0] do
    throw (IO.userError "expected two ordered recoveries")
  -- Keep the original request, role, width and receipt association intact.
  -- Each changed complete digest must fail before its dependent operation.
  for role in ["ock", "kdf", "esk", "psi", "rcm"] do
    unless r.recovery.ironwoodRecovery.any (fun t => t.calls.any (fun call => call.role == role)) do
      throw (IO.userError s!"missing recovery role {role}")
    let poisoned := { r.recovery with ironwoodRecovery := r.recovery.ironwoodRecovery.map fun t =>
      { t with calls := t.calls.map fun call =>
        if call.role == role then
          { call with output := ByteArray.empty.push (call.output[0]! ^^^ 1) ++
              call.output.extract 1 call.output.size }
        else call } }
    let .error (.provider "recovery") := Economics.checkRecovery c.job poisoned
      | throw (IO.userError s!"accepted poisoned recovery {role}")
    let .ok () := Economics.checkRecovery c.job r.recovery
      | throw (IO.userError s!"healthy recovery after {role}")
  -- Shorten both the job owner and its local consumer, not a foreign reply
  -- against an unchanged job. The tail has no monetary effect, but is owed.
  let shortened := {c.job with actions := c.job.actions.take 1}
  let partialRows : Economics.Replies := ⟨shortened, r.recovery.ironwoodRecovery.take 1,
    r.recovery.recoveredOutputs.take 1⟩
  let .ok _ := Economics.checkRecovery shortened partialRows | throw (IO.userError "shortened consumer")
  unless partialRows.recoveredOutputs.length != c.job.actions.length do
    throw (IO.userError "omitted recovery escaped the original occurrence count")

/-- Drop the last old job and its evidence together on the genuinely invalid
V5 Orchard binding. The remaining Sapling job is still checked by scan. -/
public def dispatch (p : MixedShielded.Plan) (r : Answers) : IO Unit := do
  let [.old s .sapling, .old o .orchard] := MixedShielded.jobs p
    | throw (IO.userError "V5 coverage prerequisite")
  unless s.ordinal == 1 && o.ordinal == 1 do throw (IO.userError "V5 ordinal")
  let .error (.invalid _) := MixedShielded.finish p r.shielded | throw (IO.userError "V5 must reject")
  let .ok () := MixedShielded.scan [.old s .sapling] (r.shielded.take 1)
    | throw (IO.userError "remaining Sapling job failed")

end Tests.NU8AcceptanceConsumers
