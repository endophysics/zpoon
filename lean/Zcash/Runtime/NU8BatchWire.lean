module

public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Runtime.NU8LocalAction

public section

namespace Zcash.Runtime.NU8BatchWire
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Parallel.SpendBatch

/-- Freeze the occurrence and group, not a fully encoded JSON request.
Ineligible jobs retain the full provider operation. -/
structure Request (p : Parallel.Plan) where
  job : MixedShielded.Job
  position : Nat
  emit : Option (Unit → Json)
  group : Option (Batch.Group p)

def Request.packet (r : Request p) : Option Json := r.emit.map (· ())

def Request.native (r : Request p) : Except String Json :=
  match r.packet with
  | none => .error "provider"
  | some q => .ok q

def nativeReplyCapacity (requests : List (Request p)) : Nat :=
  retainedNeed Request.native requests

/-- Global process completion, cardinality and echoes are checked before
any owner attempt can run. Requests are rendered and offered individually;
only the ordered, associated response inventory crosses this barrier. -/
def collectNative (limits : Limits) (native : String) (requests : List (Request p))
    (trace : IO.Ref (List Json)) : IO (Except String (List Json)) := do
  match ← collectChecked limits native requests Request.native Except.ok trace with
  | .error e => return .error e.detail
  | .ok (.error _) => return .error "provider"
  | .ok (.ok packets) => return .ok packets

def request (p : Parallel.Plan) (limits : Limits) (localSapling : Bool)
    (job : MixedShielded.Job × Nat) : Except String (Request p) := do
  let (j,i) := job
  if localSapling && j.pool == .sapling then return ⟨j,i,none,none⟩
  let emit ← NU8RedJubjub.prepareRequest p.owner.session p.mixed limits i j
  let group := (select p i).filter Batch.eligible
  let emit := if group.isSome then fun u => (emit u).setObjVal! "skipSpendAuth" (toJson true) else emit
  return ⟨j,i,some emit,group⟩

private abbrev wireError := NU8LocalSapling.wireFailure

abbrev ExtraCheck := Nat → MixedShielded.Job → MixedShielded.Evidence → IO (Except Acceptance.Failure Unit)

/-- Keep the checked value, not a coerced receipt, after checking the exact slot. -/
def checkedReply (r : Request p) (answer : Batch.Reply p) : Except Failure (Batch.Reply p) :=
  ((Batch.check r.position r.job answer).mapError mixedError).map fun _ => answer

private def ownerReply (e : Batch.Residual) {g : Batch.Group p} :
    Sum (List Authorization.Shielded.Receipt) (Positive g) → Batch.Reply p
  | .inl receipts => .individual (.mk e.derived (e.proof :: receipts ++ [e.binding])) true
  | .inr cert => .aggregate g e cert

private def visit (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (checkFull checkResidual : ExtraCheck) (r : Request p) (packet : Json) :
    IO (Except Failure (Batch.Reply p)) := do
  match r.group with
  | none =>
    match decodeEvidence packet with
    | .error f => return .error (wireError f)
    | .ok e => return (← checkFull r.position r.job e).bind fun _ => checkedReply r (.individual e false)
  | some g =>
    match decodeResidual packet with
    | .error f => return .error (wireError f)
    | .ok e =>
      let [proof,binding] := e.receipts | return .error (.provider "residual cardinality")
      let residual : Batch.Residual := ⟨e.derived,proof,binding⟩
      unless residual.associated g do return .error (mixedError .association)
      -- Check the selected Binding comparison even for a negative provider bit.
      match ← checkResidual r.position r.job e with
      | .error f => return .error f
      | .ok () =>
        unless residual.accepted do return .error (mixedError (.invalid r.job.occurrence))
        return (← NU8BatchOwner.run h live g).bind fun a => checkedReply r (ownerReply residual a)

private def localVisit (gate : NU8LocalSapling.Gate) (r : Request p) :
    IO (Except Failure (Batch.Reply p)) := do
  return (← gate r.position r.job).bind fun e => checkedReply r (.individual e false)

private def receive (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (q : Json) (used : Nat) (reached : Array Json) :
    IO (Except Failure (Json × Nat × Array Json)) := do
  let raw ← process limits native (NU8Framing.line q)
  let used := used + raw.toOption.elim 0 String.utf8ByteSize
  unless NU8Framing.permits limits.outputBytes used do return .error (wireError "limit")
  let read := frames [q] raw
  let reached := read.rows.foldl Array.push reached
  trace.set reached.toList
  return match read.result with
    | .ok [response] => .ok (response,used,reached)
    | .ok _ => .error (wireError "cardinality")
    | .error e => .error (wireError e)

private def bulk (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (full residual : ExtraCheck) (acc : Array (Batch.Reply p)) :
    List (Request p) → List Json → IO (Except Failure (List (Batch.Reply p)))
  | [], _ => pure (.ok acc.toList)
  | _ :: _, [] => pure (.error (wireError "cardinality"))
  | r :: rs, packet :: packets => do
    let some _ := r.emit | return .error (wireError "cardinality")
    match ← visit h live full residual r packet with
    | .error f => return .error f
    | .ok row => bulk h live full residual (acc.push row) rs packets

private def incremental (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : ExtraCheck) (checkLocal : Request p → IO (Except Failure (Batch.Reply p))) :
    List (Request p) → Nat → Array Json → Array (Batch.Reply p) →
      IO (Except Failure (List (Batch.Reply p)))
  | [], _, _, acc => pure (.ok acc.toList)
  | r :: rs, used, reached, acc => do
    match r.packet with
    | none =>
      match ← checkLocal r with
      | .error f => return .error f
      | .ok row => incremental h live limits native trace full residual checkLocal rs used reached (acc.push row)
    | some q =>
      match ← receive limits native trace q used reached with
      | .error f => return .error f
      | .ok (packet,nextUsed,nextReached) =>
        match ← visit h live full residual r packet with
        | .error f => return .error f
        | .ok row => incremental h live limits native trace full residual checkLocal rs nextUsed nextReached (acc.push row)

/-- The extra checks implement explicitly selected primitive realizations,
not authorization bypasses. The mandatory association also runs in Ready. -/
def run (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (limits : Limits) (native : String)
    (trace : IO.Ref (List Json)) (checkFull checkResidual : ExtraCheck)
    (localSapling : Option NU8LocalSapling.Gate := none) :
    IO (Except Acceptance.Failure (List (Batch.Reply p))) := do
  let .ok requests := p.shielded.zipIdx.mapM (request p limits localSapling.isSome)
    | return .error (wireError "unsupported")
  match localSapling with
  | none =>
    match ← collectNative limits native requests trace with
    | .error e => return .error (wireError e)
    | .ok packets => bulk h live checkFull checkResidual #[] requests packets
  | some gate =>
    unless NU8ParallelWire.admitFrom limits.requestBytes Request.packet requests do
      return .error (wireError "limit")
    incremental h live limits native trace checkFull checkResidual (localVisit gate) requests 0 #[] #[]

def requestLocalAction (p : Parallel.Plan) (limits : Limits) (localSapling : Bool)
    (slot : MixedShielded.Job × Nat) : Except String (Request p) :=
  if LocalActionCheck.covers slot.1 then
    .ok ⟨slot.1,slot.2,none,(select p slot.2).filter Batch.eligible⟩
  else request p limits localSapling slot

private def localOwnerReplyAt (r : Request p) (g : Batch.Group p) (residual : LocalActionCheck.Residual)
    (owned : NU8BatchOwner.CheckedSpends g) : Except Failure (Batch.Reply p) :=
  ((Batch.localOwnerReply g residual owned).mapError mixedError).bind (checkedReply r)

private def visitLocalAction (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (check : LocalActionCheck.Checker) (observe : NU8LocalAction.Observer)
    (sapling : Option NU8LocalSapling.Gate) (r : Request p) : IO (Except Failure (Batch.Reply p)) :=
  if LocalActionCheck.covers r.job then
    let session := p.owner.session
    match r.group with
    | none => localVisit (NU8LocalAction.check check session p.mixed observe) r
    | some g => do
      -- The debit belongs to this live token even if the later local proof or
      -- Binding check refuses. A positive aggregate covers only SpendAuth.
      match ← NU8BatchOwner.runChecked h live g with
      | .error f => NU8LocalAction.ownerRefused observe r.position r.job; return .error f
      | .ok owned =>
        let disposition : NU8LocalAction.SpendAuth := match owned with
          | .inl _ => .audit
          | .inr _ => .conditional
        match ← NU8LocalAction.checkResidual check session p.mixed observe r.position r.job with
        | .error f => return .error f
        | .ok residual =>
          match localOwnerReplyAt r g residual owned with
          | .error f => NU8LocalAction.ownerRefused observe r.position r.job; return .error f
          | .ok row =>
            NU8LocalAction.accept observe r.position r.job disposition residual
            return .ok row
  else
    match sapling with
    | some gate => localVisit gate r
    | none => pure (.error (.provider "local shielded schedule"))

/-- The live Action owner shares the ordinary per-slot wire join, omitting
both the complete Action request and its eligible residual request. -/
def runLocalAction (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (limits : Limits)
    (native : String) (trace : IO.Ref (List Json)) (checkFull checkResidual : ExtraCheck)
    (sapling : Option NU8LocalSapling.Gate) (check : LocalActionCheck.Checker)
    (observe : NU8LocalAction.Observer) : IO (Except Failure (List (Batch.Reply p))) := do
  let .ok requests := p.shielded.zipIdx.mapM (requestLocalAction p limits sapling.isSome)
    | return .error (wireError "unsupported")
  unless NU8ParallelWire.admitFrom limits.requestBytes Request.packet requests do
    return .error (wireError "limit")
  incremental h live limits native trace checkFull checkResidual
    (visitLocalAction h live check observe sapling) requests 0 #[] #[]

end Zcash.Runtime.NU8BatchWire
