module

public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8LocalSapling

public section

namespace Zcash.Runtime.NU8BatchWire
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Parallel.SpendBatch

/-- Freeze one row per physical job. Ineligible jobs always retain the full
provider operation, even when their curve, keys or messages match Ironwood. -/
structure Request (p : Parallel.Plan) where
  job : MixedShielded.Job
  position : Nat
  packet : Option Json
  group : Option (Batch.Group p)

private def request (p : Parallel.Plan) (limits : Limits) (localSapling : Bool)
    (job : MixedShielded.Job × Nat) : Except String (Request p) := do
  let (j,i) := job
  if localSapling && j.pool == .sapling then return ⟨j,i,none,none⟩
  let packet ← NU8RedJubjub.request p.owner.session p.mixed limits i j
  let group := (select p i).filter Batch.eligible
  return ⟨j,i,some (if group.isSome then packet.setObjVal! "skipSpendAuth" (toJson true) else packet),group⟩

private abbrev wireError := NU8LocalSapling.wireFailure

abbrev ExtraCheck := Nat → MixedShielded.Job → MixedShielded.Evidence → IO (Except Acceptance.Failure Unit)

private def checkedReply (r : Request p) (answer : Batch.Reply p) : Except Failure (Batch.Reply p) :=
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
        unless residual.accepted do return .error (mixedError .invalid)
        return (← NU8BatchOwner.run h live g).bind fun a => checkedReply r (ownerReply residual a)

private def localVisit (gate : NU8LocalSapling.Gate) (r : Request p) :
    IO (Except Failure (Batch.Reply p)) := do
  return (← gate r.position r.job).bind fun e => checkedReply r (.individual e false)

private def receive (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (q : Json) (used : Nat) (reached : Array Json) :
    IO (Except Failure (Json × Nat × Array Json)) := do
  let raw ← process limits native (NU8Framing.line q)
  let used := used + raw.toOption.elim 0 String.utf8ByteSize
  if used > limits.outputBytes then return .error (wireError "limit")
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
    let some _ := r.packet | return .error (wireError "cardinality")
    match ← visit h live full residual r packet with
    | .error f => return .error f
    | .ok row => bulk h live full residual (acc.push row) rs packets

private def incremental (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : ExtraCheck) (gate : NU8LocalSapling.Gate) :
    List (Request p) → Nat → Array Json → Array (Batch.Reply p) →
      IO (Except Failure (List (Batch.Reply p)))
  | [], _, _, acc => pure (.ok acc.toList)
  | r :: rs, used, reached, acc => do
    match r.packet with
    | none =>
      match ← localVisit gate r with
      | .error f => return .error f
      | .ok row => incremental h live limits native trace full residual gate rs used reached (acc.push row)
    | some q =>
      match ← receive limits native trace q used reached with
      | .error f => return .error f
      | .ok (packet,nextUsed,nextReached) =>
        match ← visit h live full residual r packet with
        | .error f => return .error f
        | .ok row => incremental h live limits native trace full residual gate rs nextUsed nextReached (acc.push row)

/-- The extra checks implement explicitly selected primitive realizations,
not authorization bypasses. The mandatory association also runs in Ready. -/
def run (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (limits : Limits) (native : String)
    (trace : IO.Ref (List Json)) (checkFull checkResidual : ExtraCheck)
    (localSapling : Option NU8LocalSapling.Gate := none) :
    IO (Except Acceptance.Failure (List (Batch.Reply p))) := do
  let .ok requests := p.shielded.zipIdx.mapM (request p limits localSapling.isSome)
    | return .error (wireError "unsupported")
  let nativeRequests := requests.filterMap (·.packet)
  match localSapling with
  | none =>
    match ← collectWithTrace limits native nativeRequests trace with
    | .error e => return .error (wireError e)
    | .ok packets => bulk h live checkFull checkResidual #[] requests packets
  | some gate =>
    unless NU8ParallelWire.admit limits.requestBytes 0 nativeRequests do
      return .error (wireError "limit")
    incremental h live limits native trace checkFull checkResidual gate requests 0 #[] #[]

end Zcash.Runtime.NU8BatchWire
