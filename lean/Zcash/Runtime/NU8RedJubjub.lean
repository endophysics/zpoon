module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8RedPallas

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Zcash.Runtime.WireV7.Transport

def transaction (j : MixedShielded.Job) : Nat × Nat := match j with
  | .old r _ => (r.ordinal, match r.view with | .v5 _ => 5 | .v6 _ => 6)
  | .modern j => (j.ordinal,7)

def render (row : RedJubjub.Observation) : Json :=
  let (tx,version) := transaction row.job
  let (role,index) := match row.site with
    | .spend i => ("spendSignature",toJson i)
    | .binding => ("binding",Json.null)
  let variant := match row.job with
    | .old .. => Json.null
    | .modern j => toJson j.bundle.owner.key.variant
  Json.mkObj [
    ("job",toJson row.jobIndex),("transaction",toJson tx),("version",toJson version),
    ("variant",variant),("role",.str role),("index",index),
    ("key",.str (encodeHex row.use.key.val.representation.toWireBytes)),
    ("message",.str (encodeHex row.use.message.val)),("signature",.str (encodeHex row.use.signature)),
    ("accepted",toJson row.accepted),("native",toJson row.native)]

structure Observers where
  sapling : List RedJubjub.Observation → IO Unit
  action : Option (List RedPallas.Observation → IO Unit)

def ownerContext (session : Nat) (p : MixedShielded.Plan) (i : Nat)
    (position : Nat × Nat) (original : Block.Wire.Tx) (resolved : Coins.Resolved) : Json :=
  let c := original.source
  Json.mkObj [
    ("session",toJson session),("generation",toJson p.prepared.request.parameters.job),
    ("block",.str p.prepared.block.headerId.displayHex),("fingerprint",.str p.prepared.block.fingerprint.displayHex),
    ("cut",TypedCoinReport.renderCut p.prepared.request.parent.economics.cut),
    ("jobIndex",toJson i),("transaction",toJson position.1),("version",toJson position.2),
    ("original",.str (encodeHex (c.bytes.extract c.position c.limit))),
    ("spent",TypedCoinReport.renderSpent resolved)]

/-- The legacy fields/native operation remain unchanged. The opaque echo
additionally binds every reached job to this session/generation, physical
source and entire resolver row, for both native successes and refusals. -/
def prepareRequest (session : Nat) (p : MixedShielded.Plan) (limits : Limits) (i : Nat)
    (j : MixedShielded.Job) : Except String (Unit → Json) := do
  let s ← schema p.prepared j
  if s.items ≥ limits.itemBound then throw "unsupported"
  let position := transaction j
  let some original := p.prepared.block.view.transactions[position.1]? | throw "association"
  let some resolved := p.prepared.proposal.rows[position.1]? | throw "association"
  return fun _ => s.payload (some (ownerContext session p i position original resolved))

def request (session : Nat) (p : MixedShielded.Plan) (limits : Limits) (i : Nat)
    (j : MixedShielded.Job) : Except String Json :=
  (prepareRequest session p limits i j).map (· ())

private def code : Failure → String
  | .rejected _ => "invalid"
  | .malformed _ => "malformed"
  | .unsupported _ | .unsupportedCause .. | .deployment _ => "unsupported"
  | .operational _ | .operation .. => "operational"
  | .quota _ => "limit"
  | .context _ => "association"
  | .provider e => e
  | .stale _ => "association"
  | .timeDeferred => "unexpected deferred shielded call"

/-- Interpret a typed reply after the caller has authenticated its wire envelope. -/
def check (observe : Observers) (i : Nat) (j : MixedShielded.Job)
    (e : MixedShielded.Evidence) : IO (Except String Unit) := do
  if j.pool != .sapling then
    if let some action := observe.action then
      let report := RedPallas.checkJob i j e
      action report.observations
      return report.result.mapError code
  let report := RedJubjub.checkJob i j e
  observe.sapling report.observations
  return report.result.mapError code

private def fetch (limits : Limits) (native : String) (request : Json) :
    Option (List NU8ParallelWire.DiskPacket) → IO (Option (Packet × Option (List NU8ParallelWire.DiskPacket)))
  | none => do return some (← process limits native (NU8Framing.line request), none)
  | some [] => pure none
  | some (r :: rs) => do return some (← r.load,some rs)

private def debit (limits : Limits) (used : Nat) (packet : Packet) : Option Nat :=
  match packet with
  | .error _ => some used
  | .ok s => let n := used + s.utf8ByteSize
             if NU8Framing.permits limits.outputBytes n then some n else none

private def frame (request : Json) (packet : Packet) (rows : Diagnostics) :
    Diagnostics × Except String MixedShielded.Evidence :=
  let decoded := frames [request] packet
  (decoded.rows.foldl Diagnostics.append rows, match NU8MixedShieldedWire.evidence decoded.result with
    | .ok [e] => .ok e
    | .ok _ => .error "cardinality"
    | .error f => .error (if f == "foreign" then "association" else f))

/-- The canonical transition consumes one reached typed packet followed by its
local verdict. The recursive call owns exactly the unprocessed suffix; both
the serial stream and the drained parallel wave use this same transition. -/
private def join (limits : Limits) (native : String) (observe : Observers) (trace : IO.Ref (List Json))
    (i used : Nat) (rows : Diagnostics) (parallel : Option (List NU8ParallelWire.DiskPacket)) :
    List NU8ParallelWire.LazySend → IO (Except String (List MixedShielded.Evidence × List Json))
  | [] => do
    unless (parallel.getD []).isEmpty do return .error "cardinality"
    let cells := rows.result
    trace.set cells
    return .ok ([],cells)
  | (j,emit) :: jobs => do
    let q := emit ()
    let some (packet,rest) ← fetch limits native q parallel | return .error "cardinality"
    let some bytes := debit limits used packet | return .error "limit"
    match frame q packet rows with
    | (cells,.error f) =>
      trace.set cells.result
      return .error f
    | (cells,.ok e) =>
      match ← check observe i j e with
      | .error f =>
        trace.set cells.result
        return .error f
      | .ok () =>
        let remaining ← join limits native observe trace (i+1) bytes cells rest jobs
        return remaining.map fun (es,trace) => (e :: es,trace)

def sendJob (session : Nat) (p : MixedShielded.Plan) (limits : Limits)
    (x : MixedShielded.Job × Nat) : Except String NU8ParallelWire.LazySend :=
  (prepareRequest session p limits x.2 x.1).map (x.1,·)

/-- Both scheduling modes use this same authenticated semantic join. The
parallel collector borrows the existing bounded wave runner and drains every
launched handle before the join, never publishing speculative observations. -/
def run (session : Nat) (pool : Option NU8ParallelPool.Pool) (observe : Observers)
    (limits : Limits) (native : String) (p : MixedShielded.Plan) (trace : IO.Ref (List Json)) :
    IO (Except String (List MixedShielded.Evidence × List Json)) := do
  match (MixedShielded.jobs p).zipIdx.mapM (sendJob session p limits) with
  | .error f => return .error (if f == "unsupported" then "unsupported" else "association")
  | .ok jobs =>
    unless NU8ParallelWire.admitFrom limits.requestBytes (some ∘ NU8ParallelWire.LazySend.packet) jobs do return .error "limit"
    match pool with
    | none => join limits native observe trace 0 0 {} none jobs
    | some pool =>
      NU8ParallelWire.withSpool (.error "limit") fun dir => do
        pool.mark "transparent-checked"
        pool.mark "shielded-encoded"
        let out ← NU8ParallelWire.dispatch dir pool limits native jobs
        pool.mark "shielded-joined"
        match out with
        | .error _ => return .error "operational"
        | .ok packets => join limits native observe trace 0 0 {} (some packets) jobs

end Zcash.Runtime.NU8RedJubjub
