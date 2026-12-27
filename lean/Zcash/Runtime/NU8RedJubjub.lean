module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8RedPallas

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Zcash.Runtime.WireV7.Transport

private def transaction (j : MixedShielded.Job) : Nat × Nat := match j with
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

/-- The legacy fields/native operation remain unchanged. The opaque echo
additionally binds every reached job to this session/generation, physical
source and entire resolver row, for both native successes and refusals. -/
def request (session : Nat) (p : MixedShielded.Plan) (limits : Limits) (i : Nat)
    (j : MixedShielded.Job) : Except String Json := do
  let r ← requestJob limits p.prepared j
  let (tx,version) := transaction j
  let some original := p.prepared.block.view.transactions[tx]? | throw "association"
  let some resolved := p.prepared.proposal.rows[tx]? | throw "association"
  let c := original.source
  let owner := Json.mkObj [
    ("session",toJson session),("generation",toJson p.prepared.request.parameters.job),
    ("block",.str p.prepared.block.headerId.displayHex),("fingerprint",.str p.prepared.block.fingerprint.displayHex),
    ("cut",TypedCoinReport.renderCut p.prepared.request.parent.economics.cut),
    ("jobIndex",toJson i),("transaction",toJson tx),("version",toJson version),
    ("original",.str (encodeHex (c.bytes.extract c.position c.limit))),
    ("spent",TypedCoinReport.renderSpent resolved)]
  let scope ← r.getObjVal? "scope"
  return r.setObjVal! "scope" (scope.setObjVal! "owner" owner)

private def code : Failure → String
  | .rejected _ => "invalid"
  | .unsupported _ => "unsupported"
  | .operational _ => "operational"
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

/-- Reached replies are interpreted in canonical order. An earlier semantic
failure stops after its associated frame even when a later parallel exchange
already produced malformed data, timed out or exhausted the remaining cap. -/
private def join (limits : Limits) (native : String) (observe : Observers) (trace : IO.Ref (List Json))
    (jobs : List NU8ParallelWire.Send) (parallel : Option (List Packet)) :
    IO (Except String (List MixedShielded.Evidence × List Json)) := do
  let mut remaining := parallel.getD []
  let mut bytes := 0
  let mut evidence := #[]
  let mut rows := #[]
  for ((j,request),i) in jobs.zipIdx do
    let packet ← if parallel.isSome then do
        let packet :: tail := remaining | return .error "cardinality"
        remaining := tail
        pure packet
      else
        process limits native (NU8Framing.line request)
    if let .ok raw := packet then
      bytes := bytes + raw.utf8ByteSize
      if bytes > limits.outputBytes then return .error "limit"
    let decoded := frames [request] packet
    for row in decoded.rows do rows := rows.push row
    let parsed := NU8MixedShieldedWire.evidence decoded.result
    let e ← match parsed with
      | .ok [e] => pure e
      | .error f =>
        trace.set rows.toList
        return .error (if f == "foreign" then "association" else f)
      | _ =>
        trace.set rows.toList
        return .error "cardinality"
    match ← check observe i j e with
    | .error f =>
      trace.set rows.toList
      return .error f
    | .ok () => evidence := evidence.push e
  unless remaining.isEmpty do return .error "cardinality"
  trace.set rows.toList
  return .ok (evidence.toList, rows.toList)

/-- Both scheduling modes use this same authenticated semantic join. The
parallel collector borrows the existing bounded wave runner and drains every
launched handle before the join, never publishing speculative observations. -/
def run (session : Nat) (pool : Option NU8ParallelPool.Pool) (observe : Observers)
    (limits : Limits) (native : String) (p : MixedShielded.Plan) (trace : IO.Ref (List Json)) :
    IO (Except String (List MixedShielded.Evidence × List Json)) := do
  let jobs ← match (MixedShielded.jobs p).zipIdx.mapM
      (fun (j,i) => (request session p limits i j).map (j,·)) with
    | .error "unsupported" => return .error "unsupported"
    | .error _ => return .error "association"
    | .ok jobs => pure jobs
  if !NU8ParallelWire.admit limits.requestBytes 0 (jobs.map Prod.snd) then return .error "limit"
  match pool with
  | none => join limits native observe trace jobs none
  | some pool =>
    pool.mark "transparent-checked"
    pool.mark "shielded-encoded"
    let out ← NU8ParallelPool.run pool "shielded" jobs NU8ParallelWire.site (NU8ParallelWire.fetch limits native)
      limits.outputBytes
    pool.mark "shielded-joined"
    match out with
    | .error _ => return .error "operational"
    | .ok packets => join limits native observe trace jobs (some packets)

end Zcash.Runtime.NU8RedJubjub
