module

public import Zcash.Runtime.NU8RedJubjub

public section
namespace Zcash.Runtime.NU8LocalSapling
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Zcash.Runtime.WireV7.Transport

abbrev Trace := IO.Ref (Array Json)
abbrev Gate := Nat → MixedShielded.Job → IO (Except Failure MixedShielded.Evidence)

def failure : LocalSaplingCheck.Error → Failure
  | .association => .provider "local-sapling-association"
  | .fields => .rejected "local-sapling-source"
  | .variant => .unsupported "Sapling signature variant"
  | .spend _ => .rejected "local-sapling-spend"
  | .proof .. => .rejected "local-sapling-proof"
  | .binding => .rejected "local-sapling-binding"

def wireFailure : String → Failure
  | "limit" => .operational "shielded representation"
  | "timeout" => .operational "shielded timeout"
  | "capability" => .operational "shielded capability"
  | "unsupported" => .unsupported "shielded request"
  | "operational" => .operational "shielded provider"
  | "foreign" => .stale "shielded association"
  | "invalid" => .rejected "shielded input"
  | e => .provider ("shielded: " ++ e)

private def position : MixedShielded.Job → Nat × Nat
  | .old r _ => (r.ordinal, match r.view with | .v5 _ => 5 | .v6 _ => 6)
  | .modern j => (j.ordinal,7)

private def refused : LocalSaplingCheck.Error → List (String × Json)
  | .proof output i cause => [("role",.str (if output then "outputProof" else "spendProof")),
      ("index",toJson i),("cause",.str (reprStr cause))]
  | .spend i => [("role",.str "spendSignature"),("index",toJson i)]
  | .binding => [("role",.str "binding")]
  | .variant => [("role",.str "variant")]
  | .fields => [("role",.str "representation")]
  | .association => [("role",.str "association")]

/-- The selected key pair is immutable across all sites. Diagnostics report
    actual reached local outcomes, never native authorizations. -/
def check (keys : Zcash.Validation.Historical.SaplingGroth16.Keys) (session : Nat)
    (p : MixedShielded.Plan) (trace : Trace) : Gate := fun i j => do
  let (tx,version) := position j
  let owner := LocalSaplingCheck.owner session p.prepared i
  let fields := [("job",toJson i),("transaction",toJson tx),("version",toJson version)]
  match LocalSaplingCheck.run keys owner j with
  | .error e =>
    trace.modify (·.push (.mkObj (("accepted",toJson false) :: fields ++ refused e)))
    return .error (failure e)
  | .ok none => return .error (.provider "local-sapling-association")
  | .ok (some checked) =>
    let w := checked.site.wire
    trace.modify (·.push (.mkObj (("accepted",toJson true) :: fields ++
      [("spends",toJson w.spends.length),("outputs",toJson w.outputs.length),
       ("binding",toJson true)])))
    return .ok (.localSapling checked)

private structure Slot where
  job : MixedShielded.Job
  position : Nat
  packet : Option Json

private def schedule (session : Nat) (p : MixedShielded.Plan) (limits : Limits) :
    Except Failure (List Slot) := (MixedShielded.jobs p).zipIdx.mapM fun (job,i) => do
  if job.pool == .sapling then return ⟨job,i,none⟩
  let q ← (NU8RedJubjub.request session p limits i job).mapError wireFailure
  return ⟨job,i,some q⟩

private def nativeCheck (observe : NU8RedJubjub.Observers) (i : Nat) (j : MixedShielded.Job)
    (e : MixedShielded.Evidence) : IO (Except Failure Unit) := do
  match observe.action with
  | none =>
    if !(MixedShielded.association j e) then return .error (mixedError .association)
    if !(e.receipts.all Authorization.Shielded.Receipt.accepted) then return .error (mixedError .invalid)
    return .ok ()
  | some report =>
    let checked := RedPallas.checkJob i j e
    report checked.observations
    return checked.result

/-- Drain the bounded native wave, then consume the original job sequence,
    interleaving its native residual replies with locally checked Sapling.
    Serial dispatch performs that same join without speculative replies. -/
def run (session : Nat) (pool : Option NU8ParallelPool.Pool) (observe : NU8RedJubjub.Observers)
    (keys : Zcash.Validation.Historical.SaplingGroth16.Keys) (localTrace : Trace)
    (limits : Limits) (native : String) (p : MixedShielded.Plan) (trace : IO.Ref (List Json)) :
    IO (Except Failure (List MixedShielded.Evidence × List Json)) := do
  let slots ← match schedule session p limits with
    | .error e => return .error e
    | .ok slots => pure slots
  let sends := slots.filterMap fun s => s.packet.map fun q => (s.job,q)
  unless NU8ParallelWire.admit limits.requestBytes 0 (sends.map Prod.snd) do
    return .error (wireFailure "limit")
  let mut parallel ← match pool with
    | none => pure none
    | some pool => do
      pool.mark "transparent-checked"
      pool.mark "shielded-encoded"
      let out ← NU8ParallelPool.run pool "shielded" sends NU8ParallelWire.site
        (NU8ParallelWire.fetch limits native) limits.outputBytes
      pool.mark "shielded-joined"
      match out with
      | .error _ => return .error (.operational "parallel shielded")
      | .ok replies => pure (some replies)
  let gate := check keys session p localTrace
  let mut used := 0
  let mut results := #[]
  let mut rows := #[]
  for s in slots do
    let answer ← match s.packet with
      | none => gate s.position s.job
      | some q => do
        let packet ← match parallel with
          | none => process limits native (NU8Framing.line q)
          | some [] => return .error (wireFailure "cardinality")
          | some (r :: rs) => parallel := some rs; pure r
        used := used + packet.toOption.elim 0 String.utf8ByteSize
        if used > limits.outputBytes then return .error (wireFailure "limit")
        let decoded := frames [q] packet
        rows := decoded.rows.foldl Array.push rows
        trace.set rows.toList
        let e ← match evidence decoded.result with
          | .ok [e] => pure e
          | .ok _ => return .error (wireFailure "cardinality")
          | .error f => return .error (wireFailure f)
        (← nativeCheck observe s.position s.job e).map (fun _ => e) |> pure
    match answer with
    | .error e => return .error e
    | .ok answer => results := results.push answer
  unless (parallel.getD []).isEmpty do return .error (wireFailure "cardinality")
  return .ok (results.toList,rows.toList)

end Zcash.Runtime.NU8LocalSapling
