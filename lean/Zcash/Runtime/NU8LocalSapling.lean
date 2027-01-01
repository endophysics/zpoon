module

public import Zcash.Runtime.NU8RedJubjub

public section
namespace Zcash.Runtime.NU8LocalSapling
open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Zcash.Runtime.WireV7.Transport

abbrev Trace := IO.Ref (Array Json)
abbrev Gate := Nat → MixedShielded.Job → IO (Except Failure MixedShielded.Evidence)

def failure (j : MixedShielded.Job) : LocalSaplingCheck.Error → Failure
  | .association => .provider "local-sapling-association"
  | .fields => .rejected (.saplingSource j.occurrence)
  | .variant => .unsupportedCause .mode "Sapling signature variant"
  | .spend i => .rejected (.saplingSpend j.occurrence i)
  | .proof _ _ (.key _) => .provider "local-sapling-key"
  | .proof output i cause => .rejected (.saplingProof j.occurrence output i cause)
  | .binding => .rejected (.saplingBinding j.occurrence)

/-- Translation of the fixed native shielded protocol statuses. Host-side
    byte admission and spool failures are classified at their own sites. -/
def wireFailure : String → Failure
  | "limit" => .quota {resource := .checkerBudget}
  | "timeout" => .operation .provider "shielded timeout"
  | "cancelled" => .operation .cancelled "shielded cancelled"
  | "retirement" => .operational "shielded retirement"
  | "capability" => .operational "shielded capability"
  | "unsupported" => .unsupported "shielded request"
  | "operational" => .operational "shielded provider"
  | "foreign" => .stale "shielded association"
  | "invalid" => .rejected .shieldedInput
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
    return .error (failure j e)
  | .ok none => return .error (.provider "local-sapling-association")
  | .ok (some checked) =>
    let w := checked.site.wire
    trace.modify (·.push (.mkObj (("accepted",toJson true) :: fields ++
      [("spends",toJson w.spends.length),("outputs",toJson w.outputs.length),
       ("binding",toJson true)])))
    return .ok (.localSapling checked)

structure Slot where
  job : MixedShielded.Job
  position : Nat
  emit : Option (Unit → Json)

def Slot.packet (s : Slot) : Option Json := s.emit.map (· ())

def makeSlot (session : Nat) (p : MixedShielded.Plan) (limits : Limits)
    (localSapling : Bool) (coversAction : MixedShielded.Job → Bool)
    (indexed : MixedShielded.Job × Nat) : Except Failure Slot := do
  let (job,i) := indexed
  if coversAction job || (localSapling && job.pool == .sapling) then return ⟨job,i,none⟩
  let emit ← (NU8RedJubjub.prepareRequest session p limits i job).mapError wireFailure
  return ⟨job,i,some emit⟩

def schedule (session : Nat) (p : MixedShielded.Plan) (limits : Limits)
    (localSapling : Bool := true) (coversAction : MixedShielded.Job → Bool := fun _ => false) :
    Except Failure (List Slot) :=
  (MixedShielded.jobs p).zipIdx.mapM (makeSlot session p limits localSapling coversAction)

private def nativeCheck (observe : NU8RedJubjub.Observers) (i : Nat) (j : MixedShielded.Job)
    (e : MixedShielded.Evidence) (compareSapling := false) : IO (Except Failure Unit) := do
  if compareSapling && j.pool == .sapling then
    let report := RedJubjub.checkJob i j e
    observe.sapling report.observations
    return report.result
  match observe.action with
  | none =>
    if !(MixedShielded.association j e) then return .error (mixedError .association)
    if !(e.receipts.all Authorization.Shielded.Receipt.accepted) then return .error (mixedError (.invalid j.occurrence))
    return .ok ()
  | some report =>
    let checked := RedPallas.checkJob i j e
    report checked.observations
    return checked.result

private def joinSelected (observe : NU8RedJubjub.Observers) (localSapling : Option Gate)
    (localAction : Option ((MixedShielded.Job → Bool) × Gate)) (compareSapling : Bool)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json)) (slots : List Slot)
    (packets : Option (List NU8ParallelWire.DiskPacket)) :
    IO (Except Failure (List MixedShielded.Evidence × List Json)) := do
  let mut parallel := packets
  let mut used := 0
  let mut results := #[]
  let mut rows : Diagnostics := {}
  for s in slots do
    let answer ← match s.packet with
      | none =>
        let gate := if s.job.pool == .sapling then localSapling else localAction.map Prod.snd
        match gate with
        | some check => check s.position s.job
        | none => pure (.error (.provider "local shielded schedule"))
      | some q => do
        let packet ← match parallel with
          | none => process limits native (NU8Framing.line q)
          | some [] => return .error (wireFailure "cardinality")
          | some (r :: rs) => parallel := some rs; r.load
        used := used + packet.toOption.elim 0 String.utf8ByteSize
        unless NU8Framing.permits limits.outputBytes used do
          return .error (.quota {
            resource := .checkerBudget
            requested := some used
            available := some limits.outputBytes })
        let decoded := frames [q] packet
        rows := decoded.rows.foldl Diagnostics.append rows
        trace.set rows.result
        let e ← match evidence decoded.result with
          | .ok [e] => pure e
          | .ok _ => return .error (wireFailure "cardinality")
          | .error f => return .error (wireFailure f)
        (← nativeCheck observe s.position s.job e compareSapling).map (fun _ => e) |> pure
    match answer with
    | .error e => return .error e
    | .ok answer => results := results.push answer
  unless (parallel.getD []).isEmpty do return .error (wireFailure "cardinality")
  return .ok (results.toList,rows.result)

/-- Drain bounded waves to a private spool, then consume native and local
results in original order. Serial dispatch never queues wire payloads. -/
def runSelected (session : Nat) (pool : Option NU8ParallelPool.Pool)
    (observe : NU8RedJubjub.Observers) (localSapling : Option Gate)
    (localAction : Option ((MixedShielded.Job → Bool) × Gate))
    (compareSapling : Bool)
    (limits : Limits) (native : String) (p : MixedShielded.Plan) (trace : IO.Ref (List Json)) :
    IO (Except Failure (List MixedShielded.Evidence × List Json)) := do
  let coversAction := (localAction.map Prod.fst).getD (fun _ => false)
  match schedule session p limits localSapling.isSome coversAction with
  | .error e => return .error e
  | .ok slots => NU8ParallelWire.withAdmittedRequests limits.requestBytes Slot.packet slots <| do
    let consume := joinSelected observe localSapling localAction compareSapling limits native trace slots
    match pool with
    | none => consume none
    | some pool =>
      NU8ParallelWire.withShieldedSpool fun dir => do
        pool.mark "transparent-checked"
        pool.mark "shielded-encoded"
        let sends := slots.filterMap fun s => s.emit.map fun emit => (s.job,emit)
        let out ← NU8ParallelWire.dispatch dir pool limits native sends
        pool.mark "shielded-joined"
        match out with
        | .error _ => return .error NU8ParallelWire.spoolFailure
        | .ok replies => consume (some replies)

def run (session : Nat) (pool : Option NU8ParallelPool.Pool) (observe : NU8RedJubjub.Observers)
    (keys : Zcash.Validation.Historical.SaplingGroth16.Keys) (localTrace : Trace)
    (limits : Limits) (native : String) (p : MixedShielded.Plan) (trace : IO.Ref (List Json)) :
    IO (Except Failure (List MixedShielded.Evidence × List Json)) :=
  runSelected session pool observe (some (check keys session p localTrace)) none false limits native p trace

end Zcash.Runtime.NU8LocalSapling
