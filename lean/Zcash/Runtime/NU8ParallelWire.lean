module

public import Zcash.Runtime.NU8ParallelPool
public import Zcash.Runtime.NU8MixedShieldedWire
public import Zcash.Runtime.NU8Recovery

public section
namespace Zcash.Runtime.NU8ParallelWire
open Lean Zcash.Experimental.NU8 Acceptance NU8ParallelPool
open NU8MixedShieldedWire

/-- Jobs retain the original occurrence, not a provider-supplied ordinal. -/
abbrev Send := MixedShielded.Job × Json

def site (x : Send) : Nat × Nat := match x.1 with
  | .old r _ => (r.ordinal,0)
  | .modern j => (j.ordinal,0)

/-- Local parsing is diagnostic only. A framing, echo or evidence failure
must not stop later exchanges: the reference first waits for process exit. -/
def entry (request : Json) (packet : Packet) : Entry Packet :=
  let check := frames [request] packet
  let reply := check.result.bind fun rs => match rs with
    | [r] => .ok r
    | _ => .error "cardinality"
  let bytes := packet.toOption.elim 0 String.utf8ByteSize
  let ops := (reply.toOption.bind fun r => (r.getObjVal? "calls" >>= Json.getArr?).toOption).elim 0 (·.size)
  let status := match reply with
    | .error e => e
    | .ok r => if (r.getObjVal? "failure").isOk then "refusal" else "received"
  {value := packet, status, observation := toJson check.rows, operations := ops,
   requestBytes := (NU8Framing.line request).utf8ByteSize, responseBytes := bytes,
   retainedBytes := bytes, stop := !packet.isOk}

def fetch (limits : Limits) (native : String) (x : Send) : IO (Entry Packet) := do
  let packet ← process limits native (NU8Framing.line x.2)
  return entry x.2 packet

/-- A process refusal discards all previously returned slices. Their order
is retained without concatenating the output bytes into another batch. -/
def stream (cap : Nat) : Nat → List String → List Packet → Except String (List String)
  | _, acc, [] => .ok acc.reverse
  | _, _, .error e :: _ => .error e
  | used, acc, .ok s :: tail =>
    if cap ≠ 0 ∧ used + s.utf8ByteSize > cap then .error "limit"
    else stream cap (used + s.utf8ByteSize) (s :: acc) tail

def admit (cap : Nat) : Nat → List Json → Bool
  | _, [] => true
  | used, q :: qs =>
    match NU8Framing.debit cap used (NU8Framing.line q).utf8ByteSize with
    | none => false
    | some next => admit cap next qs

private def admitMapped (cap : Nat) (project : α → Option Json) : Nat → List α → Bool
  | _, [] => true
  | used, x :: xs =>
    match project x with
    | none => admitMapped cap project used xs
    | some q =>
      match NU8Framing.debit cap used (NU8Framing.line q).utf8ByteSize with
      | none => false
      | some next => admitMapped cap project next xs

/-- Caller quota checks can traverse lazy descriptors without retaining
their serializations. The derived-production case needs no prepass. -/
def admitFrom (cap : Nat) (project : α → Option Json) (jobs : List α) : Bool :=
  if cap = 0 then true else admitMapped cap project 0 jobs

private theorem admitMapped_eq (cap : Nat) (project : α → Option Json) (xs : List α) (used : Nat) :
    admitMapped cap project used xs = admit cap used (xs.filterMap project) := by
  induction xs generalizing used with
  | nil => rfl
  | cons x xs ih =>
    cases h : project x
    · simp [admitMapped,h,ih]
    · simp only [admitMapped,h,List.filterMap_cons,admit]
      split <;> simp [ih]

private theorem admit_zero (qs : List Json) (n : Nat) : admit 0 n qs = true := by
  induction qs generalizing n with
  | nil => rfl
  | cons q qs ih => simp [admit,NU8Framing.debit,ih]

theorem admitFrom_eq (cap : Nat) (project : α → Option Json) (jobs : List α) :
    admitFrom cap project jobs = admit cap 0 (jobs.filterMap project) := by
  unfold admitFrom
  split
  · subst cap; exact (admit_zero _ _).symm
  · exact admitMapped_eq _ _ _ _

def shielded (pool : Pool) (limits : Limits) (native : String) (p : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : IO (Except String (List MixedShielded.Evidence × List Json)) := do
  pool.mark "transparent-checked"
  match encode limits p with
  | .error e => return .error e
  | .ok requests =>
    if !admit limits.requestBytes 0 requests then return .error "limit"
    pool.mark "shielded-encoded"
    let output ← NU8ParallelPool.run pool "shielded" ((MixedShielded.jobs p).zip requests)
      site (fetch limits native) limits.outputBytes
    pool.mark "shielded-joined"
    match output with
    | .error _ => return .error "operational"
    | .ok replies =>
      let checked := framesParts requests (stream limits.outputBytes 0 [] replies)
      trace.set checked.rows
      return (evidence checked.result).map (·,checked.rows)

abbrev RecoveryCollector := Economics.RecoveryJob → IO.Ref (List Json) → IO (Except Failure Economics.Replies)

private def recoverUsing (collect : RecoveryCollector) (job : Economics.RecoveryJob) :
    IO (Entry (Except Failure Economics.Replies × List Json)) := do
  let trace ← IO.mkRef []
  let result ← collect job trace
  let rows ← trace.get
  let native := rows.find? fun r => (r.getObjVal? "exit").isOk
  let width := fun key => (native.bind fun r => (r.getObjValAs? Nat key).toOption).getD 0
  let diagnostic := rows.head?.filter fun r => (r.getObjVal? "implementation").isOk
  return {value := (result,rows), status := if result.isOk then "received" else "refusal",
          observation := toJson rows, operations := if result.isOk then job.actions.length else 0,
          requestBytes := width "requestBytes", responseBytes := width "responseBytes",
          localDiagnosticBytes := diagnostic.map fun r => r.compress.utf8ByteSize + 1}

private abbrev recover (binary : String) := recoverUsing (NU8Recovery.collect binary)

def recoveryUsing (pool : Pool) (collect : RecoveryCollector) (job : Economics.RecoveryJob)
    (trace : IO.Ref (List Json)) : IO (Except Failure Economics.Replies) := do
  pool.mark "shielded-decoded"
  if !job.ready || job.actions.isEmpty then return ← collect job trace
  let .ok [(result,rows)] ← NU8ParallelPool.run pool "recovery" [job] (fun _ => (0,0)) (recoverUsing collect)
    | return .error (.operational "parallel recovery")
  trace.set rows
  return result

abbrev recovery (pool : Pool) (binary : String) := recoveryUsing pool (NU8Recovery.collect binary)

def recoverySelected (pool : Pool) (selection : NU8Recovery.Selection) (binary : String) :=
  recoveryUsing pool (NU8Recovery.selected selection binary)

end Zcash.Runtime.NU8ParallelWire
