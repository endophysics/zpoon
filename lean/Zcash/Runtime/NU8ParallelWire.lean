module

public import Zcash.Runtime.NU8ParallelPool
public import Zcash.Runtime.NU8MixedShieldedWire
public import Zcash.Runtime.NU8Recovery
import all Init.System.IO
import all Init.System.ST

public section
namespace Zcash.Runtime.NU8ParallelWire
open Lean Zcash.Experimental.NU8 Acceptance NU8ParallelPool
open NU8MixedShieldedWire

/-- Jobs retain the original occurrence, not a provider-supplied ordinal. -/
abbrev Send := MixedShielded.Job × Json
abbrev LazySend := MixedShielded.Job × (Unit → Json)

def LazySend.packet (x : LazySend) : Json := x.2 ()

def LazySend.materialize (x : LazySend) : Send := (x.1,x.packet)

def LazySend.site (x : LazySend) : Nat × Nat := match x.1 with
  | .old r _ => (r.ordinal,0)
  | .modern j => (j.ordinal,0)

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
  let q := x.2
  let packet ← process limits native (NU8Framing.line q)
  return entry q packet

structure StoredPacket where
  path : System.FilePath
  bytes : Nat

abbrev DiskPacket := Except String StoredPacket

/-- Child retirement precedes handing off the immutable response file.
Paths are owned by the invocation's private directory, not by a child. -/
def store (dir : System.FilePath) (limits : Limits) (native : String) (x : LazySend × Nat) :
    IO (Entry DiskPacket) := do
  let observed ← fetch limits native x.1.materialize
  let value ← match observed.value with
    | .error e => pure (.error e)
    | .ok text => do
      let path := dir / toString x.2
      IO.FS.writeFile path text
      pure (.ok ⟨path,text.utf8ByteSize⟩)
  return {observed with
    value
    observation := Json.mkObj [("diagnosticsOmitted",Json.str "spooled-record")]}

private theorem thenWorld {act : IO α} {next : α → IO β} {s out t}
    (ran : (act >>= next) s = .ok out t) : ∃ a w, act s = .ok a w ∧ next a w = .ok out t := by
  change EST.bind act next s = _ at ran
  cases h : act s with
  | error => simp [EST.bind,h] at ran
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ran⟩

def physicalReplyBound (limits : Limits) (send : LazySend) : Nat :=
  processCapacity limits (NU8Framing.line send.packet)

/-- The file handoff carries the actual reached response size, including a
late provider refusal. It never uses the selected bound as a measurement. -/
theorem stored_extent {dir limits native x s row t} (ran : store dir limits native x s = .ok row t) :
    row.retainedBytes ≤ physicalReplyBound limits x.1 ∧
      row.retainedBytes = row.responseBytes ∧
      (∀ file, row.value = .ok file → file.bytes = row.retainedBytes) := by
  unfold store at ran
  obtain ⟨observed,w,recv,ran⟩ := thenWorld ran
  unfold fetch at recv
  obtain ⟨packet,_,processRan,recv⟩ := thenWorld recv
  cases recv
  cases packet with
  | error reason =>
    change EST.Out.ok _ w = _ at ran
    cases ran
    exact ⟨Nat.zero_le _,rfl,fun _ e => nomatch e⟩
  | ok raw =>
    obtain ⟨_,_,_,ran⟩ := thenWorld ran
    cases ran
    exact ⟨process_bound processRan,rfl,fun _ e => by cases e; rfl⟩

def DiskPacket.load : DiskPacket → IO Packet
  | .error e => pure (.error e)
  | .ok f => do
    let s ← IO.FS.readFile f.path
    return if s.utf8ByteSize == f.bytes then .ok s else .error "operational"

def dispatch (dir : System.FilePath) (pool : Pool) (limits : Limits) (native : String) (sends : List LazySend) :
    IO (Except String (List DiskPacket)) :=
  NU8ParallelPool.run pool "shielded" sends.zipIdx (fun x => x.1.site)
    (store dir limits native) limits.outputBytes

def spoolNeed (limits : Limits) (sends : List LazySend) : Nat :=
  (sends.map (physicalReplyBound limits)).sum

private theorem slotSum {xs ys : List Nat}
    (paired : ∀ (i x : Nat), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ x ≤ y) :
    xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,h,le⟩ := paired 0 x rfl
    cases ys with
    | nil => cases h
    | cons h' ys =>
      cases h
      exact Nat.add_le_add le (ih (fun i z hit => paired (i+1) z hit))

/-- Actual physical spill, including joined speculative files, is bounded
by the source-derived record extents. A raised task has no sealed file. -/
theorem dispatch_extent {dir pool limits native sends result raw}
    (issued : Produced pool "shielded" sends.zipIdx (store dir limits native) limits.outputBytes result raw) :
    (raw.map fun row => row.toOption.elim 0 (·.retainedBytes)).sum ≤ spoolNeed limits sends := by
  unfold spoolNeed
  apply slotSum
  intro i bytes atSlot
  rw [List.getElem?_map] at atSlot
  cases h : raw[i]? with
  | none => simp [h] at atSlot
  | some row =>
    simp only [h,Option.map_some,Option.some.injEq] at atSlot
    subst bytes
    obtain ⟨job,src,actual⟩ := issued.slot i row h
    have fromSource : sends[i]? = some job.1 := by
      have eq := congrArg (Option.map Prod.fst) src
      simpa only [← List.getElem?_map,List.zipIdx_map_fst,Option.map_some] using eq
    refine ⟨physicalReplyBound limits job.1,by simp [fromSource],?_⟩
    cases row with
    | error => exact Nat.zero_le _
    | ok entry =>
      obtain ⟨_,_,ran⟩ := emitted_world actual
      exact (stored_extent ran).1

/-- Use a second on-disk stream for the ordinary join, preserving exact
concatenation even across arbitrary packet boundaries. At most one read
chunk is live; authorization decodes directly into typed evidence. -/
def copyPackets (lim : Limits) (packets : List DiskPacket) (file : IO.FS.Handle) :
    IO (Except Refusal Unit) := do
  let mut used := 0
  for packet in packets do
    let item ← match packet with
      | .error e => return .error (Refusal.ofDetail e)
      | .ok item => pure item
    let n := used + item.bytes
    unless NU8Framing.permits lim.outputBytes n do return .error .limit
    let read ← IO.FS.Handle.mk item.path .read
    let mut remaining := item.bytes
    while remaining != 0 do
      let bytes ← read.read (min remaining NU8Framing.chunkBytes.toNat).toUSize
      if bytes.isEmpty then return .error .limit
      file.write bytes
      remaining := remaining - bytes.size
    unless (← read.read 1).isEmpty do return .error .limit
    used := n
  file.flush
  return .ok ()

def readSpool (limits : Limits) (requests : List LazySend) (replies : List DiskPacket)
    (trace : IO.Ref (List Json)) (decode : Json → Except String α) :=
  readFileWith (copyPackets limits replies) limits requests (Except.ok ∘ LazySend.packet) decode trace

theorem readSpool_map (limits : Limits) (requests : List LazySend) (replies : List DiskPacket)
    (trace : IO.Ref (List Json)) (decode : Json → Except String α) :
    readSpool limits requests replies trace decode =
      (do return mapDecoded decode (← readSpool limits requests replies trace Except.ok)) :=
  readFileWith_map _ _ _ _ _ _

theorem readSpool_identity {limits requests replies} {trace : IO.Ref (List Json)} {s r t}
    (returned : readSpool limits requests replies trace Except.ok s = .ok r t) :
    (∃ e, r = .error e) ∨ ∃ packets, r = .ok (.ok packets) ∧ packets.length = requests.length ∧
      retainedExtent packets ≤ retainedNeed (Except.ok ∘ LazySend.packet) requests :=
  readFileWith_identity _ _ _ _ _ returned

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

def requestQuota (cap : Nat) : Failure :=
  .quota {resource := .checkerBudget, available := some cap}

/-- Refuse the selected request bytes before entering the collector or its spool. -/
def withAdmittedRequests (cap : Nat) (project : α → Option Json) (jobs : List α)
    (act : IO (Except Failure β)) : IO (Except Failure β) :=
  if admitFrom cap project jobs then act else pure (.error (requestQuota cap))

def spoolFailure : Failure :=
  .operation .spool "parallel shielded spool"

def withSpool (refusal : α) (act : System.FilePath → IO α) : IO α :=
  tryCatch (IO.FS.withTempDir act) (fun _ => pure refusal)

def withShieldedSpool (act : System.FilePath → IO (Except Failure α)) : IO (Except Failure α) :=
  withSpool (.error spoolFailure) act

theorem withTempDir_returned {act : System.FilePath → IO α} {s a t}
    (ran : IO.FS.withTempDir act s = .ok a t) :
    ∃ dir before after, IO.FS.createTempDir s = .ok dir before ∧ act dir before = .ok a after := by
  unfold IO.FS.withTempDir at ran
  obtain ⟨dir,before,created,ran⟩ := thenWorld ran
  change EST.bind (tryFinally' (act dir) (fun _ => IO.FS.removeDirAll dir))
    (EST.pure ∘ Prod.fst) before = _ at ran
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at ran
  cases body : act dir before with
  | error e st => cases cleanup : IO.FS.removeDirAll dir st <;> simp only [body,cleanup] at ran <;> cases ran
  | ok value after =>
    cases cleanup : IO.FS.removeDirAll dir after <;> simp only [body,cleanup] at ran <;> cases ran
    exact ⟨dir,before,after,created,body⟩

theorem withSpool_reached {refusal : α} {act : System.FilePath → IO α} {s a t}
    (ran : withSpool refusal act s = .ok a t) :
    (∃ e before, IO.FS.withTempDir act s = .error e before ∧ a = refusal) ∨
      ∃ dir before after, IO.FS.createTempDir s = .ok dir before ∧ act dir before = .ok a after := by
  change EST.tryCatch (IO.FS.withTempDir (m := IO) act) (fun _ => EST.pure refusal) s = _ at ran
  cases h : (IO.FS.withTempDir (m := IO) act) s with
  | error e before =>
    simp only [EST.tryCatch,h] at ran
    cases ran
    exact .inl ⟨e,_,rfl,rfl⟩
  | ok v w =>
    simp only [EST.tryCatch,h] at ran
    cases ran
    exact .inr (withTempDir_returned h)

theorem withSpool_returned {refusal : α} {act : System.FilePath → IO α} {s a t}
    (ran : withSpool refusal act s = .ok a t) :
    a = refusal ∨ ∃ dir before after,
      IO.FS.createTempDir s = .ok dir before ∧ act dir before = .ok a after :=
  (withSpool_reached ran).imp (fun ⟨_,_,_,eq⟩ => eq) id

def shieldedSends (limits : Limits) (p : MixedShielded.Plan) : Except String (List LazySend) :=
  (MixedShielded.jobs p).mapM fun j =>
    ((prepareJob limits p.prepared j).map (j,·)).mapError (fun e => if e == "unsupported" then e else "provider")

def shieldedIn (pool : Pool) (limits : Limits) (native : String) (requests : List LazySend)
    (trace : IO.Ref (List Json)) (dir : System.FilePath) :
    IO (Except String (List MixedShielded.Evidence × List Json)) := do
  let output ← dispatch dir pool limits native requests
  pool.mark "shielded-joined"
  match output with
  | .error _ => return .error "operational"
  | .ok replies =>
    match ← readSpool limits requests replies trace decodeEvidence with
    | .error reason => return .error (frameStatus reason.detail)
    | .ok (.error e) => return .error (decodeStatus e)
    | .ok (.ok rows) => return .ok (rows,← trace.get)

def shielded (pool : Pool) (limits : Limits) (native : String) (p : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : IO (Except String (List MixedShielded.Evidence × List Json)) := do
  pool.mark "transparent-checked"
  match shieldedSends limits p with
  | .error e => return .error e
  | .ok requests =>
    unless admitFrom limits.requestBytes (some ∘ LazySend.packet) requests do return .error "limit"
    pool.mark "shielded-encoded"
    withSpool (.error "limit") (shieldedIn pool limits native requests trace)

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
