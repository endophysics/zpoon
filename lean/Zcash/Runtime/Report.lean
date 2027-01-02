module

public import Lean.Data.Json
public import Zcash.Runtime.ReportProducer
import Zcash.Runtime.LegacyIdentity.Sha256

public section
namespace Zcash.Runtime.Report
open Lean
open Zcash.Runtime.LegacyIdentity (encodeHex)

/-- A producer writes logical JSON to a byte sink, not to an intermediate
JSON tree or string. In particular a sink may split a JSON token or UTF-8 code point. -/
abbrev Document := (ByteArray → IO Unit) → IO Unit

@[inline] def text (s : String) : Document := fun write => write s.toUTF8

private def escapedChar (c : Char) : String :=
  let quoted := (Json.str (String.singleton c)).compress
  (quoted.drop 1 |>.dropEnd 1).toString

private def quoted (s : String) : Document := fun write => do
  if s.utf8ByteSize ≤ 256 then
    text (Json.str s).compress write
  else
    text "\"" write
    for c in s do text (escapedChar c) write
    text "\"" write

@[inline] def array (produce : (Document → IO Unit) → IO Unit) : Document := fun write => do
  text "[" write
  let first ← IO.mkRef true
  produce fun item => do
    if ← first.get then first.set false else text "," write
    item write
  text "]" write

@[inline] def field (name : String) (value : Document) : Document := fun write => do
  quoted name write
  text ":" write
  value write

@[inline] def object (fields : List (String × Document)) : Document := fun write => do
  text "{" write
  let mut first := true
  for (name, value) in fields do
    unless first do text "," write
    field name value write
    first := false
  text "}" write

mutual
  /-- Walk the existing JSON tree. Array membership and the raw map's
  subtrees decrease structurally; neither branch copies its container. -/
  def json (j : Json) : Document :=
    match j with
    | .arr rows => array fun emit => do for _mem : row in rows do emit (json row)
    | .obj ⟨⟨tree⟩⟩ => fun write => do
      text "{" write
      discard <| jsonFields tree true write
      text "}" write
    | .str s => quoted s
    | atom => text atom.compress
  termination_by sizeOf j
  decreasing_by
    · have lt := Array.sizeOf_lt_of_mem _mem
      simp; omega
    · simp; omega

  private def jsonFields (tree : Std.DTreeMap.Internal.Impl String fun _ => Json)
      (first : Bool) (write : ByteArray → IO Unit) : IO Bool := do
    match tree with
    | .leaf => return first
    | .inner _ key val left right =>
      let first ← jsonFields left first write
      unless first do text "," write
      field key (json val) write
      jsonFields right false write
  termination_by sizeOf tree
  decreasing_by all_goals simp; omega
end

@[inline] def value [ToJson α] (a : α) : Document := json (toJson a)

/-- Long retained binary fields are hex-encoded only a bounded slice at a time. -/
def hex (bytes : ByteArray) : Document := fun write => do
  text "\"" write
  for i in [:(bytes.size + 255) / 256] do
    text (encodeHex (bytes.extract (i * 256) ((i + 1) * 256))) write
  text "\"" write

/-- Replay reverse spines in chronological order without copying the spine
or using linear stack. Subdivision keeps at most logarithmically many cursors. -/
private def chronologicalAt (emit : α → IO Unit) : Nat → Nat → List α → IO Unit
  | 0, _, _ => pure ()
  | _ + 1, 0, _ => pure ()
  | _ + 1, 1, x :: _ => emit x
  | _ + 1, _ + 1, [] => pure ()
  | fuel + 1, n + 2, rows => do
    let split := (n + 2) / 2
    chronologicalAt emit fuel (n + 2 - split) (rows.drop split)
    chronologicalAt emit fuel split rows

def chronologicalPrefix (rows : List α) (count : Nat) (emit : α → IO Unit) : IO Unit :=
  chronologicalAt emit (count.log2 + 2) count rows

def chronological (rows : List α) (emit : α → IO Unit) : IO Unit :=
  chronologicalPrefix rows rows.length emit

/-- Deliberate consumer-side reconstruction (used only by bounded Lean test
fixtures); workers never call this collector. -/
def collect (body : Document) : IO Json := do
  let bytes ← IO.mkRef ByteArray.empty
  body (fun fragment => bytes.modify (· ++ fragment))
  let some s := String.fromUTF8? (← bytes.get) | throw (IO.userError "report UTF-8")
  IO.ofExcept (Json.parse s)

@[expose] def payloadBytes : Nat := 4096

/-- This limits a physical input frame, not the logical switch length or
the extent of the returned snapshot. Larger caller limits are allowed. -/
def frameOptions (args : List String) : Except String (Nat × List String) := do
  match args with
  | "--frame-bytes" :: size :: rest =>
    let some n := size.toNat? | throw "invalid frame byte limit"
    if n = 0 then throw "invalid frame byte limit"
    return (n, rest)
  | "--frame-bytes" :: _ => throw "invalid frame byte limit"
  | _ => return (32 * 1024 * 1024, args)

private structure AttemptStats where
  bytes : Nat := 0
  retained : Nat := 0
  dropped : Nat := 0
  retainedBytes : Nat := 0
  lastFailed : Option Json := none

/-- Per-invocation spool. Every attempt has a replayable row, even when its
optional detailed diagnostic copy exceeded the budget. The immutable prefix
ends at the last successfully flushed row, not at a possibly torn write. -/
structure Attempts where private mk ::
  private file : IO.Ref (Option (Except IO.Error (IO.FS.Handle × System.FilePath)))
  private stats : IO.Ref AttemptStats
  private optionalBytes : Nat

def withAttempts (act : Attempts → IO α) (optionalBytes : Nat := 16 * 1024 * 1024) : IO α := do
  let file ← IO.mkRef none
  try act ⟨file, ← IO.mkRef {}, optionalBytes⟩
  finally
    if let some (.ok (_,path)) ← file.swap none then
      -- Disposal is not a second verdict on the already selected state.
      try IO.FS.removeFile path catch e =>
        discard <| (IO.eprintln s!"attempt spool cleanup: {e}").toBaseIO

private def Attempts.openFile (a : Attempts) : IO (Except IO.Error (IO.FS.Handle × System.FilePath)) := do
  match ← a.file.get with
  | some file => return file
  | none =>
    let file ← IO.FS.createTempFile.toBaseIO
    a.file.set (some file)
    return file

private def recorded (before : AttemptStats) (width : Option Nat) (bytes : Nat) : AttemptStats :=
  {before with
    bytes := before.bytes + bytes, retained := before.retained + (if width.isSome then 1 else 0),
    dropped := before.dropped + (if width.isSome then 0 else 1),
    retainedBytes := before.retainedBytes + width.getD 0}

private def attemptWrite (file : IO.FS.Handle) (size : IO.Ref Nat) (fragment : ByteArray) : IO Unit := do
  file.write fragment
  size.modify (· + fragment.size)

/-- Advance the replayable prefix only after a complete append and flush.
The caller determines which fields are mandatory and how to identify a
failed row. A failed spool may never be used for a later append. -/
private def Attempts.append (a : Attempts) (before : AttemptStats) (body : Document)
    (ack : Nat → AttemptStats) (failed : Unit → AttemptStats) : IO Bool := do
  try
    let .ok (file,_) ← a.openFile | throw (IO.userError "open attempt spool")
    let size ← IO.mkRef 0
    let write := attemptWrite file size
    (if before.bytes == 0 then pure () else text "," write)
    body write
    file.flush
    a.stats.set (ack (← size.get))
    pure true
  catch _ =>
    a.stats.set (failed ())
    pure false

/-- Historical acceptance keeps the full receipt association. No optional
quota can replace the record with a diagnostic summary. -/
def Attempts.recordMandatory (a : Attempts) (body : Document) : IO Bool := do
  let before ← a.stats.get
  if before.lastFailed.isSome then return false
  a.append before body (fun n => recorded before (some n) n) fun _ =>
    {before with
      dropped := before.dropped + 1
      lastFailed := some (Json.mkObj [("incomplete", .str "spool")])}

def emptyAttempts : Document := text "[]"

private def diagnosticFields (s : AttemptStats) : Document :=
  object [("retained",text (toJson s.retained).compress),("dropped",text (toJson s.dropped).compress),
    ("retainedBytes",text (toJson s.retainedBytes).compress),("spoolBytes",text (toJson s.bytes).compress)]

def emptyDiagnostics : Document := diagnosticFields {}

def Attempts.snapshot (a : Attempts) : IO (Document × Document) := do
  let s ← a.stats.get
  let body : Document := fun write => do
    text "[" write
    if s.bytes != 0 then
      let some (.ok (_,path)) ← a.file.get | throw (IO.userError "attempt spool missing")
      let file ← IO.FS.Handle.mk path .read
      ReportProducer.readPrefix (fun n => file.read n.toUSize)
        (throw (IO.userError "truncated attempt spool")) write payloadBytes s.bytes
    if let some failed := s.lastFailed then
      unless s.bytes == 0 do text "," write
      json failed write
    text "]" write
  return (body, diagnosticFields s)

structure Outcome where
  invocation : Nat
  owner : List Nat
  status : String
  progress : Nat
  /-- The requested active-chain publication occurred; not merely that the
  returned controller (e.g. charged generations on failure) was retained. -/
  committed : Bool
  /-- Present for the selector's active-chain publication operations. Older
  captures and unrelated commands have no operation discriminator. -/
  operation : Option String := none
  protocol : String := "historical-report-v1"

structure HighWater where
  outputPayloadBytes : Nat := 0
  /-- Includes outcome and chunk framing/LF; the terminal boundary carries
  this measurement and is not one of its sampled frames. -/
  outputFrameBytes : Nat := 0
  inputFrameBytes : Nat := 0
  deriving Repr, DecidableEq

structure Extent where
  bytes : Nat := 0
  frames : Nat := 0
  wireBytes : Nat := 0
  highWater : HighWater := {}
  deriving Repr, DecidableEq

private abbrev BytesBelow (n : Nat) := {b : ByteArray // b.size < n}

private def frame (o : Outcome) (event : String) (fields : List (String × Json)) : String :=
  (Json.mkObj ([("protocol",toJson o.protocol),("event",toJson event),
    ("invocation",toJson o.invocation)] ++ fields)).compress ++ "\n"

def outcomeFrame (o : Outcome) : String :=
  frame o "outcome" ([("owner",toJson o.owner),("status",toJson o.status),
    ("progress",toJson o.progress),("committed",toJson o.committed)] ++
    o.operation.toList.map fun name => ("operation",toJson name))

def chunkFrame (o : Outcome) (offset : Nat) (payload : ByteArray) : String :=
  frame o "chunk" [("offset",toJson offset),("hex",toJson (encodeHex payload))]

def completeFrame (o : Outcome) (bytes : Nat) (high : HighWater) : String :=
  frame o "complete" [("bytes",toJson bytes),("highWater",Json.mkObj [
    ("inputFrameBytes",toJson high.inputFrameBytes),("outputPayloadBytes",toJson high.outputPayloadBytes),
    ("outputFrameBytes",toJson high.outputFrameBytes)])]

private def trackFrame (e : Extent) (bytes : Nat) : Extent :=
  {e with
    frames := e.frames + 1, wireBytes := e.wireBytes + bytes,
    highWater := {e.highWater with outputFrameBytes := max e.highWater.outputFrameBytes bytes}}

private def trackChunk (e : Extent) (size : Nat) : Extent :=
  {e with
    bytes := e.bytes + size,
    highWater := {e.highWater with outputPayloadBytes := max e.highWater.outputPayloadBytes size}}

private def trackComplete (e : Extent) (bytes : Nat) : Extent :=
  {e with frames := e.frames + 1, wireBytes := e.wireBytes + bytes}

private def send (sink : String → IO Unit) (r : IO.Ref Extent) (line : String) : IO Unit := do
  sink line
  r.modify (trackFrame · line.utf8ByteSize)

private def writePayload (sink : String → IO Unit) (o : Outcome) (r : IO.Ref Extent)
    (payload : ByteArray) : IO Unit := do
  send sink r (chunkFrame o (← r.get).bytes payload)
  r.modify (trackChunk · payload.size)

private def writeBody (sendPayload : ByteArray → IO Unit) (body : Document) (limit : Nat)
    (positive : 0 < limit) : IO Unit := do
  let pending ← IO.mkRef (⟨ByteArray.empty, positive⟩ : BytesBelow limit)
  body fun fragment => do
    let tail ← ReportProducer.writeFragment limit positive sendPayload fragment 0 (← pending.get)
    pending.set tail
  let tail ← pending.get
  unless tail.val.isEmpty do sendPayload tail.val

private def finish (sink : String → IO Unit) (o : Outcome) (r : IO.Ref Extent) : IO Extent := do
  let e ← r.get
  let last := completeFrame o e.bytes e.highWater
  sink last
  return trackComplete e last.utf8ByteSize

/-- `sink` publishes independently flushable transport frames. A failure
before the terminal write never attempts completion; a failure flushing the
terminal frame may still be observed by the reader as a genuine completion.
The chosen snapshot is never replaced or the command rerun here. -/
def emit (sink : String → IO Unit) (o : Outcome) (inputFrameBytes : Nat) (body : Document)
    (limit : {n : Nat // 0 < n ∧ n ≤ payloadBytes} := ⟨payloadBytes, by decide⟩) : IO Extent := do
  let r ← IO.mkRef ({highWater := {inputFrameBytes}} : Extent)
  send sink r (outcomeFrame o)
  writeBody (writePayload sink o r) body limit.val limit.property.1
  finish sink o r

/-- Executable demand of the exact report schedule (including LF/envelopes),
usable with an immutable snapshot, with no report retention or host output. -/
def measure (o : Outcome) (inputFrameBytes : Nat) (body : Document) : IO Extent :=
  emit (fun _ => pure ()) o inputFrameBytes body

def deliver (o : Outcome) (inputFrameBytes : Nat) (body : Document) : IO Unit := do
  let stdout ← IO.getStdout
  try
    discard <| emit (fun line => do stdout.putStr line; stdout.flush) o inputFrameBytes body
  catch e =>
    throw (IO.userError s!"{o.protocol} report incomplete: invocation={o.invocation} owner={o.owner} committed={o.committed}; do not resubmit blindly: {e}")

/-- Publication computes one immutable result, selected before even the
first output frame. The report sink can neither substitute nor rerun it. -/
def publishThenReport (publish : IO α) (report : α → IO Unit) : IO α := do
  let selected ← publish
  report selected
  return selected

end Zcash.Runtime.Report
