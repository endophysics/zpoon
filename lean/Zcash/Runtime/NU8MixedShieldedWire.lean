module

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Runtime.WireV7.AuthorizationWire
public import Zcash.Runtime.NU8Framing
import all Init.System.ST
import all Init.System.IO

public section

namespace Zcash.Runtime.NU8MixedShieldedWire
open Lean Zcash.Types Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Runtime.WireV7.Transport
open NU8Framing

/-- Zero request/reply quotas select extents from the operation. Nonzero
values are additional host quotas. The native Sapling and Action adapters
have a separate `u16::MAX` vector-length ABI. -/
structure Limits where
  requestBytes : Nat := 0
  outputBytes : Nat := 0
  stderrBytes : Nat := 1024 * 1024
  deadlineMs : Nat := 60000
  itemBound : Nat := 65536

def productionLimits : Limits := {}

private def hex (b : ByteArray) : Json := .str (encodeHex b)
private def word (x : Hash32) : Json := hex x.toWireBytes
private def signed (message : ByteArray) (signature : ByteArray) : Json :=
  Json.mkObj [("message", hex message), ("signature", hex signature)]

/-- Requests retain the original bytes and the complete resolved spent vector
in their echoed scope. The native worker's success is not a checked receipt. -/
def scope (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Json :=
  Json.mkObj [
    ("cut", Zcash.Runtime.TypedCoinReport.renderCut p.request.parent.economics.cut),
    ("job", toJson p.request.parameters.job),
    ("fingerprint", word p.block.fingerprint),
    ("header", word p.block.headerId),
    ("ordinal", toJson r.ordinal),
    ("source", hex (r.view.span.extract r.view.bytes)),
    ("start", toJson r.view.span.start), ("stop", toJson r.view.span.stop),
    ("previous", toJson (r.previousOutputs.map fun o =>
      Json.mkObj [("value", toJson o.value), ("scriptPubKey", hex o.scriptPubKey)]))]

/-- Derive the largest checked vector from the original job. Keep the payload
lazy so a rejected cardinality never allocates the corresponding JSON. -/
structure Schema where
  items : Nat
  payload : Option Json → Json

def Schema.request (bound : Nat) (s : Schema) : Except String Json :=
  if s.items ≥ bound then .error "unsupported" else .ok (s.payload none)

private def sapling (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String Schema := do
  let v := Zcash.Validation.Historical.SaplingAuthorization.componentOf r.view
  let some (balance, _) := v.balance | throw "balance"
  let some binding := v.bindingSig | throw "binding"
  if v.spends.length ≠ v.spendProofs.length ∨ v.spends.length ≠ v.spendAuthSigs.length ∨
      v.outputs.length ≠ v.outputProofs.length then throw "cardinality"
  return ⟨max v.spends.length v.outputs.length, fun owner =>
    let raw := r.view.bytes
    let spends := (v.spends.zip (v.spendProofs.zip v.spendAuthSigs)).map fun (s, proof, signature) =>
      Json.mkObj [("cv", word s.cv), ("nf", word s.nullifier), ("rk", word s.rk),
        ("proof", hex (proof.extract raw)), ("auth", signed r.message.val (signature.extract raw))]
    let outputs := (v.outputs.zip v.outputProofs).map fun (o, proof) =>
      Json.mkObj [("cv", word o.cv), ("cmu", word o.cmu), ("epk", word o.ephemeralKey),
        ("proof", hex (proof.extract raw))]
    let body := Json.mkObj [("balance", toJson balance),
      ("anchor", optional (fun a => word a.1) v.anchor),
      ("spends", toJson spends), ("outputs", toJson outputs),
      ("binding", signed r.message.val (binding.extract raw))]
    let context := scope p r
    Json.mkObj [("scope", owner.elim context (context.setObjVal! "owner")), ("pool", .str "sapling"),
      ("revision", .str "Sapling"), ("bundle", body)]⟩

private def action (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) (ironwood : Bool) : Except String Schema := do
  let pool := if ironwood then Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
    else Zcash.Validation.Historical.ActionAuthorization.Pool.orchard
  let some component := r.view.region pool | throw "pool"
  let some tail := component.tail | throw "tail"
  if component.actions.length ≠ tail.actionSigs.length then throw "cardinality"
  return ⟨component.actions.length, fun owner =>
    let raw := r.view.bytes
    let actions := (component.actions.zip tail.actionSigs).map fun (a, signature) =>
      Json.mkObj [("cv", word a.cv), ("nf", word a.nullifier), ("rk", word a.rk),
        ("cmx", word a.cmx), ("epk", word a.ephemeralKey),
        ("auth", signed r.message.val (signature.extract raw))]
    let body := Json.mkObj [("balance", toJson tail.balance), ("anchor", word tail.anchor),
      ("flags", toJson tail.flags.toNat), ("actions", toJson actions),
      ("proof", hex (tail.proof.extract raw)),
      ("binding", signed r.message.val (tail.bindingSig.extract raw))]
    let context := scope p r
    Json.mkObj [("scope", owner.elim context (context.setObjVal! "owner")),
      ("pool", .str (if ironwood then "ironwood" else "orchard")),
      ("revision", .str "PostNu6_3"), ("bundle", body)]⟩

def schema (p : Zcash.Experimental.NU8.Policy.Prepared) : Job → Except String Schema
  | .old r .sapling => sapling p r
  | .old r .orchard => action p r false
  | .old r .ironwood => action p r true
  | .modern j =>
    let count := match j.bundle with
      | .sapling s => max s.spends.length s.outputs.length
      | .protocol a => a.actions.length
    .ok ⟨count, Zcash.Runtime.WireV7.AuthorizationWire.requestOwned j⟩

def prepareJob (limits : Limits) (p : Zcash.Experimental.NU8.Policy.Prepared) (j : Job) :
    Except String (Unit → Json) := do
  let s ← schema p j
  if s.items ≥ limits.itemBound then throw "unsupported"
  return fun _ => s.payload none

def requestJob (limits : Limits) (p : Zcash.Experimental.NU8.Policy.Prepared) (j : Job) : Except String Json :=
  (prepareJob limits p j).map (· ())

def requests (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String (List Json) :=
  r.pools.mapM fun pool => requestJob productionLimits p (.old r pool)

/-- Only the process may decide this phase. Even a foreign echo from an
earlier line is unobservable if the process exits unsuccessfully. -/
abbrev Packet := Except String String

private def field (j : Json) (name : String) : Json :=
  (j.getObjVal? name).toOption.getD .null

private def arraySize (j : Json) (name : String) : Nat :=
  ((field j name).getArr?.toOption.getD #[]).size

/-- The native reply echoes the original request once. In excess of that
echo it has a fixed result/refusal envelope, one aggregate proof (including
its repeated hex and at most ten field words per Action), or up to two
Sapling calls per spend and one per output. Count the full success shape
also for residual requests: omitting SpendAuth can only reduce it. -/
def replyCapacity (request : Json) : Nat :=
  let bundle := field request "bundle"
  let spends := arraySize bundle "spends"
  let outputs := arraySize bundle "outputs"
  let actions := arraySize bundle "actions"
  let proof := ((field bundle "proof").getStr?.toOption.getD "").utf8ByteSize
  extent request + 4096 + proof + 4096 * (spends + outputs) + 2048 * actions

private def command (limits : Limits) (native : String) (out : Nat)
    (input output : System.FilePath) : Array String :=
  #["-I", "-S", "-B", "tools/nu8_transport_exchange.py", "--spool",
    toString limits.deadlineMs, toString out, toString limits.stderrBytes,
    input.toString, output.toString, native]

def processCapacity (limits : Limits) (input : String) : Nat :=
  bounded limits.outputBytes (match Json.parse input with
      | .ok q => replyCapacity q
      | .error _ => input.utf8ByteSize + 4096)

private def processRecord (limits : Limits) (native input : String) (need : Nat) : IO Packet := do
  try
    unless permits limits.requestBytes input.utf8ByteSize do return .error "limit"
    IO.FS.withTempFile fun file path => IO.FS.withTempFile fun _ output => do
      file.putStr input
      file.flush
      match ← supervise (command limits native need path output) with
      | .error e => return .error e
      | .ok () => return .ok (← IO.FS.readFile output)
  catch _ => return .error "operational"

/-- One independently sized physical reply. Guard both native bytes (before
the file write) and the UTF-8 bytes observed by Lean (after file decoding). -/
def process (limits : Limits) (native input : String) : IO Packet := do
  let bound := processCapacity limits input
  let out ← processRecord limits native input bound
  return out.bind fun s => if s.utf8ByteSize ≤ bound then .ok s else .error "limit"

theorem process_bound {limits native input s r t} (ran : process limits native input s = .ok r t) :
    r.toOption.elim 0 String.utf8ByteSize ≤ processCapacity limits input := by
  change EST.bind (processRecord limits native input _) _ s = _ at ran
  cases h : processRecord limits native input (processCapacity limits input) s with
  | error => simp [EST.bind,h] at ran
  | ok packet w =>
    simp only [EST.bind,h] at ran
    cases packet with
    | error => cases ran; exact Nat.zero_le _
    | ok text =>
      change EST.Out.ok (if text.utf8ByteSize ≤ processCapacity limits input then
        (Except.ok text : Packet) else Except.error "limit") w = _ at ran
      split at ran
      · cases ran; assumption
      · cases ran; exact Nat.zero_le _

structure Frames where
  result : Except String (List Json)
  rows : List Json

/-- One complete byte stream, one cardinality check, then line/echo checks
in source order. The diagnostic rows are recorded even on framing failure. -/
def frames (jobs : List Json) : Packet → Frames
  | .error e => ⟨.error e, []⟩
  | .ok stdout =>
    if jobs.isEmpty then ⟨.ok [], []⟩ else
    let lines := stdout.splitOn "\n"
    let replies := (jobs.zip lines).map fun (job, line) => (job, line, (Json.parse line).toOption.getD (.str line))
    let check : Except String (List Json) := do
      if lines.getLast? != some "" || lines.length != jobs.length + 1 then throw "cardinality"
      for (job,line,reply) in replies do
        if line != reply.compress then throw "malformed"
        if (← reply.getObjVal? "request") != job then throw "foreign"
      return replies.map (·.2.2)
    ⟨check, replies.map fun (request, _, reply) => Json.mkObj [("request",request),("response",reply)]⟩

/-- Authorization records are collected separately; this retention policy
only concerns the optional wire rendering. Its final row says how much was
omitted and is never sent to or interpreted as a provider response. -/
structure Diagnostics where
  rows : List Json := []
  retained : Nat := 0
  omitted : Nat := 0

def Diagnostics.push (keep : Diagnostics) (request reply : Json) (bytes : Nat) : Diagnostics :=
  let n := keep.retained + extent request + bytes + 32
  if keep.omitted != 0 || n > 8 * 1024 * 1024 then
    {keep with omitted := keep.omitted + 1}
  else
    ⟨Json.mkObj [("request",request),("response",reply)] :: keep.rows,n,0⟩

def Diagnostics.append (keep : Diagnostics) (j : Json) : Diagnostics :=
  if keep.omitted != 0 then {keep with omitted := keep.omitted + 1}
  else
    let n := keep.retained + extent j
    if n > 8 * 1024 * 1024 then {keep with omitted := 1}
    else ⟨j :: keep.rows,n,0⟩

def Diagnostics.result (keep : Diagnostics) : List Json :=
  let tail := if keep.omitted == 0 then [] else [Json.mkObj [("omitted",toJson keep.omitted)]]
  keep.rows.reverse ++ tail

private structure PendingFrames where
  jobs : List Json
  partialLine : String := ""
  replies : List Json := []
  firstError : Option String := none
  keep : Diagnostics := {}

/-- Consume one byte slice. The new logical record is built only when a LF
was reached; the unfinished suffix carries across slice boundaries.
Malformed/foreign replies cannot hide a later cardinality failure. -/
private def ingestPart (part : String) (s : PendingFrames) : PendingFrames :=
  let rec go (s : PendingFrames) : List String → PendingFrames
    | [] => s
    | chunk :: chunks =>
      if chunks.isEmpty && chunk.isEmpty then s
      else match s.jobs with
      | [] => {s with firstError := some "cardinality"}
      | request :: jobs =>
        let size := s.partialLine.utf8ByteSize + chunk.utf8ByteSize + 1
        if size > replyCapacity request then {s with firstError := some "limit"}
        else
          let text := if s.partialLine.isEmpty then chunk else s.partialLine ++ chunk
          if chunks.isEmpty then {s with partialLine := text}
          else
            let j := (Json.parse text).toOption.getD (.str text)
            let keep := s.keep.push request j size
            let firstError := s.firstError.orElse fun _ =>
              if text != j.compress then some "malformed"
              else match j.getObjVal? "request" with
                | .error e => some e
                | .ok q => if q != request then some "foreign" else none
            let replies := if firstError.isNone then j :: s.replies else s.replies
            go ⟨jobs,"",replies,firstError,keep⟩ chunks
  if s.firstError == some "limit" then s else go s (part.splitOn "\n")

/-- The parallel controller keeps independently sized returned slices.
Only the unfinished logical record, never the entire stdout, is reassembled. -/
def framesParts (jobs : List Json) : Except String (List String) → Frames
  | .error e => ⟨.error e,[]⟩
  | .ok parts =>
    let s := parts.foldl (fun s part => ingestPart part s) {jobs}
    let result :=
      if s.firstError == some "limit" then .error "limit"
      else if !s.jobs.isEmpty || !s.partialLine.isEmpty then .error "cardinality"
      else if let some e := s.firstError then .error e
      else if s.replies.length == jobs.length then .ok s.replies.reverse else .error "cardinality"
    ⟨result,s.keep.result⟩

theorem framesParts_length {jobs parts packets} (h : (framesParts jobs parts).result = .ok packets) :
    packets.length = jobs.length := by
  cases parts with
  | error => cases h
  | ok raw =>
    unfold framesParts at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i same
      cases h
      simpa using same
    · cases h

inductive Refusal
  | limit | capability | timeout | cancelled | retirement | malformed
  | cardinality | foreign | association | unsupported | provider
  deriving DecidableEq

def Refusal.detail : Refusal → String
  | .limit => "limit" | .capability => "capability" | .timeout => "timeout"
  | .cancelled => "cancelled" | .retirement => "retirement" | .malformed => "malformed"
  | .cardinality => "cardinality" | .foreign => "foreign" | .association => "association"
  | .unsupported => "unsupported" | .provider => "provider"

def Refusal.ofDetail : String → Refusal
  | "limit" => .limit | "capability" => .capability | "timeout" => .timeout
  | "cancelled" => .cancelled | "retirement" => .retirement | "malformed" => .malformed
  | "cardinality" => .cardinality | "foreign" => .foreign | "association" => .association
  | "unsupported" => .unsupported | _ => .provider

theorem Refusal.notInvalid (reason : Refusal) : reason.detail ≠ "invalid" := by
  cases reason <;> decide

structure Reading where
  cursor : Cursor
  water : Water
  bad : Option Refusal := none
  keep : Diagnostics := {}

def writeDiagnostics (trace : IO.Ref (List Json)) (keep : Diagnostics) : IO Unit :=
  let rows := keep.result
  if rows.isEmpty then pure () else trace.set rows

def finishRead (trace : IO.Ref (List Json)) (s : Reading) : IO (Except Refusal Unit) := do
  writeDiagnostics trace s.keep
  if ← s.cursor.atEnd then
    match s.bad with
    | none => return .ok ()
    | some e => return .error e
  else return .error .cardinality

def readOne (limits : Limits) (project : α → Except String Json)
    (trace : IO.Ref (List Json)) (watch : Water → IO Unit) (source : α) (s : Reading) :
    IO (Except Refusal (Reading × Option Json)) := do
  let .ok request := project source | return .error .provider
  let (frame,next) ← s.cursor.next (bounded limits.outputBytes (replyCapacity request))
  match frame with
  | .error e => trace.set s.keep.result; return .error (Refusal.ofDetail e)
  | .ok none => trace.set s.keep.result; return .error .cardinality
  | .ok (some frame) =>
    let text := frame.text
    let n := text.utf8ByteSize + 1
    let water := {s.water with
      responseBytes := s.water.responseBytes + n
      responsePeak := max s.water.responsePeak n}
    watch water
    let reply := (Json.parse text).toOption.getD (.str text)
    let keep := s.keep.push request reply n
    let s := {s with cursor := next, water, keep}
    if s.bad.isSome then return .ok (s,none)
    if text != reply.compress then return .ok ({s with bad := some .malformed},none)
    match reply.getObjVal? "request" with
    | .error _ => return .ok ({s with bad := some .malformed},none)
    | .ok echo =>
      if echo != request then return .ok ({s with bad := some .foreign},none)
      return .ok (s,some reply)

def pushDecoded (decode : Json → Except String β) (acc : Except String (List β)) :
    Option Json → Except String (List β)
  | none => acc
  | some j => acc.bind fun rows => (decode j).map (· :: rows)

/-- Tail-recursive join. `next` owns one frame; only the typed projection
moves to the next iteration. Framing always runs to the completion boundary,
even if an earlier typed decoder returned an error. -/
def readLoop (next : α → Reading → IO (Except Refusal (Reading × Option Json)))
    (finish : Reading → IO (Except Refusal Unit))
    (decode : Json → Except String β) :
    List α → Reading → Except String (List β) → IO (Except Refusal (Except String (List β)))
  | [], s, acc => do return (← finish s).map fun _ => acc.map List.reverse
  | x :: xs, s, acc => do
    match ← next x s with
    | .error e => return .error e
    | .ok (s,q) => readLoop next finish decode xs s (pushDecoded decode acc q)

def readBack (limits : Limits) (sources : List α) (project : α → Except String Json)
    (decode : Json → Except String β) (trace : IO.Ref (List Json)) (watch : Water → IO Unit)
    (cursor : Cursor) (water : Water) : IO (Except Refusal (Except String (List β))) :=
  readLoop (readOne limits project trace watch) (finishRead trace) decode sources {cursor,water} (.ok [])

def collectChecked (limits : Limits) (native : String) (sources : List α)
    (project : α → Except String Json) (decode : Json → Except String β)
    (trace : IO.Ref (List Json)) (watch : Water → IO Unit := fun _ => pure ()) :
    IO (Except Refusal (Except String (List β))) :=
  if sources.isEmpty then pure (.ok (.ok []))
  else tryCatch
    (IO.FS.withTempFile fun file input => IO.FS.withTempFile fun _ output => do
      match ← stage file sources project limits.requestBytes replyCapacity watch with
      | .error e => return .error (Refusal.ofDetail e)
      | .ok (stats,need) =>
        match ← supervise (command limits native (bounded limits.outputBytes need) input output) with
        | .error e => return .error (Refusal.ofDetail e)
        | .ok () =>
          readBack limits sources project decode trace watch (← Cursor.openFile output) stats)
    (fun _ => pure (.error .limit))

def mapDecoded (decode : Json → Except String β) :=
  fun (r : Except Refusal (Except String (List Json))) => r.map (·.bind (List.mapM decode))

def readFileWith (fill : IO.FS.Handle → IO (Except Refusal Unit))
    (limits : Limits) (sources : List α) (project : α → Except String Json)
    (decode : Json → Except String β) (trace : IO.Ref (List Json)) :
    IO (Except Refusal (Except String (List β))) :=
  IO.FS.withTempFile fun file path => do
    match ← fill file with
    | .error e => return .error e
    | .ok () =>
      let cursor ← Cursor.openFile path
      readBack limits sources project decode trace (fun _ => pure ()) cursor {}

private def decodedRev (decode : Json → Except String β) (acc : List Json) :
    Except String (List β) := (acc.reverse.mapM decode).map List.reverse

private theorem decodedRev_cons (decode : Json → Except String β) (acc : List Json) (j : Json) :
    decodedRev decode (j :: acc) = pushDecoded decode (decodedRev decode acc) (some j) := by
  simp only [decodedRev,List.reverse_cons,List.mapM_append,List.mapM_cons,List.mapM_nil,pushDecoded]
  cases acc.reverse.mapM decode <;> cases decode j <;>
    simp [bind,Except.bind,Except.map,pure,Except.pure]

private theorem io_assoc (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext s
  change EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
  cases h : x s <;> simp [EST.bind,h]

private theorem io_pure (a : α) (f : α → IO β) : ((pure a : IO α) >>= f) = f a := rfl

private theorem readLoop_map (next : α → Reading → IO (Except Refusal (Reading × Option Json)))
    (finish : Reading → IO (Except Refusal Unit)) (decode : Json → Except String β)
    (xs : List α) (s : Reading) (acc : List Json) :
    readLoop next finish decode xs s (decodedRev decode acc) =
      do return mapDecoded decode (← readLoop next finish Except.ok xs s (.ok acc)) := by
  induction xs generalizing s acc with
  | nil =>
    simp only [readLoop,io_assoc,io_pure]
    apply congrArg (fun f => finish s >>= f)
    funext r
    cases r with
    | error => rfl
    | ok u =>
      cases u
      simp only [mapDecoded,decodedRev,Except.map,Except.bind]
      cases acc.reverse.mapM decode <;> simp [Except.map]
  | cons x xs ih =>
    simp only [readLoop,io_assoc]
    apply congrArg (fun f => next x s >>= f)
    funext r
    cases r with
    | error => rfl
    | ok step =>
      obtain ⟨state,q⟩ := step
      cases q with
      | none => exact ih state acc
      | some j =>
        simpa only [decodedRev_cons,pushDecoded,Except.bind,Except.map] using ih state (j :: acc)

theorem readBack_map (limits : Limits) (sources : List α) (project : α → Except String Json)
    (decode : Json → Except String β) (trace : IO.Ref (List Json)) (watch : Water → IO Unit)
    (cursor : Cursor) (water : Water) :
    readBack limits sources project decode trace watch cursor water =
      (do return mapDecoded decode (← readBack limits sources project Except.ok trace watch cursor water)) := by
  exact readLoop_map _ _ _ sources {cursor,water} []

private theorem final_map (f : α → β) (action : IO α) (cleanup : IO Unit) :
    tryFinally (do return f (← action)) cleanup =
      (do return f (← tryFinally action cleanup)) := by
  funext s
  change EST.bind (tryFinally' (EST.bind action (EST.pure ∘ f)) (fun _ => cleanup))
      (EST.pure ∘ Prod.fst) s =
    EST.bind (EST.bind (tryFinally' action (fun _ => cleanup)) (EST.pure ∘ Prod.fst))
      (EST.pure ∘ f) s
  cases h : action s with
  | error e t => cases hc : cleanup t <;> simp [tryFinally',EST.bind,EST.pure,h,hc]
  | ok r t => cases hc : cleanup t <;> simp [tryFinally',EST.bind,EST.pure,h,hc]

private theorem temp_map (f : α → β) (action : IO.FS.Handle → System.FilePath → IO α) :
    IO.FS.withTempFile (fun h p => do return f (← action h p)) =
      (do return f (← IO.FS.withTempFile action)) := by
  simp only [IO.FS.withTempFile,io_assoc]
  apply congrArg (fun f => IO.FS.createTempFile >>= f)
  funext pair
  obtain ⟨h,p⟩ := pair
  exact final_map f (action h p) (IO.FS.removeFile p)

theorem readFileWith_map (fill : IO.FS.Handle → IO (Except Refusal Unit))
    (limits : Limits) (sources : List α) (project : α → Except String Json)
    (decode : Json → Except String β) (trace : IO.Ref (List Json)) :
    readFileWith fill limits sources project decode trace =
      (do return mapDecoded decode (← readFileWith fill limits sources project Except.ok trace)) := by
  unfold readFileWith
  rw [← temp_map]
  congr 1
  funext file path
  simp only [io_assoc]
  apply congrArg (fun f => fill file >>= f)
  funext opened
  cases opened with
  | error => rfl
  | ok u =>
    cases u
    simp only [io_assoc]
    apply congrArg (fun f => Cursor.openFile path >>= f)
    funext cursor
    exact readBack_map limits sources project decode trace _ cursor {}

private theorem catch_map (f : α → β) (action : IO α) (handler : IO.Error → IO α) :
    tryCatch (do return f (← action)) (fun e => do return f (← handler e)) =
      (do return f (← tryCatch action handler)) := by
  funext s
  change EST.tryCatch (EST.bind action (EST.pure ∘ f)) (fun e => EST.bind (handler e) (EST.pure ∘ f)) s =
    EST.bind (EST.tryCatch action handler) (EST.pure ∘ f) s
  cases h : action s <;> simp [EST.tryCatch,EST.bind,EST.pure,h]

/-- An IO refinement for the actual collector, not an assumption about the
worker output. Running a pure decoder inline is equivalent to collecting the
authenticated occurrence-ordered packet inventory and then using that
decoder; both sides have the same filesystem and observation effects. Only
the inline version is run by acceptance. -/
theorem collectChecked_map (limits : Limits) (native : String) (sources : List α)
    (project : α → Except String Json) (decode : Json → Except String β)
    (trace : IO.Ref (List Json)) (watch : Water → IO Unit) :
    collectChecked limits native sources project decode trace watch =
      (do return mapDecoded decode (← collectChecked limits native sources project Except.ok trace watch)) := by
  unfold collectChecked
  by_cases empty : sources.isEmpty = true
  · simp only [empty,↓reduceIte,io_pure]
    rfl
  · simp only [empty,Bool.false_eq_true,↓reduceIte]
    rw [← catch_map]
    congr 1
    rw [← temp_map]
    congr 1
    funext file input
    rw [← temp_map]
    congr 1
    funext reply output
    simp only [io_assoc]
    apply congrArg (fun f => stage file sources project limits.requestBytes replyCapacity watch >>= f)
    funext staged
    cases staged with
    | error => rfl
    | ok staged =>
      obtain ⟨stats,need⟩ := staged
      simp only [io_assoc]
      apply congrArg (fun f => supervise (command limits native (bounded limits.outputBytes need) input output) >>= f)
      funext openResult
      cases openResult with
      | error => rfl
      | ok u =>
        cases u
        simp only [io_assoc]
        apply congrArg (fun f => Cursor.openFile output >>= f)
        funext cursor
        exact readBack_map limits sources project decode trace watch cursor stats

private def Returns (action : IO α) (ok : α → Prop) : Prop :=
  ∀ s a t, action s = .ok a t → ok a

private theorem io_return {a : α} {ok : α → Prop} (good : ok a) : Returns (pure a : IO α) ok := by
  intro s r t eq
  cases eq
  exact good

private theorem io_then {action : IO α} {next : α → IO β} {ok : β → Prop}
    (good : ∀ a, Returns (next a) ok) : Returns (action >>= next) ok := by
  intro s r t eq
  change EST.bind action next s = _ at eq
  cases h : action s with
  | error => simp [EST.bind,h] at eq
  | ok a v => exact good a v r t (by simpa only [EST.bind,h] using eq)

private theorem io_finally {action : IO α} {cleanup : IO Unit} {ok : α → Prop}
    (good : Returns action ok) : Returns (tryFinally action cleanup) ok := by
  intro s a t h
  change EST.bind (tryFinally' action (fun _ => cleanup)) (EST.pure ∘ Prod.fst) s = _ at h
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at h
  cases ha : action s with
  | error e v => cases hc : cleanup v <;> simp only [ha,hc] at h <;> cases h
  | ok a' v =>
    cases hc : cleanup v <;> simp only [ha,hc] at h <;> cases h
    exact good s _ v ha

private theorem io_temp {action : IO.FS.Handle → System.FilePath → IO α} {ok : α → Prop}
    (good : ∀ h p, Returns (action h p) ok) : Returns (IO.FS.withTempFile action) ok := by
  unfold IO.FS.withTempFile
  exact io_then (fun ⟨h,p⟩ => io_finally (good h p))

private theorem io_catch {action : IO α} {handler : IO.Error → IO α} {ok : α → Prop}
    (first : Returns action ok) (rescue : ∀ e, Returns (handler e) ok) :
    Returns (tryCatch action handler) ok := by
  intro s a t h
  change EST.tryCatch action handler s = _ at h
  cases ha : action s with
  | error e v => exact rescue e v a t (by simpa only [EST.tryCatch,ha] using h)
  | ok val v => exact first s a t (by simpa only [EST.tryCatch,ha] using h)

def replyNeedOf (projected : Except String Json) : Nat :=
  projected.toOption.elim 0 replyCapacity

def retainedNeed (project : α → Except String Json) (sources : List α) : Nat :=
  (sources.map fun j => replyNeedOf (project j)).sum

def retainedExtent (rows : List Json) : Nat :=
  (rows.map fun j => j.compress.utf8ByteSize + 1).sum

private def Present (s : Reading) (bound : Nat) : Except Refusal (Reading × Option Json) → Prop
  | .error _ => True
  | .ok (t,j) => t.bad = none → s.bad = none ∧
      ∃ reply, j = some reply ∧ reply.compress.utf8ByteSize + 1 ≤ bound

private theorem readOne_present (limits : Limits) (project : α → Except String Json)
    (trace : IO.Ref (List Json)) (watch : Water → IO Unit) (source : α) (s : Reading) :
    Returns (readOne limits project trace watch source s) (Present s (replyNeedOf (project source))) := by
  unfold readOne
  split
  · rename_i projected request found
    apply io_then
    intro pair
    obtain ⟨record,cursor⟩ := pair
    cases record with
    | error => exact io_then (fun _ => io_return trivial)
    | ok row =>
      cases row with
      | none => exact io_then (fun _ => io_return trivial)
      | some row =>
        apply io_then
        intro _
        dsimp only
        split
        · rename_i h
          apply io_return
          intro good
          change s.bad.isSome = true at h
          rw [good] at h
          cases h
        · split
          · exact io_return (by simp [Present])
          · rename_i canonical
            split
            · exact io_return (by simp [Present])
            · split
              · exact io_return (by simp [Present])
              · apply io_return
                intro h
                refine ⟨h,_,rfl,?_⟩
                have eq : row.text = ((Json.parse row.text).toOption.getD (.str row.text)).compress := by
                  simpa using canonical
                rw [← eq, found]
                exact row.fits.trans (by
                  simp only [replyNeedOf,Except.toOption,Option.elim,bounded]
                  split
                  · exact Nat.le_refl _
                  · exact Nat.min_le_right ..)
  · exact io_return trivial

private theorem finish_good (trace : IO.Ref (List Json)) (s : Reading) :
    Returns (finishRead trace s) (fun result => result = .ok () → s.bad = none) := by
  unfold finishRead
  refine io_then (action := writeDiagnostics trace s.keep) ?_
  intro _
  refine io_then (action := s.cursor.atEnd) ?_
  intro endOf
  cases endOf with
  | false => exact io_return (by simp)
  | true =>
    cases h : s.bad with
    | none => exact io_return (fun _ => rfl)
    | some e => exact io_return (by simp)

def CompleteRows (n : Nat) : Except Refusal (Except String (List Json)) → Prop
  | .error _ => True
  | .ok (.error _) => False
  | .ok (.ok packets) => packets.length = n

def CoveredExtent (n : Nat) : Except Refusal (Except String (List Json)) → Prop
  | .ok (.ok rows) => retainedExtent rows ≤ n
  | _ => True

private theorem readLoop_complete
    (project : α → Except String Json)
    (next : α → Reading → IO (Except Refusal (Reading × Option Json)))
    (finish : Reading → IO (Except Refusal Unit))
    (seen : ∀ x s, Returns (next x s) (Present s (replyNeedOf (project x))))
    (done : ∀ s, Returns (finish s) (fun result => result = .ok () → s.bad = none))
    (xs : List α) (s : Reading) (acc : List Json) :
    Returns (readLoop next finish Except.ok xs s (.ok acc))
      (fun result => CompleteRows (xs.length + acc.length) result ∧
        CoveredExtent (retainedNeed project xs + retainedExtent acc) result ∧
        (result.isOk → s.bad = none)) := by
  induction xs generalizing s acc with
  | nil =>
    intro world r after ran
    change EST.bind (finish s) _ world = _ at ran
    cases h : finish s world with
    | error => simp [EST.bind,h] at ran
    | ok k t =>
      simp only [EST.bind,h] at ran
      cases k with
      | error e => cases ran; exact ⟨trivial,trivial,fun h => nomatch h⟩
      | ok u =>
        cases u
        cases ran
        exact ⟨by simp [CompleteRows,Except.map],by
          simp [CoveredExtent,Except.map,retainedNeed,retainedExtent,List.map_reverse,List.sum_reverse],
          fun _ => done s world _ after h rfl⟩
  | cons x xs ih =>
    intro world r after ran
    change EST.bind (next x s) _ world = _ at ran
    cases h : next x s world with
    | error => simp [EST.bind,h] at ran
    | ok step t =>
      simp only [EST.bind,h] at ran
      cases step with
      | error e => cases ran; exact ⟨trivial,trivial,fun h => nomatch h⟩
      | ok step =>
        obtain ⟨state,q⟩ := step
        cases q with
        | none =>
          obtain ⟨found,fit,ok⟩ := ih state acc t r after ran
          cases r with
          | error => exact ⟨trivial,trivial,fun h => nomatch h⟩
          | ok k =>
            obtain ⟨_,_,no,_⟩ := seen x s world _ t h (ok rfl)
            cases no
        | some j =>
          obtain ⟨found,fit,ok⟩ := ih state (j :: acc) t r after ran
          refine ⟨by simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using found,
            ?_,fun good => (seen x s world _ t h (ok good)).1⟩
          cases r with
          | error => trivial
          | ok output =>
            cases output with
            | error => trivial
            | ok rows =>
              obtain ⟨_,_,tag,width⟩ := seen x s world _ t h (ok rfl)
              cases tag
              simp only [CoveredExtent,retainedNeed,retainedExtent,List.map_cons,List.sum_cons] at fit ⊢
              omega

theorem readBack_complete (limits : Limits) (sources : List α) (project : α → Except String Json)
    (trace : IO.Ref (List Json)) (watch : Water → IO Unit) (cursor : Cursor) (water : Water)
    {s r t} (returned : readBack limits sources project Except.ok trace watch cursor water s = .ok r t) :
    CompleteRows sources.length r ∧ CoveredExtent (retainedNeed project sources) r := by
  obtain ⟨count,fit,_⟩ := readLoop_complete project _ _ (readOne_present limits project trace watch)
    (finish_good trace) sources {cursor,water} [] s r t returned
  exact ⟨count,fit⟩

theorem readFileWith_identity (fill : IO.FS.Handle → IO (Except Refusal Unit))
    (limits : Limits) (sources : List α) (project : α → Except String Json)
    (trace : IO.Ref (List Json)) {s r t}
    (returned : readFileWith fill limits sources project Except.ok trace s = .ok r t) :
    (∃ e, r = .error e) ∨ ∃ packets, r = .ok (.ok packets) ∧ packets.length = sources.length ∧
      retainedExtent packets ≤ retainedNeed project sources := by
  suffices safe : Returns (readFileWith fill limits sources project Except.ok trace)
      (fun r => CompleteRows sources.length r ∧ CoveredExtent (retainedNeed project sources) r) by
    obtain ⟨count,fit⟩ := safe s r t returned
    cases r with
    | error e => exact .inl ⟨e,rfl⟩
    | ok inner => cases inner with
      | error => exact count.elim
      | ok packets => exact .inr ⟨packets,rfl,count,fit⟩
  unfold readFileWith
  apply io_temp
  intro file path
  apply io_then
  intro opened
  cases opened with
  | error => exact io_return ⟨trivial,trivial⟩
  | ok u =>
    cases u
    apply io_then
    intro cursor s r t returned
    exact readBack_complete limits sources project trace _ cursor {} returned

theorem collectChecked_complete (limits : Limits) (native : String) (sources : List α)
    (project : α → Except String Json) (trace : IO.Ref (List Json)) (watch : Water → IO Unit)
    {s r t} (returned : collectChecked limits native sources project Except.ok trace watch s = .ok r t) :
    CompleteRows sources.length r ∧ CoveredExtent (retainedNeed project sources) r := by
  suffices good : Returns (collectChecked limits native sources project Except.ok trace watch)
    (fun r => CompleteRows sources.length r ∧ CoveredExtent (retainedNeed project sources) r) from
    good s r t returned
  unfold collectChecked
  by_cases nil : sources.isEmpty = true
  · have h := List.isEmpty_iff.mp nil
    subst sources
    exact io_return ⟨rfl,Nat.zero_le _⟩
  · simp only [nil,Bool.false_eq_true,↓reduceIte]
    refine io_catch (ok := fun r => CompleteRows sources.length r ∧ CoveredExtent (retainedNeed project sources) r)
      ?_ (fun _ => io_return ⟨trivial,trivial⟩)
    apply io_temp
    intro file input
    apply io_temp
    intro _ output
    apply io_then
    intro staged
    cases staged with
    | error => exact io_return ⟨trivial,trivial⟩
    | ok staged =>
      obtain ⟨stats,need⟩ := staged
      apply io_then
      intro delivered
      cases delivered with
      | error => exact io_return ⟨trivial,trivial⟩
      | ok u =>
        cases u
        apply io_then
        intro cursor before a after ran
        obtain ⟨count,fit,_⟩ := readLoop_complete project _ _ (readOne_present limits project trace watch)
          (finish_good trace) sources {cursor,water := stats} [] before a after ran
        exact ⟨count,fit⟩

theorem collectChecked_identity {α : Type} {limits native} {sources : List α} {project}
    {trace : IO.Ref (List Json)} {watch s r t}
    (returned : collectChecked limits native sources project Except.ok trace watch s = .ok r t) :
    (∃ refusal, r = .error refusal) ∨ ∃ packets, r = .ok (.ok packets) ∧ packets.length = sources.length := by
  have shape := (collectChecked_complete limits native sources project trace watch returned).1
  cases r with
  | error e => exact .inl ⟨e,rfl⟩
  | ok r =>
    cases r with
    | error => exact shape.elim
    | ok ps => exact .inr ⟨ps,rfl,shape⟩

def collectWithTrace (limits : Limits) (native : String) (jobs : List Json) (trace : IO.Ref (List Json)) :
    IO (Except String (List Json)) := do
  match ← collectChecked limits native jobs Except.ok Except.ok trace with
  | .error e => return .error e.detail
  | .ok (.error _) => return .error "provider"
  | .ok (.ok rows) => return .ok rows

def collect (native : String) (jobs : List Json) : IO (Except String (List Json)) := do
  let trace ← IO.mkRef []
  collectWithTrace productionLimits native jobs trace

private def readWord (j : Json) : Except String Hash32 := do
  let some w := Hash32.ofWireBytes (← decodeHex j) | throw "word"
  return w

private def exactSize (j : Json) (n : Nat) : Except String Unit := do
  if (← j.getObj?).size != n then throw "object"

private def role (r : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Role := do
  let i ← r.getObjVal? "index"
  match ← (← r.getObjVal? "role").getStr? with
  | "spendProof" => return .spendProof (← i.getNat?)
  | "outputProof" => return .outputProof (← i.getNat?)
  | "spendSignature" => return .spendSignature (← i.getNat?)
  | "actionSignature" => return .actionSignature (← i.getNat?)
  | "aggregateProof" => if i.isNull then return .aggregateProof else throw "index"
  | "binding" => if i.isNull then return .binding else throw "index"
  | _ => throw "role"

private def args (j : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Arguments := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "proof" =>
    exactSize j 3
    let rows ← (← (← j.getObjVal? "instances").getArr?).toList.mapM fun row => do
      (← row.getArr?).toList.mapM readWord
    return .proof rows (← decodeHex (← j.getObjVal? "proof"))
  | "signature" =>
    exactSize j 4
    let msg ← decodeHex (← j.getObjVal? "message")
    if h : msg.size = 32 then
      return .signature (← readWord (← j.getObjVal? "key")) ⟨msg,h⟩ (← decodeHex (← j.getObjVal? "signature"))
    else throw "message"
  | _ => throw "kind"

private def receipt (j : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Receipt := do
  exactSize j 4
  return ⟨⟨← role j, ← args (← j.getObjVal? "args")⟩, ← (← j.getObjVal? "accepted").getBool?⟩

private def decodeFailure (j : Json) (failure : Json) : Except String α := do
  exactSize j 2
  let request ← j.getObjVal? "request"
  let category ← Zcash.Runtime.WireV7.AuthorizationWire.refusal request failure
  throw category

private def decodeCalls (payload : Json) : Except String Evidence := do
  return .mk (← readWord (← payload.getObjVal? "derived"))
    (← (← (← payload.getObjVal? "calls").getArr?).toList.mapM receipt)

def decodeEvidence (j : Json) : Except String Evidence := do
  if let .ok failure := j.getObjVal? "failure" then
    decodeFailure j failure
  else
    exactSize j 3
    decodeCalls j

/-- Kept separate from the complete decoder: a residual reply has no
per-Action receipt and cannot satisfy an ordinary verification request. -/
def decodeResidual (j : Json) : Except String Evidence := do
  if let .ok failure := j.getObjVal? "failure" then
    decodeFailure j failure
  else
    exactSize j 2
    let payload ← j.getObjVal? "residual"
    exactSize payload 2
    let e ← decodeCalls payload
    match e.receipts with
    | [proof,binding] =>
      if proof.call.role == .aggregateProof && binding.call.role == .binding then pure e
      else throw "residual roles"
    | _ => throw "residual cardinality"

def encode (limits : Limits) (p : Plan) : Except String (List Json) :=
  ((jobs p).mapM (requestJob limits p.prepared)).mapError
    fun e => if e == "unsupported" then "unsupported" else "provider"

def frameStatus (e : String) : String :=
  if e == "limit" || e == "timeout" || e == "capability" || e == "foreign" ||
    e == "cancelled" || e == "retirement" || e == "unsupported" || e == "operational" then e else "provider"

def decodeStatus (e : String) : String :=
  if e == "invalid" || e == "unsupported" || e == "operational" then e else "provider"

/-- Evidence becomes available only after every line has passed association.
Even successful decoding is not authorization. -/
def evidence (replies : Except String (List Json)) : Except String (List Evidence) := do
  let responses ← replies.mapError frameStatus
  (responses.mapM decodeEvidence).mapError decodeStatus

def requestFor (limits : Limits) (p : Plan) (j : Job) : Except String Json :=
  (requestJob limits p.prepared j).mapError fun e =>
    if e == "unsupported" then "unsupported" else "provider"

/-- Collect all old and V7 jobs in source order. -/
def runWithTrace (limits : Limits) (native : String) (p : Plan) (trace : IO.Ref (List Json)) :
    IO (Except String (List Evidence × List Json)) := do
  match ← collectChecked limits native (jobs p) (requestFor limits p) decodeEvidence trace with
  | .error e => return .error (frameStatus e.detail)
  | .ok (.error e) => return .error (decodeStatus e)
  | .ok (.ok es) => return .ok (es, ← trace.get)

def run (native : String) (p : Plan) : IO (Except String (List Evidence × List Json)) := do
  let trace ← IO.mkRef []
  runWithTrace productionLimits native p trace

end Zcash.Runtime.NU8MixedShieldedWire
