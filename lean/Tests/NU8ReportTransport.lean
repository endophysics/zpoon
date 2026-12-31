module

import Zcash.Runtime.NU8Report
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Runtime.NU8Report
meta import Zcash.Runtime.Historical.Frames
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.NU8ReportTransport
open Lean Zcash.Runtime NU8Report
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def require (condition : Bool) (reason : String) : IO Unit :=
  unless condition do throw (IO.userError reason)

private def readField [FromJson α] (j : Json) (name : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α name)

private def outcome : Outcome := ⟨7,[48,12,91],"published",3,true,some "publish"⟩

private def reconstruct (width : {n : Nat // 0 < n ∧ n ≤ payloadBytes}) (body : Document) : IO (Json × Extent) := do
  let raw ← IO.mkRef ByteArray.empty
  let lines ← IO.mkRef ((0,0,0) : Nat × Nat × Nat)
  let extent ← emit (fun line => do
    let j ← IO.ofExcept (Json.parse line)
    let (n,wire,peak) ← lines.get
    require ((← readField j "invocation") == outcome.invocation &&
      (← readField j "protocol") == protocol && j.compress ++ "\n" == line) "foreign/noncanonical report frame"
    let event : String ← readField j "event"
    match event with
    | "outcome" =>
      require (n == 0 && (← readField j "owner") == outcome.owner &&
        (← readField j "committed") && (← readField j "status") == outcome.status &&
        (← readField j "operation") == outcome.operation) "lost publication owner or operation"
    | "chunk" =>
      let b ← IO.ofExcept (j.getObjVal? "hex" >>= decodeHex)
      require (n != 0 && (← readField (α := Nat) j "offset") == (← raw.get).size &&
        b.size != 0 && b.size ≤ width.val) "invalid chunk interval"
      raw.modify (· ++ b)
    | "complete" =>
      let h : Json ← readField j "highWater"
      require ((← readField (α := Nat) j "bytes") == (← raw.get).size &&
        (← readField (α := Nat) h "outputFrameBytes") == peak &&
        (← readField (α := Nat) h "inputFrameBytes") == 61) "terminal extent differs from actual frames"
    | _ => throw (IO.userError "foreign report event")
    lines.set (n+1,wire+line.utf8ByteSize,if event == "complete" then peak else max peak line.utf8ByteSize))
    outcome 61 body width
  let (frames,bytes,_) ← lines.get
  require (frames == extent.frames && bytes == extent.wireBytes) "scheduler extent differs from emitted wire"
  let some text := String.fromUTF8? (← raw.get) | throw (IO.userError "split UTF-8 was not reconstructed")
  return (← IO.ofExcept (Json.parse text),extent)

private def checkChunks : IO Unit := do
  let text := String.join (List.replicate 44 "\"é\\水\n\t😀\u0001")
  let expected := Json.mkObj [("name",toJson text),("separate",toJson [2,3,5])]
  let body := object [("separate",value ([2,3,5] : List Nat)),("name",value text)]
  let (split,splitExtent) ← reconstruct ⟨1,by decide +kernel⟩ body
  let (wide,wideExtent) ← reconstruct ⟨127,by decide +kernel⟩ body
  require (split == expected && wide == expected && splitExtent.bytes == wideExtent.bytes &&
    splitExtent.frames > wideExtent.frames && splitExtent.highWater.outputPayloadBytes == 1 &&
    wideExtent.highWater.outputPayloadBytes == 127) "chunk-sensitive escaped or Unicode field"
  let reversed := (List.range 17).reverse
  let old ← collect (array fun out => chronologicalPrefix reversed 13 (out ∘ value))
  require (old == toJson ((reversed.take 13).reverse)) "chronological suffix has an omitted or reordered occurrence"

private def checkFailure : IO Unit := do
  let installed ← IO.mkRef (none : Option (List Nat))
  let runs ← IO.mkRef 0
  let seen ← IO.mkRef (#[] : Array String)
  let result ← (publishThenReport (do
    runs.modify (· + 1)
    installed.set (some outcome.owner)
    return outcome) fun selected => do
    discard <| emit (fun line => do
      let j ← IO.ofExcept (Json.parse line)
      let event : String ← readField j "event"
      seen.modify (·.push event)
      require ((← installed.get) == some outcome.owner) "report began before installation"
      if event == "chunk" then throw (IO.userError "output closed"))
      selected 0 (value "selected")).toBaseIO
  require (!result.isOk && (← seen.get) == #["outcome","chunk"] &&
    (← runs.get) == 1 && (← installed.get) == some outcome.owner) "partial report rolled back or retried"
  let (after,_) ← reconstruct ⟨11,by decide +kernel⟩ (value outcome.owner)
  require (after == toJson (← installed.get).get!) "healthy observation changed committed owner"

private def checkSpool : IO Unit := do
  withAttempts (optionalBytes := 90) fun spool => do
    let first := Json.mkObj [("generation",toJson (17 : Nat)),("status",toJson "ok"),("proofHint",toJson "short")]
    let second := Json.mkObj [("generation",toJson (18 : Nat)),("parent",toJson "same-site"),
      ("status",toJson "provider")]
    let long := String.join (List.replicate 128 "diagnostic\n")
    require (← spool.record ⟨first,[]⟩) "failed to retain first attempt"
    require (← spool.record ⟨second,[("proofHint",value long)]⟩) "optional truncation refused an attempt"
    let (body,diagnostics) ← spool.snapshot
    let attempts ← collect body
    let counts ← collect diagnostics
    let .ok #[a,b] := attempts.getArr? | throw (IO.userError "missing filtered attempt occurrence")
    require (a == first && (← readField (α := Nat) b "generation") == 18 &&
      (← readField (α := String) b "parent") == "same-site" &&
      (← readField (α := String) b "status") == "provider" &&
      (← readField (α := String) b "diagnosticsOmitted") == "limit" && !(b.getObjVal? "proofHint").isOk &&
      (← readField (α := Nat) counts "spoolBytes") == attempts.compress.utf8ByteSize - 2 &&
      (← readField (α := Nat) counts "retained") == 1 && (← readField (α := Nat) counts "dropped") == 1)
      "diagnostic cap discarded replay facts or misreported retention"

private def checkInput : IO Unit := do
  let buf ← IO.mkRef ({data := "overlong\n{}\nλ\nno LF".toUTF8} : IO.FS.Stream.Buffer)
  let reader ← Historical.Frames.Reader.ofStream (IO.FS.Stream.ofBuffer buf) 5
  require (!(← reader.readFrame).isOk && (← reader.lastFrameBytes.get) == 6) "oversized frame did not stop at limit"
  require ((← reader.readFrame).toOption == some (some "{}") && (← reader.lastFrameBytes.get) == 3)
    "oversized suffix consumed next command"
  require ((← reader.readFrame).toOption == some (some "λ") && (← reader.lastFrameBytes.get) == 3)
    "reader counted a character instead of its byte extent"
  require (!(← reader.readFrame).isOk && (← reader.lastFrameBytes.get) == 5) "truncated input looked complete"

public def run : IO Unit := do
  checkChunks
  checkFailure
  checkSpool
  checkInput

#eval run

end Tests.NU8ReportTransport
