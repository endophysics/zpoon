import Lean.Data.Json
import Zcash.Transaction.V7.Envelope.Exec
import Zcash.Transaction.V7.Envelope.Layout
import Zcash.Transaction.V7.Envelope.Payload
import Zcash.Transaction.V7.Envelope.Writer

namespace Zcash.Runtime.WireV7

open Lean Zcash.Encoding.Fields Zcash.Transaction.V7.Envelope
private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def encodeHex (bytes : ByteArray) : String := Id.run do
  let mut text := ""
  for byte in bytes do
    text := (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))
  pure text

private def nibble (digit : UInt8) : Except String Nat :=
  let n := digit.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else .error "expected lowercase hex"

private def decodeHex (json : Json) : Except String ByteArray := do
  let bytes := (← json.getStr?).toUTF8
  if bytes.size % 2 != 0 then throw "odd hex length"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size / 2] do
    let high ← nibble bytes[2 * i]!
    let low ← nibble bytes[2 * i + 1]!
    out := out.push (UInt8.ofNat (high * 16 + low))
  pure out

private def dec (n : Nat) : Json := toJson (toString n)
private def signed (n : Int) : Json := toJson (toString n)
private def span (s : Span) : Json := toJson [dec s.start, dec s.stop]
private def optional (f : α → Json) (x : Option α) : Json := x.elim Json.null f

private def nat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  let some n := s.toNat? | throw "expected decimal natural"
  pure n

private def integer (j : Json) : Except String Int := do
  let s ← j.getStr?
  let some n := s.toInt? | throw "expected decimal integer"
  pure n

private def fieldNat (j : Json) (name : String) : Except String Nat :=
  j.getObjVal? name >>= nat

private def parseDelta (j : Json) : Except String (Entry Int) := do
  let a ← j.getArr?
  match a.toList with
  | [t, v, b] => return ⟨⟨← nat t, ← nat v⟩, ← integer b⟩
  | _ => throw "expected delta triple"

private def parseBundle (j : Json) : Except String (Entry ByteArray) := do
  let a ← j.getArr?
  match a.toList with
  | [t, v, b] => return ⟨⟨← nat t, ← nat v⟩, ← decodeHex b⟩
  | _ => throw "expected bundle triple"

private def parseValue (j : Json) : Except String Value := do
  let h ← (← j.getObjVal? "header").getArr?
  let header ← match h.toList with
    | [w, g, b, e] => pure (Header.mk (← nat w) (← nat g) (← nat b) (← nat e))
    | _ => throw "expected four header words"
  let ds ← (← j.getObjVal? "deltas").getArr?
  let es ← (← j.getObjVal? "effects").getArr?
  let as_ ← (← j.getObjVal? "auths").getArr?
  return ⟨header, ← ds.toList.mapM parseDelta, ← es.toList.mapM parseBundle,
    ← as_.toList.mapM parseBundle⟩

private def valueJson (v : Value) : Json := Json.mkObj [
  ("header", toJson [dec v.header.word, dec v.header.group, dec v.header.branch, dec v.header.expiry]),
  ("deltas", toJson (v.deltas.map fun e => toJson [dec e.key.typeId, dec e.key.variant, signed e.body])),
  ("effects", toJson (v.effects.map fun e => toJson [dec e.key.typeId, dec e.key.variant, toJson (encodeHex e.body)])),
  ("auths", toJson (v.auths.map fun e => toJson [dec e.key.typeId, dec e.key.variant, toJson (encodeHex e.body)]))]

private def scope (v : View) (l : Located Span) : Json :=
  let exact : Cursor → Except DecodeError (Unit × Cursor) := fun c => do
    let (_, next) ← readBytes c.remaining c
    pure ((), next)
  let under : Cursor → Except DecodeError (Unit × Cursor) := fun c => .ok ((), c)
  let over : Cursor → Except DecodeError (Unit × Cursor) := fun c => do
    let (_, next) ← readLE (c.remaining + 1) c
    pure ((), next)
  let wrongSource : Cursor → Except DecodeError (Unit × Cursor) := fun c =>
    .ok ((), {c with bytes := ByteArray.empty, position := c.limit})
  let wrongLimit : Cursor → Except DecodeError (Unit × Cursor) := fun c =>
    .ok ((), {c with position := c.limit, limit := c.limit + 1})
  let c := payloadCursor v l
  Json.mkObj [("start", dec c.position), ("limit", dec c.limit),
    ("exact", toJson (runPayload v l exact).isOk), ("under", toJson (runPayload v l under).isOk),
    ("over", toJson (runPayload v l over).isOk),
    ("wrongSource", toJson (runPayload v l wrongSource).isOk),
    ("wrongLimit", toJson (runPayload v l wrongLimit).isOk)]

private def deltaRecord (i : Nat) (l : Located Int) : Json := Json.mkObj [
  ("ordinal", dec i), ("span", span ⟨l.start, l.valueSpan.stop⟩),
  ("typeSpan", span l.typeSpan), ("variantSpan", span l.variantSpan), ("valueSpan", span l.valueSpan)]

private def bundleRecord (v : View) (i : Nat) (l : Located Span) : Json := Json.mkObj [
  ("ordinal", dec i), ("span", span ⟨l.start, l.item.body.stop⟩),
  ("typeSpan", span l.typeSpan), ("variantSpan", span l.variantSpan),
  ("lengthSpan", span l.lengthSpan), ("payloadSpan", span l.item.body),
  ("length", dec (l.item.body.stop - l.item.body.start)), ("scope", scope v l)]

private def mapJson (v : View) (r : Role) (name : String) (rows : List Json) : Json := Json.mkObj [
  ("role", toJson name), ("span", span (v.mapSpan r)),
  ("countSpan", span (v.countSpan r)), ("records", toJson rows)]

private def joinJson (v : View) (t : Nat) : Json :=
  let j := v.join t
  Json.mkObj [("typeId", dec t), ("variant", optional dec j.variant),
    ("delta", optional (dec ∘ Prod.fst) j.delta),
    ("effect", optional (dec ∘ Prod.fst) j.effect),
    ("auth", optional (dec ∘ Prod.fst) j.auth), ("deltaValue", signed j.deltaValue)]

private def common (op : String) (budget : Json) : List (String × Json) := [
  ("source", toJson "fe4349d6a619e05226c261a9b2517c86a5fe18bf"),
  ("zip", toJson "4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf"),
  ("op", toJson op), ("budget", budget)]

private def success (v : View) (queries : List Nat) : List (String × Json) :=
  let value := v.materialize
  [("value", valueJson value), ("intrinsic", toJson (decide v.header.Intrinsic)),
   ("headerSpans", toJson (v.headerSpans.map span)),
   ("maps", toJson [mapJson v .delta "delta" (v.deltas.zipIdx.map fun (l, i) => deltaRecord i l),
     mapJson v .effect "effect" (v.effects.zipIdx.map fun (l, i) => bundleRecord v i l),
     mapJson v .auth "auth" (v.auths.zipIdx.map fun (l, i) => bundleRecord v i l)]),
   ("stop", dec v.stop), ("effectEnd", dec v.effectEnd),
   ("joins", toJson (queries.map (joinJson v))),
   ("reconstructed", match encode value with
     | .ok bytes => toJson (encodeHex bytes)
     | .error _ => Json.null)]

private def evaluate (j : Json) : Except String Json := do
  let op ← (← j.getObjVal? "op").getStr?
  let b ← j.getObjVal? "budget"
  let base := common op b
  if op == "write" then
    let value ← j.getObjVal? "value"
    let leading ← decodeHex (← j.getObjVal? "leading")
    let cap ← fieldNat b "output"
    let result := match parseValue value with
      | .ok v => encodeWithBudget cap leading v
      | .error _ => .error DecodeError.nonCanonical
    return Json.mkObj (base ++ match result with
      | .ok bytes => [("encoded", toJson (encodeHex bytes))]
      | .error e => [("error", toJson (if e == .resourceRefused then "resourceRefused" else "nonCanonical")),
        ("position", Json.null)])
  else
    unless ["prefix", "exact", "checked"].contains op do throw "unknown operation"
    let bytes ← decodeHex (← j.getObjVal? "bytes")
    let start ← fieldNat j "start"
    let limit ← fieldNat j "limit"
    let budget : Budget := ⟨← fieldNat b "perMap", ← fieldNat b "entries",
      ← fieldNat b "payload", ← fieldNat b "totalPayload"⟩
    let queries ← (← j.getObjVal? "queries").getArr?
    let queries ← queries.toList.mapM nat
    let c : Cursor := ⟨bytes, start, limit⟩
    let result := if op == "prefix" then decodePrefixWithBudget budget c
      else if op == "exact" then decodeExactWithBudget budget c
      else decodeCheckedWithBudget budget c
    let fields := [("start", dec start), ("limit", dec limit)]
    return Json.mkObj (base ++ fields ++ match result with
      | .ok (v, _) => success v queries
      | .error e => [("error", toJson e.reason), ("position", dec e.position)])

private def maxBatchBytes : Nat := 16 * 1024 * 1024

private def readBatch (stream : IO.FS.Stream) : Nat → ByteArray → IO ByteArray
  | 0, _ => throw (IO.userError "request batch exceeds observation limit")
  | fuel + 1, bytes => do
      let part ← stream.read (min 65_536 (maxBatchBytes + 1 - bytes.size)).toUSize
      if part.isEmpty then return bytes
      let total := bytes.fastAppend part
      if total.size > maxBatchBytes then throw (IO.userError "request batch exceeds observation limit")
      readBatch stream fuel total

def run : IO Unit := do
  let bytes ← readBatch (← IO.getStdin) (maxBatchBytes + 1) ByteArray.empty
  let some batch := String.fromUTF8? bytes | throw (IO.userError "non-UTF-8 request batch")
  let stdout ← IO.getStdout
  for line in batch.splitOn "\n" do
    if line.isEmpty then continue
    match Json.parse line >>= evaluate with
    | .ok result => stdout.putStr (result.compress ++ "\n"); stdout.flush
    | .error err => throw (IO.userError err)

end Zcash.Runtime.WireV7

def main : IO Unit := Zcash.Runtime.WireV7.run
