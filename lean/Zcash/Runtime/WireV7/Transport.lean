module

public import Lean.Data.Json
public import Zcash.Encoding.Fields.CompositionSpec

public section

namespace Zcash.Runtime.WireV7.Transport
open Lean Zcash.Encoding.Fields

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def encodeHex (bytes : ByteArray) : String := Id.run do
  let mut text := ""
  for byte in bytes do
    text := (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))
  pure text

private def nibble (digit : UInt8) : Except String Nat :=
  let n := digit.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else .error "expected lowercase hex"

def decodeHex (json : Json) : Except String ByteArray := do
  let bytes := (← json.getStr?).toUTF8
  if bytes.size % 2 != 0 then throw "odd hex length"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size / 2] do
    let high ← nibble bytes[2 * i]!
    let low ← nibble bytes[2 * i + 1]!
    out := out.push (UInt8.ofNat (high * 16 + low))
  pure out

def dec (n : Nat) : Json := toJson (toString n)
def signed (n : Int) : Json := toJson (toString n)
def span (s : Span) : Json := toJson [dec s.start, dec s.stop]
def optional (f : α → Json) (x : Option α) : Json := x.elim Json.null f

def nat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  let some n := s.toNat? | throw "expected decimal natural"
  pure n

def fieldNat (j : Json) (name : String) : Except String Nat := j.getObjVal? name >>= nat

private def maxBatchBytes : Nat := 16 * 1024 * 1024

private def readBatch (stream : IO.FS.Stream) : Nat → ByteArray → IO ByteArray
  | 0, _ => throw (IO.userError "request batch exceeds observation limit")
  | fuel + 1, bytes => do
      let part ← stream.read (min 65_536 (maxBatchBytes + 1 - bytes.size)).toUSize
      if part.isEmpty then return bytes
      let total := bytes.fastAppend part
      if total.size > maxBatchBytes then throw (IO.userError "request batch exceeds observation limit")
      readBatch stream fuel total

def inputBatch : IO String := do
  let bytes ← readBatch (← IO.getStdin) (maxBatchBytes + 1) ByteArray.empty
  let some batch := String.fromUTF8? bytes | throw (IO.userError "non-UTF-8 request batch")
  return batch

def runBatch (evaluate : Json → Except String Json) : IO Unit := do
  let batch ← inputBatch
  let stdout ← IO.getStdout
  for line in batch.splitOn "\n" do
    if line.isEmpty then continue
    match Json.parse line >>= evaluate with
    | .ok result => stdout.putStr (result.compress ++ "\n"); stdout.flush
    | .error err => throw (IO.userError err)

end Zcash.Runtime.WireV7.Transport
