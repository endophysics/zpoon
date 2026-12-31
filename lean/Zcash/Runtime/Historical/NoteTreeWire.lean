module

public import Zcash.Types
public import Lean.Data.Json
import Init.Data.Nat.ToString
import Init.Data.String.Lemmas

public section

namespace Zcash.Runtime.Historical.NoteTree.Wire

open Lean Zcash.Types

def maxFrameBytes : Nat := 16 * 1024
def maxBatch : Nat := 16
def jobBound : Nat := 2 ^ 64
def wordBound : Nat := 2 ^ 32

abbrev Bytes (size : Nat) := { b : ByteArray // b.size = size }

inductive Pool where
  | shared | orchard | ironwood | sapling
  deriving DecidableEq

def Pool.label : Pool → String
  | .shared => "shared"
  | .orchard => "orchard"
  | .ironwood => "ironwood"
  | .sapling => "sapling"

def Pool.domain : Pool → String
  | .sapling => "Zcash_PH"
  | _ => "z.cash:Orchard-MerkleCRH"

inductive Phase where
  | empty | parent | append | next
  deriving DecidableEq

def Phase.label : Phase → String
  | .empty => "empty"
  | .parent => "parent"
  | .append => "append"
  | .next => "next"

/-- The two compression channels use the same envelope. The packed message
and nodes are the byte encodings supplied by the selected channel. -/
structure Query where
  job : Fin jobBound
  round : Fin wordBound
  candidate : Hash32
  parent : Hash32
  rawSha256 : Hash32
  pool : Pool
  phase : Phase
  position : Fin wordBound
  level : Fin 32
  left : Bytes 32
  right : Bytes 32
  message : Bytes 65

/-- Hash context strings use numeric big-endian hex; the encoded node and
message byte arrays below are emitted in their supplied wire order. -/
private def displayHash (hash : Hash32) : String :=
  go 64 hash.toNat ""
where
  go : Nat → Nat → String → String
    | 0, _, out => out
    | width + 1, n, out =>
      go width n (out.push ((n >>> (4 * width)) % 16).digitChar)

private def addByte (out : String) (byte : UInt8) : String :=
  (out.push (byte.toNat / 16).digitChar).push (byte.toNat % 16).digitChar

/-- Fixed width, lower-case hexadecimal, with no characters that need JSON
escaping. The same renderer supplies outgoing nodes and canonical replies. -/
def hex {size : Nat} (bytes : Bytes size) : String :=
  bytes.val.data.foldl addByte ""

private inductive Atom where
  | decimal (n : Nat)
  | ascii (s : String)

private def Atom.json : Atom → Json
  | .decimal n => toJson n
  | .ascii s => .str s

private def quote (text : String) : String := "\"" ++ text ++ "\""

private def Atom.render : Atom → String
  | .decimal n => n.repr
  | .ascii s => quote s

private def Query.fields (q : Query) : List (String × Atom) :=
  [("candidate", .ascii (displayHash q.candidate)), ("domain", .ascii q.pool.domain),
   ("job", .decimal q.job.val), ("left", .ascii (hex q.left)), ("level", .decimal q.level.val),
   ("message", .ascii (hex q.message)), ("parent", .ascii (displayHash q.parent)),
   ("phase", .ascii q.phase.label), ("pool", .ascii q.pool.label), ("position", .decimal q.position.val),
   ("rawSha256", .ascii (displayHash q.rawSha256)), ("right", .ascii (hex q.right)),
   ("round", .decimal q.round.val)]

private def fieldsJson (fields : List (String × Atom)) : Json :=
  Json.mkObj (fields.map fun (name, value) => (name, value.json))

/-- The same fields furnish the structured trace and the wire request. -/
def Query.json (q : Query) : Json := fieldsJson q.fields

private def separatedTail {α : Type} (emit : α → String) (out : String) : List α → String
  | [] => out
  | x :: xs => separatedTail emit (out ++ "," ++ emit x) xs

private def separated {α : Type} (emit : α → String) : List α → String
  | [] => ""
  | x :: xs => separatedTail emit (emit x) xs

private def renderFields (fields : List (String × Atom)) : String :=
  "{" ++ separated (fun (name, value) => quote name ++ ":" ++ value.render) fields ++ "}"

/-- Request member rendered by the backend, in the same lexical key order
as the original compact JSON protocol. -/
def Query.render (q : Query) : String := renderFields q.fields

/-- Format the fixed-size scalar strings once per dispatch. -/
def Query.encoded (q : Query) : String × Json :=
  let fields := q.fields
  (renderFields fields, fieldsJson fields)

@[simp] theorem Query.encoded_text (q : Query) : q.encoded.1 = q.render := by
  simp [encoded, render]

@[simp] theorem Query.encoded_json (q : Query) : q.encoded.2 = q.json := by
  simp [encoded, json]

def requestBody (queries : List Query) : String := "[" ++ separated Query.render queries ++ "]"
def requestLine (queries : List Query) : String := requestBody queries ++ "\n"

/-- Native success emits either `null` or exactly a 32-byte node. The RawValue
in the Rust reply borrows the corresponding member of the request array, not
an independently rendered interpretation of its fields. -/
abbrev Result := Option (Bytes 32)

def resultJson : Result → Json
  | none => .null
  | some node => .str (hex node)

def resultText : Result → String
  | none => "null"
  | some node => quote (hex node)

def replyObject (request result : Json) : Json :=
  Json.mkObj [("request", request), ("result", result)]

def replyRow (request : Query) (result : Json) : Json := replyObject request.json result

def replyPrefix (rendered : String) : String := "{\"request\":" ++ rendered ++ ",\"result\":"

def replyMember (row : Query × Result) : String :=
  replyPrefix row.1.render ++ resultText row.2 ++ "}"

def replyBody (rows : List (Query × Result)) : String := "[" ++ separated replyMember rows ++ "]"
def replyLine (rows : List (Query × Result)) : String := replyBody rows ++ "\n"

def lowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Recognize the native singleton envelope without reparsing its copied
request. The full textual comparison enforces the echo, delimiter placement
and absence of extra or duplicate keys before reusing the original object. -/
def canonicalResult (rendered body : String) : Option Json :=
  let header := "[" ++ replyPrefix rendered
  if body == header ++ "null}]" then some .null
  else
    let text := (body.drop (header.length + 1)).dropEnd 3 |>.copy
    if text.utf8ByteSize == 64 && text.all lowerHex && body == header ++ quote text ++ "}]" then
      some (.str text)
    else none

end Zcash.Runtime.Historical.NoteTree.Wire
