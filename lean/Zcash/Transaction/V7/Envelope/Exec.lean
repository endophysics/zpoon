module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Transaction.V7.Envelope.Maps

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

inductive Cause where
  | field (cause : DecodeError)
  | unsupported
  | intrinsic
  deriving DecidableEq, Repr

/-- Absolute field start for individual errors; the check point for whole-map
and trailing-data errors. Never a consensus rejection. -/
structure Error where
  cause : Cause
  position : Nat
  deriving DecidableEq, Repr

def Error.reason (e : Error) : String :=
  match e.cause with
  | .field .truncated => "truncated"
  | .field .nonCanonical => "nonCanonical"
  | .field .outOfRange => "outOfRange"
  | .field .invalidCursor => "invalidCursor"
  | .field .trailingBytes => "trailingBytes"
  | .field .resourceRefused => "resourceRefused"
  | .unsupported => "unsupported"
  | .intrinsic => "intrinsic"

def fieldError (c : Cursor) (err : DecodeError) : Error := ⟨.field err, c.position⟩

def readHeader (c : Cursor) : Except Error (Header × Cursor) := do
  let (w, a) ← (readLE 4 c).mapError (fieldError c)
  let (g, b) ← (readLE 4 a).mapError (fieldError a)
  if w = 0x80000007 ∧ g = 0x8787a320 then
    let (branch, d) ← (readLE 4 b).mapError (fieldError b)
    let (expiry, n) ← (readLE 4 d).mapError (fieldError d)
    return (⟨w, g, branch, expiry⟩, n)
  else .error ⟨.unsupported, c.position⟩

def readRecord {α} (readBody : Cursor → Except Error (α × Cursor)) (c : Cursor) :
    Except Error (Located α × Cursor) := do
  let (t, a) ← (readCompactSize64 c).mapError (fieldError c)
  let (variant, b) ← (readCompactSize64 a).mapError (fieldError a)
  let (body, n) ← readBody b
  return (⟨c.position, ⟨⟨t, variant⟩, body⟩⟩, n)

def readDelta := readRecord (fun c => (readI64 c).mapError (fieldError c))

def readPayload (c : Cursor) : Except Error (Span × Cursor) := do
  let (len, a) ← (readCompactSize64 c).mapError (fieldError c)
  (readBytes len a).mapError (fieldError a)

def readBundle := readRecord readPayload

def readMap {α} (width cap : Nat) (reader : Cursor → Except Error (α × Cursor))
    (c : Cursor) : Except Error (List α × Cursor) := do
  let (count, a) ← (readCompactSize64 c).mapError (fieldError c)
  readCountedBody width cap count reader (fun _ err => err) (fieldError c) a

/-- Only spans are retained while framing. Check payload costs before any body
copy, then universal map rules, then (at the exact endpoint) trailing bytes. -/
def decodePrefixWithBudget (budget : Budget) (c : Cursor) : Except Error (View × Cursor) := do
  let (header, h) ← readHeader c
  let (ds, d) ← readMap 10 (budget.cap 0) readDelta h
  let (es, e) ← readMap 3 (budget.cap ds.length) readBundle d
  let (auth, n) ← readMap 3 (budget.cap (ds.length + es.length)) readBundle e
  let v : View := ⟨c, header, ds, d.position, es, e.position, auth, n.position⟩
  if budget.Payloads v then
    if (∀ l ∈ ds, l.item.body ≠ 0) ∧ checkMaps (keys ds) (keys es) (keys auth) = true then
      .ok (v, n)
    else .error (fieldError n .nonCanonical)
  else .error (fieldError n .resourceRefused)

def decodeExactWithBudget (budget : Budget) (c : Cursor) : Except Error (View × Cursor) := do
  let (v, n) ← decodePrefixWithBudget budget c
  if n.position = c.limit then .ok (v, n) else .error (fieldError n .trailingBytes)

/-- The extra intrinsic check is separate from raw framing and from any
height-, coinbase- or deployment-dependent condition. -/
def decodeCheckedWithBudget (budget : Budget) (c : Cursor) : Except Error (View × Cursor) := do
  let (v, n) ← decodeExactWithBudget budget c
  if v.header.Intrinsic then .ok (v, n) else .error ⟨.intrinsic, c.position⟩

def decodePrefix (c : Cursor) := decodePrefixWithBudget (.forCursor c) c
def decodeExact (c : Cursor) := decodeExactWithBudget (.forCursor c) c
def decodeChecked (c : Cursor) := decodeCheckedWithBudget (.forCursor c) c

end Zcash.Transaction.V7.Envelope
