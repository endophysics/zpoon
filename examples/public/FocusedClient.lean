module

import Zcash.Transaction.V1.SourceBytesProofs
import Zcash.Primitives.Blake2b256.Exec
meta import Zcash.Transaction.V1.SourceBytesProofs
meta import Zcash.Primitives.Blake2b256.Exec

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Primitives.Blake2b256

/-- Hashing a parsed transaction's re-encoding hashes precisely its consumed bytes,
not trailing bytes or a parsed-and-normalized replacement. -/
example (cursor next : Cursor) (view : V1.View)
    (parsed : V1.decodePrefix cursor = .ok (view, next)) (domain : Personalization) :
    (V1.encode view.materialize).map (hash domain) =
      some (hash domain (view.span.extract view.bytes)) :=
  congrArg (Option.map (hash domain)) (V1.encode_original_of_decodePrefix cursor view next parsed)

public def main : IO Unit := do
  -- A V1 transaction containing a negative output and its original script bytes.
  let raw : ByteArray := ⟨#[1, 0, 0, 0, 0, 1, 0xfe, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 2, 0, 0x51, 0x78, 0x56, 0x34, 0x12]⟩
  let withTrailing := raw.push 0xa5
  let (view, next) ← match V1.decodePrefix ⟨withTrailing, 0, withTrailing.size⟩ with
    | .ok result => pure result
    | .error _ => throw (IO.userError "V1 prefix rejected")
  let consumed := view.span.extract view.bytes
  unless next.position == raw.size && consumed == raw &&
      V1.encode view.materialize == some raw do
    throw (IO.userError "V1 transaction did not round-trip its exact prefix")
  unless (unpersonalized consumed).val != (unpersonalized withTrailing).val do
    throw (IO.userError "trailing byte did not change digest")
  IO.println "focused parser and original-byte hashing: ok"
