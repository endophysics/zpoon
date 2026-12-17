module

import Zcash.Validation.Historical.V1ProjectionProofs
meta import Zcash.Validation.Historical.V1ProjectionProofs

namespace Tests.WireV1Projection

open Zcash.Types Zcash.Validation.Historical
open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.V1Projection

-- Start and end are inside a larger source; the hash fixture only recognizes
-- the independently fixed transaction bytes, not the backing array or suffix.
private def transactionBytes : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 1, 0xf7, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    2, 0, 0xff, 0x78, 0x56, 0x34, 0x12]⟩

private def cursor : Cursor :=
  ⟨⟨#[0xa5]⟩ ++ transactionBytes ++ ⟨#[0x5a]⟩, 1, 22⟩

private def digest (bytes : ByteArray) : Hash32 :=
  if bytes = transactionBytes then BitVec.ofNat 256 42 else Hash32.zero

private def expected : Transaction where
  hash := BitVec.ofNat 256 42
  version := 1
  overwintered := false
  versionGroupId := 0
  expiryHeight := 0
  rawSize := 21
  lockTime := 0x12345678
  inputs := []
  outputs := [{ value := -9, scriptPubKey := ⟨#[0, 0xff]⟩ }]
  outputsBounded := by decide
  joinSplits := []
  saplingBalance := 0
  saplingSpends := []
  saplingCommitments := []

#guard match decode digest cursor with
  | .ok (tx, view) => tx == expected && view.span.start == 1 && view.span.stop == 22 &&
      view.outputs.head?.map (fun value => (value.scriptPubKey.start, value.scriptPubKey.stop)) == some (16, 18)
  | .error _ => false

#guard match check digest cursor expected with
  | .ok tx => tx == expected
  | .error _ => false

#guard [ { expected with hash := Hash32.zero }, { expected with rawSize := 22 },
    { expected with version := 2 }, { expected with overwintered := true },
    { expected with lockTime := 0x78563412 }, { expected with expiryHeight := 1 },
    { expected with consensusBranchId := some 1 }, { expected with authDigest := some Hash32.zero },
    { expected with saplingBalance := -1 },
    { expected with outputs := [{value := -9, scriptPubKey := ⟨#[0xff, 0]⟩}], outputsBounded := by decide } ].all fun native =>
  match check digest cursor native with
  | .error .nativeMismatch => true
  | _ => false

#guard match check digest { cursor with limit := 23 } expected with
  | .error (.wire (.malformed .trailingBytes)) => true
  | _ => false

end Tests.WireV1Projection
