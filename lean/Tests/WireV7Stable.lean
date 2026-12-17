module

import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Validation.Historical.MixedBlockProjectionExec

namespace Tests.WireV7Stable

open Zcash.Transaction
open Zcash.Encoding.Fields

private def envelope (word : UInt32) (group : Option UInt32) : Envelope.Value :=
  ⟨⟨word⟩, group⟩

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError name)
  IO.println name

#eval check "selector-v1" (decide (Supported.bodyFormat (envelope 1 none) = some .v1))
#eval check "selector-v2" (decide (Supported.bodyFormat (envelope 2 none) = some .effectiveV2))
#eval check "selector-legacy-7" (decide (Supported.bodyFormat (envelope 7 none) = some .effectiveV2))
#eval check "selector-v3" (decide (Supported.bodyFormat (envelope 0x80000003 (some 0x03c48270)) = some .v3))
#eval check "selector-v4" (decide (Supported.bodyFormat (envelope 0x80000004 (some 0x892f2085)) = some .v4))
#eval check "selector-v5" (decide (Supported.bodyFormat (envelope 0x80000005 (some 0x26a7270a)) = some .v5))
#eval check "selector-v6" (decide (Supported.bodyFormat (envelope 0x80000006 (some 0xd884b698)) = some .v6))
#eval check "selector-v7-refused" (decide (Supported.bodyFormat (envelope 0x80000007 (some 0x8787a320)) = none))

private def v7 : ByteArray := ⟨#[7, 0, 0, 128, 32, 163, 135, 135, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def cursor (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
private def selected (bytes : ByteArray) : Option Nat :=
  match Supported.decodeExact (cursor bytes) with
  | .ok (.legacy (.v1 _)) => some 1
  | .ok (.legacy (.effectiveV2 _)) => some 2
  | .ok (.v3 _) => some 3
  | .ok (.v4 _) => some 4
  | .ok (.v5 _) => some 5
  | .ok (.v6 _) => some 6
  | _ => none

#eval check "decode-v1" <| selected ⟨#[1,0,0,0, 0,0, 0,0,0,0]⟩ == some 1
#eval check "decode-v2" <| selected ⟨#[2,0,0,0, 0,0, 0,0,0,0, 0]⟩ == some 2
#eval check "decode-legacy-7" <| selected ⟨#[7,0,0,0, 0,0, 0,0,0,0, 0]⟩ == some 2
#eval check "decode-v3" <| selected ⟨#[3,0,0,128, 112,130,196,3, 0,0, 0,0,0,0, 0,0,0,0, 0]⟩ == some 3
#eval check "decode-v4" <| selected ⟨#[4,0,0,128, 133,32,47,137, 0,0, 0,0,0,0, 0,0,0,0,
                   0,0,0,0,0,0,0,0, 0,0,0]⟩ == some 4
#eval check "decode-v5" <| selected ⟨#[5,0,0,128, 10,39,167,38, 180,208,214,194,
                   0,0,0,0, 0,0,0,0, 0,0,0,0,0]⟩ == some 5
#eval check "decode-v6" <| selected ⟨#[6,0,0,128, 152,182,132,216, 227,23,70,55,
                   0,0,0,0, 0,0,0,0, 0,0,0,0,0,0]⟩ == some 6

#eval check "decode-v7-refused" <| match Supported.decodePrefix (cursor v7) with
  | .error (.unsupported value) => decide (value = envelope 0x80000007 (some 0x8787a320))
  | _ => false

-- A complete header, one transaction and a complete minimal V7 envelope reach
-- the real block planning route, where selection must fail before projection.
private def block : ByteArray :=
  (ByteArray.mk (Array.replicate 140 0)).append (ByteArray.mk #[0, 1]) |>.append v7

#eval check "computed-plan-v7-refused" <| match Zcash.Validation.Historical.MixedBlockProjection.planExact (cursor block) with
  | .error (.wire (.transaction 0 (.unsupported value))) =>
      decide (value = envelope 0x80000007 (some 0x8787a320))
  | _ => false

end Tests.WireV7Stable
