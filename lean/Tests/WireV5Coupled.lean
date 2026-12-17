module

import Zcash.Transaction.V5.Exec
import Zcash.Validation.Historical.V5ProjectionSpec
meta import Zcash.Transaction.V5.Exec
meta import Zcash.Validation.Historical.V5ProjectionSpec

namespace Tests.WireV5Coupled

open Zcash.Encoding.Fields Zcash.Transaction.V5

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

-- Header/group, NU5 branch, then distinct lock and expiry words; no writer is used.
private def common : ByteArray :=
  ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
     0x21, 0x43, 0x65, 0x87, 0x78, 0x56, 0x34, 0x12]⟩

private def empty : ByteArray := common ++ ⟨#[0, 0, 0, 0, 0]⟩
private def read (bytes : ByteArray) : Except Error View := decodeExact ⟨bytes, 0, bytes.size⟩

private def originalWordOrdering : Bool :=
  match read empty with
  | .error _ => false
  | .ok view => view.span.stop == 25 && view.branchId == 0xc2d6d0b4 &&
      view.lockTime == 0x87654321 && view.expiryHeight == 0x12345678

#guard originalWordOrdering

private def rawUnknownBranch : Bool :=
  let bytes := empty.set! 8 0xad |>.set! 9 0xfb |>.set! 10 0xca |>.set! 11 0xde
  match read bytes with
  | .error _ => false
  | .ok view => view.branchId == 0xdecafbad && encode view.materialize == some bytes

#guard rawUnknownBranch

private def saplingOutput : ByteArray :=
  fill 32 0x44 ++ fill 32 0x45 ++ fill 32 0x46 ++ fill 580 0x47 ++ fill 80 0x48

-- Two spends and one output. All effects precede the signed balance and one
-- shared anchor. The three external-count arrays have different markers.
private def saplingBytes : ByteArray :=
  ⟨#[2]⟩ ++ fill 96 0x25 ++ fill 96 0x26 ++ ⟨#[1]⟩ ++ saplingOutput ++
    fill 8 0 ++ fill 32 0x81 ++ fill 192 0xa0 ++ fill 192 0xa1 ++
    fill 64 0xb0 ++ fill 64 0xb1 ++ fill 192 0xc0 ++ fill 64 0xd0

private def firstByte (bytes : ByteArray) (span : Span) : Option UInt8 := bytes[span.start]?
private def markers (bytes : ByteArray) (spans : List Span) : List (Option UInt8) :=
  spans.map (firstByte bytes)

private def indexedSaplingOrder : Bool :=
  let bytes := common ++ ⟨#[0, 0]⟩ ++ saplingBytes ++ ⟨#[0]⟩
  match read bytes with
  | .error _ => false
  | .ok view =>
      view.sapling.spends.length == 2 && view.sapling.outputs.length == 1 &&
      (view.sapling.balance.map Prod.fst) == some 0 &&
      (view.sapling.spendAnchor 0).isSome && view.sapling.spendAnchor 0 == view.sapling.spendAnchor 1 &&
      markers bytes view.sapling.spendProofs == [some 0xa0, some 0xa1] &&
      markers bytes view.sapling.spendAuthSigs == [some 0xb0, some 0xb1] &&
      markers bytes view.sapling.outputProofs == [some 0xc0] &&
      (view.sapling.bindingSig.bind (firstByte bytes)) == some 0xd0 &&
      encode view.materialize == some bytes

#guard indexedSaplingOrder

private def outputOnlyTail : Bool :=
  let bytes := common ++ ⟨#[0, 0, 0, 1]⟩ ++ saplingOutput ++ fill 8 0 ++
    fill 192 0xc0 ++ fill 64 0xd0 ++ ⟨#[0]⟩
  let following : ByteArray := ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let source := bytes ++ following
  match decodePrefix ⟨source, 0, source.size⟩ with
  | .error _ => false
  | .ok (view, next) => view.sapling.anchor.isNone && view.sapling.spends.isEmpty &&
      view.sapling.balance.map Prod.fst == some 0 &&
      view.sapling.bindingSig.bind (firstByte source) == some 0xd0 &&
      next.position == bytes.size && view.orchard.actions.isEmpty && encode view.materialize == some bytes

#guard outputOnlyTail

-- Two Orchard actions, all raw flags retained, a one-byte aggregate proof,
-- then two signatures. Deliberately not a post-NU6.2 canonical proof size.
private def orchardBytes (flags : UInt8) : ByteArray :=
  common ++ ⟨#[0, 0, 0, 0, 2]⟩ ++ fill 820 0x50 ++ fill 820 0x51 ++
    ⟨#[flags]⟩ ++ fill 8 0xff ++ fill 32 0x59 ++ ⟨#[1, 0xac]⟩ ++
    fill 64 0xe0 ++ fill 64 0xe1 ++ fill 64 0xf0

private def proofExtentAndFlags : Bool :=
  let bytes := orchardBytes 0x85
  match read bytes with
  | .ok view =>
    match view.orchard.tail with
    | some tail => tail.flags == 0x85 && tail.balance == -1 &&
      view.orchard.actions.length == 2 && (tail.proof.extract bytes) == ⟨#[0xac]⟩ &&
      tail.proofLengthSpan.length == 1 && view.orchard.proofLength == 1 &&
      markers bytes tail.actionSigs == [some 0xe0, some 0xe1] && encode view.materialize == some bytes
    | none => false
  | .error _ => false

#guard proofExtentAndFlags

private def disabledOrchardActionsRemain : Bool :=
  match read (orchardBytes 0) with
  | .error _ => false
  | .ok view =>
    match (Zcash.Validation.Historical.V5Projection.fields view).orchardBundle with
    | none => false
    | some bundle =>
        !bundle.enableSpends && !bundle.enableOutputs &&
          bundle.actions.map (fun action => Zcash.Types.Hash32.toWireBytes action.nullifier) ==
            [fill 32 0x50, fill 32 0x51]

#guard disabledOrchardActionsRemain

private def v5ReservedBitIsNotCrossAddress : Bool :=
  match read (orchardBytes 5) with
  | .error _ => false
  | .ok view =>
    let body := Zcash.Validation.Historical.V5Projection.fields view
    body.orchardFlags == some 5 &&
      (body.orchardBundle.map (·.enableCrossAddress)) == some false

#guard v5ReservedBitIsNotCrossAddress

end Tests.WireV5Coupled
