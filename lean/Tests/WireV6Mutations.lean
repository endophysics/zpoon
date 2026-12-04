import Zcash.Transaction.V6.Exec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Validation.Historical.V6ProjectionSpec

namespace Tests.WireV6Mutations

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockProjection

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

/-- The V6 header words are deliberately distinct and source-authored. -/
private def common : ByteArray :=
  ByteArray.mk #[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8,
    0xdd, 0xcc, 0xbb, 0xaa, 0x40, 0x30, 0x20, 0x10, 0x80, 0x70, 0x60, 0x50]

private def empty : ByteArray := common ++ ByteArray.mk #[0, 0, 0, 0, 0, 0]

private def component (action flags anchor proof signature binding : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++ fill 8 0 ++
    fill 32 anchor ++ ByteArray.mk #[1, proof] ++ fill 64 signature ++ fill 64 binding

/-- Equal-width components must remain distinguished by their original bytes. -/
private def separatePools : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0] ++
    component 0x21 0x07 0x22 0x23 0x24 0x25 ++
    component 0x61 0x07 0x62 0x63 0x64 0x65

private def read (bytes : ByteArray) : Except V6.Error V6.View :=
  V6.decodeExact ⟨bytes, 0, bytes.size⟩

/-- A V6 front uses its actual three common words, not a symmetric fixture. -/
private def v6WordOrder : Bool :=
  match read empty with
  | .error _ => false
  | .ok view =>
      view.branchId == 0xaabbccdd && view.lockTime == 0x10203040 &&
        view.expiryHeight == 0x50607080 && V6.encode view.materialize == some empty

#guard v6WordOrder

private def firstActionByte (bytes : ByteArray) (component : Zcash.Pools.Orchard.WireV5.View) :
    Option UInt8 :=
  component.actions.head?.bind fun action => bytes[action.span.start]?

/-- The projection consumer observes distinct, equal-width Orchard and Ironwood
components instead of accepting a shared view under two names. -/
private def v6SeparatePools : Bool :=
  match read separatePools with
  | .error _ => false
  | .ok view =>
      let body := V6Projection.fields view
      firstActionByte separatePools body.orchard == some 0x21 &&
        firstActionByte separatePools body.ironwood == some 0x61 &&
          body.orchard.actions.length == 1 && body.ironwood.actions.length == 1 &&
            V6.encode view.materialize == some separatePools

#guard v6SeparatePools

/-- Bit two belongs to each physical component independently. Both bits are set
so this fixture remains orthogonal to the pool-substitution witness. -/
private def v6IronwoodCrossAddress : Bool :=
  match read separatePools with
  | .error _ => false
  | .ok view =>
      let body := V6Projection.fields view
      body.orchardBundle.map (·.enableCrossAddress) == some true &&
        body.ironwoodBundle.map (·.enableCrossAddress) == some true

#guard v6IronwoodCrossAddress

/-- The byte after the five preceding count prefixes is a valid Ironwood zero
count, but it lies outside the selected interval. It cannot rescue truncation. -/
private def v6MandatoryIronwoodCount : Bool :=
  let withoutIronwoodCount := common ++ ByteArray.mk #[0, 0, 0, 0, 0]
  let source := withoutIronwoodCount ++ ByteArray.mk #[0]
  match V6.decodeExact ⟨source, 0, withoutIronwoodCount.size⟩ with
  | .error _ => true
  | .ok _ => false

#guard v6MandatoryIronwoodCount

private def v1 : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def blockBytes : ByteArray := fill 140 0 ++ ByteArray.mk #[0, 2] ++ v1 ++ empty
private def blockCursor : Cursor := ⟨blockBytes, 0, blockBytes.size⟩

/-- A healthy earlier V1 is planned, but a later genuine V6 must refuse before
any digest primitive becomes reachable. -/
private def v6LateCapability : Bool :=
  match Zcash.Block.Supported.decodeExact blockCursor with
  | .error _ => false
  | .ok block =>
      match block.transactions with
      | earlier :: .v6 _ :: [] =>
          match planTransactions 0 [earlier], planExact blockCursor with
          | .ok _, .error (.unsupportedV6 1) => true
          | _, _ => false
      | _ => false

#guard v6LateCapability

end Tests.WireV6Mutations
