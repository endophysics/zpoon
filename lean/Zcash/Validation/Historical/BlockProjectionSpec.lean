module

public import Zcash.Block.Framing.Spec
public import Zcash.Primitives.Historical

@[expose] public section

namespace Zcash.Validation.Historical.BlockProjection

open Zcash.Types

/-- Separately named digest roles.  Their implementation is external to this
source derivation; each receives only its declared original-byte domain. -/
structure Digests where
  rawSha256 : ByteArray → Hash32
  headerId : ByteArray → Hash32
  transactionId : ByteArray → Hash32

/-- The original consumed block payload, including its header, count, and all
framed transactions, at any backing-array offset. -/
def originalBlockBytes {α : Type} (view : Zcash.Block.Framing.View α) : ByteArray :=
  let bytes := view.cursor.bytes
  if view.span.start = 0 ∧ view.span.stop = bytes.size then bytes
  else view.span.extract bytes

/-- The original complete header bytes, excluding the block transaction count. -/
def originalHeaderBytes (view : Zcash.Header.Wire.View) : ByteArray :=
  view.span.extract view.cursor.bytes

/-- Pure construction of every retained historical block field from an already
framed header and ordered projected transactions. -/
def fields {α : Type} (digests : Digests) (view : Zcash.Block.Framing.View α)
    (transactions : List Zcash.Validation.Historical.Transaction) :
    Zcash.Primitives.Historical.Block :=
  let raw := originalBlockBytes view
  { rawSha256 := digests.rawSha256 raw
    hash := digests.headerId (originalHeaderBytes view.header)
    parentHash := view.header.parentHash
    version := Zcash.Header.Wire.signedVersion view.header.rawVersion
    time := view.header.time.toNat
    nBits := view.header.nBits.toNat
    merkleRoot := view.header.merkleRoot
    commitment := view.header.commitment
    rawSize := raw.size
    transactions }

end Zcash.Validation.Historical.BlockProjection
