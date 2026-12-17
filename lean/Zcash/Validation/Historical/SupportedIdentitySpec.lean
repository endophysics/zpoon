module

public import Zcash.Block.Supported.Identity.Spec
public import Zcash.Primitives.Sha256.Spec
public import Zcash.Validation.Historical.SupportedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedIdentity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- The retained projection callbacks are unrelated to transaction identity.
The transaction-ID role is derived only from the supplied single-SHA
interpretation. -/
structure Callbacks where
  rawSha256 : ByteArray → Hash32
  headerId : ByteArray → Hash32

/-- The pure pre-V5 transaction identity composition. It is definitionally the
same two raw-digest applications and wire-order conversion as the executable
`PreV5.identify`, without importing an execution module into this spec. -/
def transactionId (sha : Interpretation) (bytes : ByteArray) : Hash32 :=
  Zcash.Primitives.Sha256.Digest.toHash32 (sha (sha bytes).val)
/-- Instantiate the existing projection's transaction digest role from the
pre-V5 two-single-SHA construction; callers cannot substitute transaction IDs. -/
def projectionDigests (sha : Interpretation) (callbacks : Callbacks) :
    Zcash.Validation.Historical.BlockProjection.Digests :=
  { rawSha256 := callbacks.rawSha256
    headerId := callbacks.headerId
    transactionId := transactionId sha }

/-- The complete historical DTO projection and the supported-byte identity/tree
source share one supported view and one exact source cursor. -/
def Source (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor)
    (result : Zcash.Block.Supported.Identity.Result)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) : Prop :=
  Zcash.Block.Supported.Identity.Source sha cursor result view ∧
    Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
      (projectionDigests sha callbacks) cursor block view

/-- The exact Merkle and receipt conjuncts inside the existing total
`SourceHeaderPrimitive`. Other header primitive obligations remain separate. -/
def SourceHeaderPrimitiveMerklePortion
    (merkle : ByteArray → Hash32 × Bool)
    (context : Zcash.Primitives.Historical.NativeBlockContext)
    (receipt : Zcash.Primitives.Historical.Receipt) : Prop :=
  merkle context.raw = (context.block.merkleRoot, false) ∧
    receipt.merkleRoot = some context.block.merkleRoot ∧ receipt.mutated = false

/-- The same root/mutation obligation for the opt-in partial supported-byte
operation. Unsupported payloads have no manufactured all-era result. -/
def SupportedMerklePortion
    (merkle : ByteArray → Option (Hash32 × Bool))
    (context : Zcash.Primitives.Historical.NativeBlockContext) : Prop :=
  merkle context.raw = some (context.block.merkleRoot, false)

end Zcash.Validation.Historical.SupportedIdentity
