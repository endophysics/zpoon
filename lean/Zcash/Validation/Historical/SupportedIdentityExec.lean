import Zcash.Block.Supported.Identity.Exec
import Zcash.Validation.Historical.SupportedBlockProjectionExec
import Zcash.Validation.Historical.SupportedIdentitySpec

namespace Zcash.Validation.Historical.SupportedIdentity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- Derive both the existing historical DTO and the supported-byte identity/tree
result from one exact decoded source view. -/
def decodeExact (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor) :
    Except Zcash.Validation.Historical.SupportedBlockProjection.Error
      (Zcash.Block.Supported.Identity.Result × Zcash.Primitives.Historical.Block ×
        Zcash.Block.Supported.View) := do
  let (block, view) ← Zcash.Validation.Historical.SupportedBlockProjection.decodeExact
    (projectionDigests sha callbacks) cursor
  let ids := block.transactions.map (·.hash)
  let tree := Zcash.Commitments.TransactionMerkle.reduce sha ids
  pure (Zcash.Block.Supported.Identity.summarize view.header.merkleRoot ids tree, block, view)

/-- A partial operation for the supported V1/effective-V2/V3/V4 domain. It
needs no raw-block or header callback; malformed and unsupported input returns
`none`, never a fabricated all-era result. -/
def supportedMerkle (sha : Interpretation) (raw : ByteArray) : Option (Hash32 × Bool) :=
  match Zcash.Block.Supported.Identity.decodeExact sha ⟨raw, 0, raw.size⟩ with
  | .ok (result, _) => some (result.root, result.mutated)
  | .error _ => none

/-- Opt in to the supported-byte Merkle operation without replacing the
existing provider's behavior outside its successful supported domain. -/
def withSupportedMerkle (sha : Interpretation)
    (primitives : Zcash.Primitives.Historical.HistoricalPrimitives) :
    Zcash.Primitives.Historical.HistoricalPrimitives :=
  { primitives with merkle := fun raw =>
      match supportedMerkle sha raw with
      | some result => result
      | none => primitives.merkle raw }

/-- Compare an externally observed root/mutation pair only after deriving the
supported-byte result. This check is evidence, not a premise of derivation. -/
def compareEvidence (observed : Hash32 × Bool)
    (result : Zcash.Block.Supported.Identity.Result) : Bool :=
  decide (observed = (result.root, result.mutated))

end Zcash.Validation.Historical.SupportedIdentity
