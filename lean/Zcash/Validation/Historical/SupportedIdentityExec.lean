module

public import Zcash.Block.Supported.Identity.Exec
public import Zcash.Validation.Historical.SupportedBlockProjectionExec
public import Zcash.Validation.Historical.SupportedIdentitySpec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedIdentity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- Historical identity composition distinguishes wire failures, a complete
but unsupported identity representation, and failures in the retained
pre-V5 DTO projection. -/
inductive Error where
  | wire (error : Zcash.Block.Supported.Error)
  | unsupportedIdentity
  | projection (error : Zcash.Validation.Historical.SupportedBlockProjection.Error)
  deriving DecidableEq, Repr

/-- Derive both the existing historical DTO and the supported-byte identity/tree
result from a previously framed, pre-V5 identity-domain block view. -/
def fromView (sha : Interpretation) (callbacks : Callbacks)
    (view : Zcash.Block.Supported.View)
    (_ : Zcash.Block.Supported.Identity.IdentityDomain view.transactions) :
    Except Error (Zcash.Block.Supported.Identity.Result × Zcash.Primitives.Historical.Block) := do
  let block ← Zcash.Validation.Historical.SupportedBlockProjection.fromView
    (projectionDigests sha callbacks) view |>.mapError Error.projection
  let ids := block.transactions.map (·.hash)
  let tree := Zcash.Commitments.TransactionMerkle.reduce sha ids
  pure (Zcash.Block.Supported.Identity.summarize view.header.merkleRoot ids tree, block)

/-- Frame the supported block exactly once, reject an unsupported identity
representation before any DTO or transaction hash is built, then compose the
retained pre-V5 projection from that same view. -/
def decodeExact (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor) :
    Except Error (Zcash.Block.Supported.Identity.Result × Zcash.Primitives.Historical.Block ×
      Zcash.Block.Supported.View) :=
  match Zcash.Block.Supported.decodeExact cursor with
  | .error error => .error (.wire error)
  | .ok view =>
      if domain : Zcash.Block.Supported.Identity.IdentityDomain view.transactions then
        match fromView sha callbacks view domain with
        | .error error => .error error
        | .ok (result, block) => .ok (result, block, view)
      else
        .error .unsupportedIdentity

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
