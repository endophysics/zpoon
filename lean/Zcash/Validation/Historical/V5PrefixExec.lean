module

public import Zcash.Transaction.Identity.PreV5.Exec
public import Zcash.Validation.Historical.V5ComputedProjectionExec
public import Zcash.Validation.Historical.V5PrefixSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Transaction

inductive PrefixError where
  | missing (ordinal : Nat)
  | legacyOutputOrdinal (ordinal : Nat)
  | v5Projection (ordinal : Nat) (error : V5ComputedProjection.Error)
  | unsupportedV6 (ordinal : Nat)
  | mismatch (ordinal : Nat)
  deriving DecidableEq

def projectLegacyPredecessor (sha : LegacyHash) (ordinal : Nat) (view : Supported.View)
    (domain : Identity.PreV5.IdentityDomain view) : Except PrefixError Transaction :=
  if bounded : view.outputs.length ≤ UInt32.size then
    let cursor := SupportedBlockProjection.restrictedCursor view
    let id := Identity.PreV5.identify sha (Identity.PreV5.originalBytes cursor)
    .ok (SupportedProjection.fields (fun _ => id) cursor view domain bounded)
  else
    .error (.legacyOutputOrdinal ordinal)

/-- Read the original transaction through its selected representation, without
reparsing the block or supplying an unchecked identity. -/
def projectPredecessor (sha : LegacyHash) (hash : V5Hash) (ordinal : Nat) :
    Supported.View → Except PrefixError Transaction
  | .legacy view => projectLegacyPredecessor sha ordinal (.legacy view) True.intro
  | .v3 view => projectLegacyPredecessor sha ordinal (.v3 view) True.intro
  | .v4 view => projectLegacyPredecessor sha ordinal (.v4 view) True.intro
  | .v5 view => (V5ComputedProjection.fromView hash ordinal view).mapError (.v5Projection ordinal)
  | .v6 _ => .error (.unsupportedV6 ordinal)

/-- Verify [ordinal, ordinal + count) before preparation. Only the two input
list cursors advance; no copied prefix or projected list is allocated. -/
def checkPredecessors (sha : LegacyHash) (hash : V5Hash) : Nat → Nat →
    List Supported.View → List Transaction → Except PrefixError Unit
  | _, 0, _, _ => .ok ()
  | ordinal, count + 1, view :: views, dto :: dtos => do
    let projected ← projectPredecessor sha hash ordinal view
    if projected ≠ dto then throw (.mismatch ordinal)
    checkPredecessors sha hash (ordinal + 1) count views dtos
  | ordinal, _ + 1, _, _ => .error (.missing ordinal)

end Zcash.Validation.Historical.V5SignatureDigest
