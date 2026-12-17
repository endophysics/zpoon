module

public import Zcash.Validation.Historical.V5PrefixExec
public import Zcash.Validation.Historical.V6ComputedProjectionExec
public import Zcash.Validation.Historical.V6PrefixSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Transaction
open Zcash.Validation.Historical.V6Projection

inductive PrefixError where
  | legacyV5 (error : V5SignatureDigest.PrefixError)
  | v6Projection (ordinal : Nat) (error : V6ComputedProjection.Error)
  | missing (ordinal : Nat)
  | mismatch (ordinal : Nat)
  deriving DecidableEq

/-- Read a predecessor at its original ordinal.  Legacy through V5 reuse the
scoped V5 checker; V6 is computed from its restricted occurrence before the
fold can use any of its outputs. -/
def projectPredecessor (sha : LegacyHash) (hash : V6Hash) (ordinal : Nat) :
    Supported.View → Except PrefixError Transaction
  | .legacy view =>
      (V5SignatureDigest.projectPredecessor sha hash ordinal (.legacy view)).mapError .legacyV5
  | .v3 view =>
      (V5SignatureDigest.projectPredecessor sha hash ordinal (.v3 view)).mapError .legacyV5
  | .v4 view =>
      (V5SignatureDigest.projectPredecessor sha hash ordinal (.v4 view)).mapError .legacyV5
  | .v5 view =>
      (V5SignatureDigest.projectPredecessor sha hash ordinal (.v5 view)).mapError .legacyV5
  | .v6 view =>
      (V6ComputedProjection.fromView hash (restrictOccurrence view)).mapError (.v6Projection ordinal)

/-- Verify [ordinal, ordinal + count) before preparation.  The two list
cursors advance in lockstep; no prefix or projection list is allocated. -/
def checkPredecessors (sha : LegacyHash) (hash : V6Hash) : Nat → Nat →
    List Supported.View → List Transaction → Except PrefixError Unit
  | _, 0, _, _ => .ok ()
  | ordinal, count + 1, view :: views, dto :: dtos => do
    let projected ← projectPredecessor sha hash ordinal view
    if projected ≠ dto then throw (.mismatch ordinal)
    checkPredecessors sha hash (ordinal + 1) count views dtos
  | ordinal, _ + 1, _, _ => .error (.missing ordinal)

end Zcash.Validation.Historical.V6SignatureDigest
