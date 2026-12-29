module

public import Zcash.Validation.Historical.JoinSplitMeaning
public import Zcash.Pools.Sprout.Statement.Ed25519.Verify

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Pools.Sprout.Statement

/-- Evaluate exactly the selected adapter meaning, rejecting a revision
mismatch. Historical authority selects the adapter outside this raw verifier;
pre-Canopy deployments do not use the normative protocol equation. -/
def Ed25519Adapter.verify (adapter : Ed25519Adapter) (input : SignatureInput) : Bool :=
  match adapter with
  | .sodium1015 | .sodium1018ZcashPatches => Ed25519.verifyLegacy input
  | .zip215 => decide (input.revision = .canopy) && Ed25519.verifyProtocol input

theorem Ed25519Adapter.verify_eq_true_iff (adapter : Ed25519Adapter) (input : SignatureInput) :
    adapter.verify input = true ↔ adapter.Valid Ed25519.concreteSha512 input := by
  cases adapter <;>
    simp [verify, Valid, Bool.and_eq_true, Ed25519.verifyLegacy_eq_true_iff,
      Ed25519.verifyProtocol_eq_true_iff]

end Zcash.Validation.Historical.JoinSplitPlan
