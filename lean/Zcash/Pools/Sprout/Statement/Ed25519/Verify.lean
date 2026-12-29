module

public import Zcash.Pools.Sprout.Statement.Ed25519.Profiles
public import Zcash.Pools.Sprout.Statement.Ed25519.ConcreteSha512

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Validation.Historical.JoinSplitPlan (SignatureInput)

/-- The selected protocol equation, with SHA-512 of the original R, key and
32-byte signing digest. This is not the pre-Canopy operational verifier. -/
def verifyProtocol (input : SignatureInput) : Bool := verifyProtocolWith concreteSha512 input

theorem verifyProtocol_eq_true_iff (input : SignatureInput) :
    verifyProtocol input = true ↔ Valid concreteSha512 input :=
  verifyProtocolWith_eq_true_iff concreteSha512 input

/-- Historical non-COMPAT sodium semantics at the concrete SHA-512 input. -/
def verifyLegacy (input : SignatureInput) : Bool := verifyLegacyWith concreteSha512 input

theorem verifyLegacy_eq_true_iff (input : SignatureInput) :
    verifyLegacy input = true ↔ LegacySodiumValid concreteSha512 input :=
  verifyLegacyWith_eq_true_iff concreteSha512 input

end Zcash.Pools.Sprout.Statement.Ed25519
