module

public import Zcash.Primitives.Sha256.Batch.Spec
public import Zcash.Transaction.AuthorizationCommitment.V6.Spec
public import Zcash.Transaction.Digest.V5.StagedSpec
public import Zcash.Transaction.Identity.V6.Spec
public import Zcash.Validation.Historical.MixedBlockCommitmentsSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments.Staged

/-- The source payload limit is an operational preflight bound. It is stricter
than either primitive's individual-message limit and is not a consensus rule. -/
def maxRawBytes : Nat := 2_000_000

/-- The raw bytes supplied to the single-SHA fingerprint role are precisely the
bounded block payload, rather than the whole backing array. -/
def rawBytes (plan : MixedBlockProjection.Plan) : ByteArray :=
  Zcash.Validation.Historical.BlockProjection.originalBlockBytes plan.view

def headerBytes (plan : MixedBlockProjection.Plan) : ByteArray :=
  Zcash.Validation.Historical.BlockProjection.originalHeaderBytes plan.view.header

/-- Bounds on the independently specified ZIP 244 trees at one occurrence. -/
def V5WithinLimit (view : Zcash.Transaction.V5.View) : Prop :=
  (∃ node, Zcash.Transaction.Identity.V5.TreeSpec view node ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit node) ∧
  (∃ node, Zcash.Transaction.AuthorizationCommitment.V5.TreeSpec view node ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit node)

/-- Bounds on the independently specified ZIP 229 trees at one occurrence. -/
def V6WithinLimit (view : Zcash.Transaction.V6.View) : Prop :=
  (∃ node, Zcash.Transaction.Identity.V6.TreeSpec view node ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit node) ∧
  (∃ node, Zcash.Transaction.AuthorizationCommitment.V6.TreeSpec view node ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit node)

def PlanWithinLimit : List MixedBlockProjection.PlannedTransaction → Prop
  | [] => True
  | .preV5 _ _ _ :: transactions => PlanWithinLimit transactions
  | .v5 view _ :: transactions => V5WithinLimit view ∧ PlanWithinLimit transactions
  | .v6 view _ :: transactions => V6WithinLimit view ∧ PlanWithinLimit transactions

def legacyInputs : Nat → List MixedBlockProjection.PlannedTransaction →
    List (Nat × ByteArray)
  | _, [] => []
  | index, .preV5 view _ _ :: transactions =>
      (index, Zcash.Transaction.Identity.PreV5.originalBytes
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)) ::
        legacyInputs (index + 1) transactions
  | index, .v5 _ _ :: transactions => legacyInputs (index + 1) transactions
  | index, .v6 _ _ :: transactions => legacyInputs (index + 1) transactions

def LegacyWithinLimit (plan : MixedBlockProjection.Plan) : Prop :=
  Zcash.Primitives.Sha256.Batch.IndexedWithinLimit (legacyInputs 0 plan.transactions)

/-- Resource predicates are separate from source framing and DTO admission.
They give the operational domain in which no later scheduling step discovers a
message-size refusal. -/
def ResourceBound (plan : MixedBlockProjection.Plan) : Prop :=
  (rawBytes plan).size ≤ maxRawBytes ∧
  (headerBytes plan).size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes ∧
  LegacyWithinLimit plan ∧ PlanWithinLimit plan.transactions

end Zcash.Validation.Historical.MixedBlockCommitments.Staged
