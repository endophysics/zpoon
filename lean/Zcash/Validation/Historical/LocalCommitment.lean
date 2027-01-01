module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.LocalCommitment

open Zcash.Types (Hash32)
open Zcash.Commitments.Historical (History)
open Zcash.Primitives.Historical

inductive Error where
  | association | missingParent | mismatch
  deriving DecidableEq

def Error.toHistorical : Error → MixedBlockValidation.Error
  | .association => .combinedReceipt
  | .missingParent => .missingParentHistory
  | .mismatch => .headerCommitment

structure Witness where
  job : Job
  combined : Hash32

def Witness.receipt (w : Witness) : Receipt where
  job := w.job
  ok := true
  code := .ok
  sigops := 0
  merkleRoot := none
  mutated := false
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := []
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0
  blockCommitment := some w.combined

theorem Witness.receipt_unsigned (w : Witness) : w.receipt.sproutSignature = none := rfl

def expected (scope : MixedBlockValidation.Prepared) : Job :=
  baseJob scope.prepared.before scope.prepared.block .historyAuthCommitment 0 0 []
    ByteArray.empty ByteArray.empty [] scope.prepared.before.history

def Bound (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  scope.selected.headerRoot = .historyAndAuthorization ∧ job = expected scope ∧
    scope.prepared.jobs.any (fun scheduled => decide (scheduled = job)) = true

instance (scope : MixedBlockValidation.Prepared) (job : Job) : Decidable (Bound scope job) := by
  unfold Bound
  infer_instance

def check (parent authorization claim : Hash32) : Except Error Hash32 :=
  let combined := Zcash.Commitments.HistoryAuthorization.combine Zcash.Primitives.Blake2b256.hash parent authorization
  if claim = combined then .ok combined else .error .mismatch

/-- Read the old history root even on an activation that resets the append.
    No append job or history output is synthesized by this producer. -/
def produce (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Witness := do
  unless Bound scope job do throw .association
  let some parent := scope.prepared.before.history | throw .missingParent
  let combined ← check parent.root scope.commitments.authorizationRoot scope.prepared.block.commitment
  pure ⟨job, combined⟩

end Zcash.Validation.Historical.LocalCommitment
