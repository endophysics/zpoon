module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization
public import Zcash.Validation.Historical.JoinSplitPlan.Ed25519

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open JoinSplitPlan (LocalSignatureMode Ed25519Adapter)
open Zcash.Primitives.Historical (Job Receipt)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Commitments.History (HashCall)

/-- The selected actor uses this gate before passing the exact vector on to
Script enrichment and the maintained mixed finisher. Only the signature rows
are replaced; no proof, tree, or recovery meaning is supplied here. -/
def localSignatureReceipts (mode : LocalSignatureMode) (scope : Prepared) (supplied : List Receipt)
    (jobs : List Job := scope.prepared.jobs) : Except Error (List Receipt) :=
  (JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
    scope.commitments.projection supplied jobs).mapError .joinSplitInputs

/-- Positivity of each signature under the effective deployment adapter.
Neither an executable verifier result nor native truth standing in for a
local check is a premise. The physical comparison positive is retained
by `wireReceipts`; the standalone projection omits it. -/
structure LocalSignatureSource (mode : LocalSignatureMode) (scope : Prepared)
    (jobs : List Job) (inventory : JoinSplitPlan.Inventory) (rows : List Receipt) : Prop where
  shapes : ExactNativeReceiptShapes scope.prepared jobs rows
  slots : rows.filter (fun row => row.job.kind == .joinSplitSignature) =
    inventory.map (fun tx => tx.authorization.receipt true)
  unsigned : ∀ row ∈ rows, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none
  valid : ∀ tx ∈ inventory, mode.deployment.supports scope.prepared.era = true ∧
    (mode.deployment.adapter scope.prepared.era).Valid
      Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 tx.authorization.input

theorem LocalSignatureSource.complete {mode scope jobs inventory rows}
    (planned : JoinSplitPlan.plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
      scope.prepared scope.commitments.projection = .ok inventory)
    (source : LocalSignatureSource mode scope jobs inventory rows) :
    localSignatureReceipts mode scope (mode.wireReceipts rows) jobs = .ok rows := by
  have semantics : JoinSplitPlan.SignatureRows Ed25519Adapter.verify mode scope.prepared jobs
      (inventory.map JoinSplitPlan.TransactionCalls.authorization) rows := by
    refine ⟨source.shapes, by simpa [List.map_map, Function.comp_def] using source.slots, source.unsigned, ?_⟩
    intro call member
    obtain ⟨tx, found, rfl⟩ := List.mem_map.mp member
    obtain ⟨supports,valid⟩ := source.valid tx found
    exact ⟨JoinSplitPlan.plan_signatureRevision planned found,supports,
      (Ed25519Adapter.verify_eq_true_iff _ _).mpr valid⟩
  unfold localSignatureReceipts
  rw [semantics.complete (JoinSplitPlan.authorizations_of_plan planned)]
  rfl

/-- The selected pure route runs the same operation before ordinary
completion. Existing callers of `finish` keep the old native behavior. -/
@[no_expose]
def finishLocalSignatures (mode : LocalSignatureMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (scope : Prepared) (supplied : List Receipt)
    (sprout : Option (SproutReady scope) := none) : Except Error Accepted := do
  let receipts ← localSignatureReceipts mode scope supplied
  match sprout with
  | none => finish blake sinsemilla pedersen scope receipts
  | some ready => finishSprout blake sinsemilla pedersen scope ready receipts

@[no_expose]
def finishLocalSignaturesM [Monad m] (mode : LocalSignatureMode)
    (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (supplied : List Receipt)
    (sprout : Option (SproutReady scope) := none) : m (Except Error Accepted) :=
  match localSignatureReceipts mode scope supplied with
  | .error e => pure (.error e)
  | .ok receipts => match sprout with
    | none => finishM exchange history note sapling job noteJob scope receipts
    | some ready => finishSproutM exchange history note sapling job noteJob scope ready receipts

end Zcash.Validation.Historical.MixedBlockValidation
