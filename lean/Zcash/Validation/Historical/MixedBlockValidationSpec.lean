module

public import Zcash.Validation.Historical.CompletionSpec
public import Zcash.Validation.Historical.MixedBlockCommitmentsSpec
public import Zcash.Commitments.HistoryAuthorization.Spec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical


/-- A contextual preparation whose block was constructed from the mixed
commitment result. `prepareFromResult` creates this value; it is not an
independent certificate of source authenticity. -/
structure Prepared where
  commitments : MixedBlockCommitments.Result
  selected : Policy
  prepared : Zcash.Validation.Historical.Prepared

/-- The native dispatch inventory for local Sapling authorization. The
prepared scope itself retains the original, unfiltered job list. -/
def residualJobs (scope : Prepared) : List Job :=
  scope.prepared.residualSaplingJobs

/-- Full-local authorization covers Orchard in every admitted Orchard era;
Ironwood is covered only after its activation. -/
def coveredActionJob (era : Era) (job : Job) : Bool :=
  match job.kind with
  | .orchardVerify => era.hasOrchard
  | .ironwoodVerify => era.hasIronwood
  | _ => false

/-- Proof-only and comparison retain their post-NU6.3 coverage. -/
def coveredActionProof (era : Era) (job : Job) : Bool :=
  era.hasIronwood && coveredActionJob era job

/-- The modern proof-only schedule changes only the authorization role. -/
def residualActionJob (era : Era) (job : Job) : Job :=
  if era.hasIronwood then
    match job.kind with
    | .orchardVerify => { job with kind := .orchardSignatures }
    | .ironwoodVerify => { job with kind := .ironwoodSignatures }
    | _ => job
  else job

/-- The signature-only counterpart, whether or not a proof-only schedule
is supported in the occurrence's era. Full-local dispatch omits it. -/
abbrev actionSignatureJob (job : Job) : Job :=
  residualActionJob .nu6_3 job

inductive ReceiptMode where
  | native
  | localOnly
  | actionLocal (localSapling : Bool)
  | actionFull (localSapling : Bool)
  deriving DecidableEq

def ReceiptMode.localSapling : ReceiptMode → Bool
  | .native => false
  | .localOnly => true
  | .actionLocal localSapling | .actionFull localSapling => localSapling

def ReceiptMode.retainsActionJob (mode : ReceiptMode) (era : Era) (job : Job) : Bool :=
  match mode with
  | .actionFull _ => !coveredActionJob era job
  | _ => true

@[inline]
def ReceiptMode.jobs (mode : ReceiptMode) (scope : Prepared) : List Job :=
  match mode with
  | .native => scope.prepared.jobs
  | .localOnly => residualJobs scope
  | .actionLocal localSapling =>
      if scope.prepared.era.hasIronwood then
        let signatures := residualActionJob scope.prepared.era
        if localSapling then
          scope.prepared.jobs.filterMap fun job => if job.kind != .sapling then some (signatures job) else none
        else scope.prepared.jobs.map signatures
      else if localSapling then residualJobs scope else scope.prepared.jobs
  | .actionFull localSapling =>
      scope.prepared.jobs.filter fun job =>
        (!localSapling || job.kind != .sapling) && !coveredActionJob scope.prepared.era job

/-- Full-local dispatch takes an ordered subsequence, without replacing jobs
or changing the context carried by any surviving original occurrence. -/
theorem ReceiptMode.jobs_actionFull (localSapling : Bool) (scope : Prepared) :
    (ReceiptMode.actionFull localSapling).jobs scope =
      scope.prepared.jobs.filter (fun job =>
        (!localSapling || job.kind != .sapling) && !coveredActionJob scope.prepared.era job) := rfl

theorem ReceiptMode.mem_jobs_actionFull {localSapling : Bool} {scope : Prepared} {job : Job} :
    job ∈ (ReceiptMode.actionFull localSapling).jobs scope ↔
      job ∈ scope.prepared.jobs ∧ (localSapling = true → job.kind ≠ .sapling) ∧
        coveredActionJob scope.prepared.era job = false := by
  have other : (job.kind != .sapling) = true ↔ job.kind ≠ .sapling := by
    cases job.kind <;> decide
  cases localSapling <;> simp [ReceiptMode.jobs_actionFull, other, and_assoc]

/-- Dispatch preserves the order of the surviving original occurrences. It
does not deduplicate repeated jobs or alter the ranks of later jobs when
only the Action kind is rewritten. -/
theorem ReceiptMode.jobs_actionLocal (localSapling : Bool) (scope : Prepared) :
    (ReceiptMode.actionLocal localSapling).jobs scope =
      let jobs := if localSapling then residualJobs scope else scope.prepared.jobs
      if scope.prepared.era.hasIronwood then jobs.map (residualActionJob scope.prepared.era) else jobs := by
  cases localSapling
  · rfl
  · by_cases supported : scope.prepared.era.hasIronwood = true
    · simp only [ReceiptMode.jobs, supported, if_true, residualJobs,
        Zcash.Validation.Historical.Prepared.residualSaplingJobs]
      induction scope.prepared.jobs with
      | nil => rfl
      | cons job jobs ih =>
          cases h : job.kind != .sapling <;> simp [List.filterMap, List.filter, h, ih]
    · simp [ReceiptMode.jobs, supported]

/-- The history-and-authorization header component checked before receipt
completion. `combined = none` records that the selected pre-NU5 rule does not
have this component. -/
structure HeaderChecked where
  scope : Prepared
  combined : Option Hash32

/-- The source-bound route returns this candidate and the exact completion
only after installing the checked history and applying `acceptPrepared`. -/
structure Accepted where
  checked : HeaderChecked
  receipts : List Receipt
  completion : Completion
  after : State

/-- The full source-derived commitment construction carried by an accepted
route result. -/
def Accepted.commitments (accepted : Accepted) : MixedBlockCommitments.Result :=
  accepted.checked.scope.commitments

/-- The existing validator preparation consumed by the exact receipt plan. -/
def Accepted.prepared (accepted : Accepted) : Zcash.Validation.Historical.Prepared :=
  accepted.checked.scope.prepared

/-- The precise candidate context derived from the retained state. -/
def candidate (state : State) : CandidateContext :=
  ⟨⟨state.height⟩, state.height + 1⟩

/-- Source meaning for a scope preparation. This relation separately binds the
original exact block construction, transaction-root header check, deployment
selection, and existing validator preparation. Its independent admission
result retains the actual receipt time and prepared aggregates without making
this source specification depend on the executable preparation operation. The
supplied parent state remains a contextual premise, not an ancestry proof. -/
structure PreparedSource (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared) : Prop where
  commitments : MixedBlockCommitments.Source sha blake cursor scope.commitments
  transactionRoot : scope.commitments.transactionTree.root =
    scope.commitments.projection.block.merkleRoot
  selectedPolicy : selectPolicy state.profile (candidate state) = .selected scope.selected
  binding : PreparationBinding state scope.commitments.projection.block scope.prepared
  effectivePolicy : scope.prepared.effective = scope.selected
  admission : SourceBlockAdmission state scope.commitments.projection.block receivedAt scope.prepared.era
    scope.prepared.feeTotal scope.prepared.deferredNetChange scope.prepared.totalSubsidy
    scope.prepared.nextNsmValueBalance

/-- Source meaning for the header component. `PreparedSource` includes the
existing `PreparationBinding`, whose `prepared.before = state` equality makes
this retained parent the actual invocation state, not a supplied snapshot. In
the modern policy it is read before any completion or epoch installation. -/
def HeaderSource (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (checked : HeaderChecked) : Prop :=
  match checked.scope.selected.headerRoot with
  | .historyAndAuthorization =>
      ∃ parent combined, checked.scope.prepared.before.history = some parent ∧
        checked.combined = some combined ∧
          Zcash.Commitments.HistoryAuthorization.Spec blake parent.root
            checked.scope.commitments.authorizationRoot combined ∧
            checked.scope.prepared.block.commitment = combined
  | _ => checked.combined = none

/-- Independent source relation for the complete adapter. Receipt validity is
intentionally not manufactured here: `SourceReceiptCompletion` establishes
only exact association and shape, while any cryptographic meaning of unrelated
receipt jobs remains an explicit provider premise of a caller. -/
def Source (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (accepted : Accepted) : Prop :=
  PreparedSource sha blake state cursor receivedAt accepted.checked.scope ∧
    HeaderSource blake accepted.checked ∧
      SourceReceiptCompletion accepted.checked.scope.prepared
        accepted.checked.scope.prepared.jobs accepted.receipts 0 accepted.completion ∧
        accepted.checked.combined.all (fun value => accepted.completion.blockCommitment == some value) = true ∧
        SourceCompletionRules accepted.checked.scope.prepared accepted.completion accepted.after

/-- Receipt and installation provenance for the selected schedule. The native
fold still binds every receipt to its own job; only the Sprout tree and trace
may be restored from a separately checked local construction. Neither local
authorization soundness nor native provider meaning follows from this relation. -/
def SourceWith (mode : ReceiptMode) (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (accepted : Accepted) : Prop :=
  PreparedSource sha blake state cursor receivedAt accepted.checked.scope ∧
    HeaderSource blake accepted.checked ∧
      (∃ folded, SourceReceiptCompletion accepted.prepared (mode.jobs accepted.checked.scope)
        accepted.receipts 0 folded ∧ accepted.completion =
          { folded with sprout := accepted.completion.sprout, trace := accepted.completion.trace }) ∧
      accepted.checked.combined.all (fun value => accepted.completion.blockCommitment == some value) = true ∧
      SourceCompletionRules accepted.prepared accepted.completion accepted.after

end Zcash.Validation.Historical.MixedBlockValidation
