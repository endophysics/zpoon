module
import all Zcash.Validation.Historical.HistoryProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish

public import Zcash.Validation.Historical.ConcreteSproutCompletionProofs
public import Zcash.Validation.Historical.SaplingGroth16.LocalFinish

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall Plan)
open Blake2b256.Batch (Reply Request Truthful)
open MixedBlockValidation (Accepted SproutReady residualJobs PreparedSource HeaderSource)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- The selected Sprout construction may replace native writer encodings for
Sprout only. In both cases each other field comes from the same exact fold. -/
inductive SelectedCompletion (native : Completion) : Completion → Prop where
  | unchanged : SelectedCompletion native native
  | sprout (computed : SproutConstruction.Result)
      (current : MixedBlockValidation.sproutNativeCurrent computed = some native.sprout)
      (trace : native.trace = computed.nativeTrace) :
      SelectedCompletion native { native with sprout := computed.current, trace := computed.trace }

private theorem selectSprout_sound {scope : MixedBlockValidation.Prepared} {sprout : Option (SproutReady scope)}
    {native completion : Completion} (done : MixedBlockValidation.selectSprout sprout native = .ok completion) :
    SelectedCompletion native completion := by
  cases sprout with
  | none =>
    have same := Except.ok.inj (by simpa only [MixedBlockValidation.selectSprout_none] using done)
    subst completion
    exact .unchanged
  | some ready =>
    obtain ⟨current, trace, same⟩ := MixedBlockValidation.compareSprout_success done
    rw [same]
    exact .sprout ready.result current trace

theorem SelectedCompletion.sapling_eq {native completion : Completion}
    (selected : SelectedCompletion native completion) : completion.sapling = native.sapling := by
  cases selected <;> rfl

theorem SelectedCompletion.recovered_eq {native completion : Completion}
    (selected : SelectedCompletion native completion) : completion.recovered = native.recovered := by
  cases selected <;> rfl

theorem SelectedCompletion.ironwoodRecovered_eq {native completion : Completion}
    (selected : SelectedCompletion native completion) : completion.ironwoodRecovered = native.ironwoodRecovered := by
  cases selected <;> rfl

/-- All completion checks and the exact installed state, after the original
Sapling authorization jobs are discharged separately by the local checker. -/
structure LocalCompletion (blake : Blake2b256.Interpretation) (result : Accepted) : Prop where
  header : HeaderSource blake result.checked
  residual : ∃ native, SourceReceiptCompletion result.prepared (residualJobs result.checked.scope)
    result.receipts 0 native ∧ SelectedCompletion native result.completion
  combined : result.checked.combined.all (fun value => result.completion.blockCommitment == some value) = true
  installation : acceptPrepared result.prepared result.completion = .ok result.after
  transition : SourceCompletionRules result.prepared result.completion result.after
  saplingRecovery : SaplingRecovery.check result.commitments.projection result.prepared result.receipts
    result.completion.recovered = .ok ()
  ironwoodRecovery : IronwoodRecovery.check result.commitments.projection result.prepared result.receipts
    result.completion.ironwoodRecovered = .ok ()
  script : ScriptExecution.check blake result.commitments.projection result.prepared result.receipts = .ok ()
  joinSplit : ∃ inventory, JoinSplitPlan.check Sha256.hash blake result.prepared
    result.commitments.projection result.receipts = .ok inventory
  history : ∃ selected parent next,
    CheckedHistory.selectWindows result.prepared = .ok selected ∧
    CheckedHistory.planCompleted result.prepared selected result.completion result.checked.combined = .ok parent ∧
    Plan.eval blake parent = .ok next ∧ Plan.eval blake next = .ok (.ok result.after)
  noSaplingAttachments : ∀ receipt ∈ result.receipts,
    receipt.saplingV4Authorization = none ∧ receipt.saplingAuthorization = none

/-- Original-byte preparation and local authorization composed with the real
receipt fold, trees, and state. No native Sapling proof or signature verdict
is consumed by this relation. Other providers keep their separate contracts. -/
structure LocalSource (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    {keys : Keys} (accepted : LocalAccepted keys) : Prop extends LocalCompletion blake accepted.result where
  preparation : PreparedSource sha blake state cursor receivedAt accepted.result.checked.scope
  prepareBlock : Zcash.Validation.Historical.prepareBlock state accepted.result.commitments.projection.block
    receivedAt = .ok accepted.result.prepared
  authorization : checkLocal keys accepted.result.checked.scope = .ok accepted.authorization

private theorem attach_success {keys : Keys} {scope : MixedBlockValidation.Prepared}
    {inventory : LocalChecked keys scope}
    {finished : Except MixedBlockValidation.Error (MixedBlockValidation.BoundAccepted scope)}
    {accepted : LocalAccepted keys} (checked : checkLocal keys scope = .ok inventory)
    (done : attach inventory finished = .ok accepted) :
    finished.map Subtype.val = .ok accepted.result ∧
    checkLocal keys accepted.result.checked.scope = .ok accepted.authorization := by
  cases finished with
  | error error => simp [attach] at done
  | ok bound =>
    obtain ⟨result, rfl⟩ := bound
    have same := Except.ok.inj done
    cases same
    exact ⟨rfl, checked⟩

private theorem finishLocal_shared {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    MixedBlockValidation.finishFor .localOnly blake sinsemilla pedersen scope receipts sprout = .ok accepted.result ∧
    checkLocal keys accepted.result.checked.scope = .ok accepted.authorization := by
  cases checked : checkLocal keys scope with
  | error error => simp [finishLocal, checked, bind, Except.bind, Except.mapError] at done
  | ok inventory =>
    cases guard : sproutGuard scope receipts sprout with
    | error error => simp [finishLocal, checked, guard, bind, Except.bind, Except.mapError] at done
    | ok passed =>
      cases passed
      exact attach_success checked (by simpa [finishLocal, checked, guard, bind, Except.bind, Except.mapError] using done)

private theorem checkNoAttachment_sound {attachment : Receipt → Option α} {receipts : List Receipt}
    (checked : MixedBlockValidation.checkNoAttachment attachment receipts = .ok ())
    {receipt : Receipt} (present : receipt ∈ receipts) : attachment receipt = none := by
  unfold MixedBlockValidation.checkNoAttachment at checked
  split at checked
  next all =>
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all receipt present)
  next => contradiction

private theorem finishLocal_steps {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    accepted.result.checked.scope = scope ∧ accepted.result.receipts = receipts ∧
    LocalCompletion blake accepted.result ∧
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
      (SaplingTreeValidation.plan accepted.result.prepared accepted.result.commitments.projection) =
        .ok accepted.result.after.sapling.current := by
  let result := accepted.result
  obtain ⟨notes, parent, next, native, header, bound, returned, planned, built, chosen, history,
    first, last, tree, modern, script, v4, joinsplit⟩ :=
    MixedBlockValidation.finishFor_success_checks .localOnly blake scope receipts result (finishLocal_shared done).1
  obtain ⟨windows, _, folded, _, ironwood, sapling⟩ := MixedBlockValidation.planNotesFor_success planned
  have sameNative := (NoteTreeValidation.plan_success built).1
  have selected := selectSprout_sound chosen
  have stages : CheckedHistory.planCompleted result.prepared notes.selected result.completion
      result.checked.combined = .ok parent := by
    change CheckedHistory.planCompleted result.checked.scope.prepared _ _ _ = .ok parent
    exact CheckedHistory.mapError_ok.mp history
  obtain ⟨_, _, _, _, combined, _, _, _, _, _, installed⟩ :=
    CheckedHistory.planCompleted_success_stages stages first last
  have installation := (CheckedHistory.install_sound installed).2
  have effects := acceptPrepared_success_completion_effects _ _ _ installation
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, saplingInstalled, _⟩ := effects
  dsimp only [result] at bound returned selected saplingInstalled
  refine ⟨bound, returned, ⟨MixedBlockValidation.checkHeader_success_source blake scope result.checked header,
    ⟨native, ?_, selected⟩, combined, installation, acceptPrepared_success_completion_rules _ _ _ installation,
    ?_, ?_, ?_, ?_, ⟨notes.selected, parent, next, ?_, stages, first, last⟩, ?_⟩, ?_⟩
  · have complete := (CheckedHistory.readCompletionFor_ok folded).2.trans (congrArg Except.ok sameNative.symm)
    simpa only [Accepted.prepared, bound, returned, MixedBlockValidation.ReceiptMode.jobs] using
      completeReceipts_success_source_completion _ _ _ _ _ complete
  · simpa only [Accepted.commitments, Accepted.prepared, bound, returned, selected.recovered_eq, sameNative] using sapling
  · simpa only [Accepted.commitments, Accepted.prepared, bound, returned, selected.ironwoodRecovered_eq, sameNative]
      using ironwood
  · simpa only [Accepted.commitments, Accepted.prepared, bound, returned] using script
  · simpa only [Accepted.commitments, Accepted.prepared, bound, returned] using joinsplit
  · simpa only [Accepted.prepared, bound] using windows
  · intro receipt present
    rw [returned] at present
    exact ⟨checkNoAttachment_sound v4 present, checkNoAttachment_sound modern present⟩
  · simpa only [Accepted.prepared, Accepted.commitments, bound, saplingInstalled, selected.sapling_eq] using tree

/-- A local result installs the same checked completion it returns. -/
theorem finishLocal_acceptPrepared {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    acceptPrepared accepted.result.prepared accepted.result.completion = .ok accepted.result.after :=
  (finishLocal_steps done).2.2.1.installation

/-- Every residual receipt returned by pure local completion lacks both
native Sapling authorization attachments. -/
theorem finishLocal_noSaplingAttachments {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted)
    {receipt : Receipt} (present : receipt ∈ accepted.result.receipts) :
    receipt.saplingV4Authorization = none ∧ receipt.saplingAuthorization = none :=
  (finishLocal_steps done).2.2.1.noSaplingAttachments receipt present

/-- The local append computes the precise tree installed in the returned state. -/
theorem finishLocal_saplingTree {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
      (SaplingTreeValidation.plan accepted.result.prepared accepted.result.commitments.projection) =
        .ok accepted.result.after.sapling.current :=
  (finishLocal_steps done).2.2.2

theorem finishLocal_success_source {keys sha blake sinsemilla pedersen state cursor receivedAt scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (source : PreparedSource sha blake state cursor receivedAt scope)
    (prepared : prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    LocalSource sha blake state cursor receivedAt accepted := by
  obtain ⟨bound, _, completion, _⟩ := finishLocal_steps done
  exact ⟨completion, by simpa only [bound] using source,
    by simpa only [Accepted.commitments, Accepted.prepared, bound] using prepared,
    (finishLocal_shared done).2⟩

/-- The full original-byte entry point has no caller-supplied admission or
Sapling authorization premise. -/
theorem validateExactLocal_sound {keys sha blake sinsemilla pedersen state cursor receivedAt receipts accepted}
    (done : validateExactLocal keys sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok accepted) :
    LocalSource sha blake state cursor receivedAt accepted := by
  cases ready : MixedBlockValidation.prepare sha blake state cursor receivedAt with
  | error error => simp [validateExactLocal, ready, bind, Except.bind, Except.mapError] at done
  | ok scope =>
    have finished : finishLocal keys blake sinsemilla pedersen scope (receipts scope.prepared) = .ok accepted := by
      simpa [validateExactLocal, ready, bind, Except.bind, Except.mapError] using done
    exact finishLocal_success_source
      (MixedBlockValidation.prepare_success_source sha blake state cursor receivedAt scope ready)
      (MixedBlockValidation.prepare_success_preparation sha blake state cursor receivedAt scope ready) finished

private theorem receiptJobs_eq {prepared : Zcash.Validation.Historical.Prepared} {jobs receipts sigops completion}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completion) : receipts.map (·.job) = jobs := by
  induction jobs generalizing receipts sigops completion with
  | nil => cases receipts with | nil => rfl | cons => exact fold.elim
  | cons job jobs ih =>
    cases receipts with
    | nil => exact fold.elim
    | cons receipt receipts =>
      obtain ⟨shape, tail, recursive, _⟩ := fold
      exact (congrArg (· :: receipts.map (·.job)) shape.1.1).trans
        (congrArg (job :: ·) (ih recursive))

/-- This covers exact order, cardinality and binding. A fake or stray Sapling
receipt cannot be accepted, even when it announces a positive verdict. -/
theorem LocalCompletion.receiptJobs {blake result} (source : LocalCompletion blake result) :
    result.receipts.map (·.job) = residualJobs result.checked.scope := by
  obtain ⟨_, fold, _⟩ := source.residual
  exact receiptJobs_eq fold

theorem finishLocal_receiptJobs {keys blake sinsemilla pedersen scope receipts accepted}
    {sprout : Option (SproutReady scope)}
    (done : finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    receipts.map (·.job) = residualJobs scope := by
  obtain ⟨scopeEq, receiptsEq, completion, _⟩ := finishLocal_steps done
  simpa only [scopeEq, receiptsEq] using completion.receiptJobs

theorem LocalCompletion.noSaplingReceipt {blake result} (source : LocalCompletion blake result)
    {receipt : Receipt} (present : receipt ∈ result.receipts) : receipt.job.kind ≠ .sapling := by
  have member : receipt.job ∈ residualJobs result.checked.scope :=
    source.receiptJobs ▸ List.mem_map_of_mem present
  exact (Zcash.Validation.Historical.Prepared.mem_residualSaplingJobs.mp member).2

/-- Extend the interpreted history of the actual retained parent, using the
returned state's roots in the appended occurrence. -/
theorem LocalSource.historyStep {keys sha blake before cursor receivedAt} {accepted : LocalAccepted keys}
    (source : LocalSource sha blake before cursor receivedAt accepted)
    {blocks : List CheckedHistory.AcceptedOccurrence} (prior : CheckedHistory.HistoryOf blake blocks before) :
    CheckedHistory.HistoryOf blake (blocks ++ [⟨cursor.bytes.extract cursor.position cursor.limit,
      accepted.result.commitments.projection.block, before.height + 1,
      CheckedHistory.PoolRoots.ofState accepted.result.after⟩]) accepted.result.after := by
  obtain ⟨_, _, _, selected, plan, first, last⟩ := source.history
  have binding := source.preparation.binding
  have ancestry : CheckedHistory.HistoryOf blake blocks accepted.result.prepared.before := binding.1.symm ▸ prior
  have interpreted := CheckedHistory.planCompleted_epoch_step (cursor.bytes.extract cursor.position cursor.limit)
    ancestry selected plan first last
  simpa only [Accepted.prepared, Accepted.commitments, binding.1, binding.2.1] using interpreted

/-- An authorization refusal stops before any staged exchange, even when
the supplied residual receipt prefix is incomplete. -/
theorem finishLocalM_authorization_error [Monad m] {keys scope error}
    (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (receipts : List Receipt) (sprout : Option (SproutReady scope))
    (rejected : checkLocal keys scope = .error error) :
    finishLocalM keys exchange history notes sapling job noteJob scope receipts sprout =
      pure (.error (.authorization error)) := by
  simp only [finishLocalM, rejected]

/-- Absence of both attachments on the returned staged receipts follows
from the actual local guards, without trusting any primitive replies. -/
theorem finishLocalM_noSaplingAttachments {keys}
    (exchange : List Request → List Reply)
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    {job noteJob scope receipts} {accepted : LocalAccepted keys} {sprout : Option (SproutReady scope)}
    (done : finishLocalM (m := Id) keys exchange history notes sapling job noteJob scope receipts sprout = .ok accepted)
    {receipt : Receipt} (present : receipt ∈ accepted.result.receipts) :
    receipt.saplingV4Authorization = none ∧ receipt.saplingAuthorization = none := by
  cases checked : checkLocal keys scope with
  | error error => simp [finishLocalM, checked, pure] at done
  | ok inventory =>
    cases guard : sproutGuard scope receipts sprout with
    | error error => simp [finishLocalM, checked, guard, pure] at done
    | ok passed =>
      cases passed
      have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
      simp only [finishLocalM, checked, guard, mapId] at done
      have staged := (attach_success checked done).1
      obtain ⟨_, returned, modern, v4, _⟩ := MixedBlockValidation.finishForM_proofInputs .localOnly
        exchange history notes sapling job noteJob scope receipts accepted.result staged
      rw [returned] at present
      exact ⟨checkNoAttachment_sound v4 present, checkNoAttachment_sound modern present⟩
/-- Only the hash and tree transports needed by the shared completion need
truth premises; the same local authorization runs in both versions. -/
theorem finishLocalM_success_truthful (keys : Keys) (blake : Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, history call request = .ok replies → Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (notesTruth : NoteTreeStaged.Truthful sinsemilla notes)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (accepted : LocalAccepted keys)
    {sprout : Option (SproutReady scope)}
    (done : finishLocalM (m := Id) keys exchange history notes sapling job noteJob scope receipts sprout = .ok accepted) :
    finishLocal keys blake sinsemilla pedersen scope receipts sprout = .ok accepted := by
  have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
  cases checked : checkLocal keys scope with
  | error error => simp [finishLocalM, checked, pure] at done
  | ok inventory =>
    cases guard : sproutGuard scope receipts sprout with
    | error error => simp [finishLocalM, checked, guard, pure] at done
    | ok passed =>
      cases passed
      simp only [finishLocalM, checked, guard, mapId] at done
      have staged := (attach_success checked done).1
      have pureDone := MixedBlockValidation.finishForM_success_truthful .localOnly blake exchange truth history
        historyTruth notes notesTruth sapling saplingTruth job noteJob scope receipts accepted.result staged
      cases exec : MixedBlockValidation.finishBoundM (m := Id) .localOnly exchange history notes sapling
          job noteJob scope receipts sprout with
      | error error => simp [exec, attach] at done
      | ok bound =>
        cases computed : MixedBlockValidation.finishBound .localOnly blake sinsemilla pedersen scope receipts sprout with
        | error error => simp [MixedBlockValidation.finishFor, computed, Except.map] at pureDone
        | ok value =>
          have same : value = bound := Subtype.ext
            ((Except.ok.inj (by simpa only [MixedBlockValidation.finishFor, computed, Except.map] using pureDone)).trans
              (Except.ok.inj (by simpa only [exec, Except.map] using staged)).symm)
          simpa [finishLocal, checked, guard, bind, Except.bind, Except.mapError, computed, same, exec] using done

/-- Compose exact staged preparation with the actual staged local finisher. -/
theorem stagedLocal_success_source (keys : Keys) (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (exchange : List Request → List Reply)
    (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
    (truth : ∀ requests, Truthful blake requests (exchange requests))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, history call request = .ok replies → Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (notesTruth : NoteTreeStaged.Truthful sinsemilla notes)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (accepted : LocalAccepted keys)
    {sprout : Option (SproutReady scope)}
    (prepared : MixedBlockValidation.prepareExactM (m := Id) shaExchange exchange job state cursor receivedAt = .ok scope)
    (done : finishLocalM (m := Id) keys exchange history notes sapling job noteJob scope receipts sprout = .ok accepted) :
    LocalSource sha blake state cursor receivedAt accepted :=
  finishLocal_success_source
    (MixedBlockValidation.prepareExactM_success_source sha blake shaExchange exchange shaTruth truth job state
      planned count bound receivedAt scope prepared)
    (MixedBlockValidation.prepareExactM_success_preparation prepared)
    (finishLocalM_success_truthful keys blake exchange truth history historyTruth notes notesTruth
      sapling saplingTruth job noteJob scope receipts accepted done)

end Zcash.Validation.Historical.SaplingGroth16
