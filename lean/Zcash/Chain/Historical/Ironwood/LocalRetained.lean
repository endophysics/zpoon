module

public import Zcash.Chain.Historical.SelectionProofs
public import Zcash.Chain.Historical.BranchLedgerProofs
public import Zcash.Validation.Historical.Ironwood.LocalFinishProofs
import all Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Selection Zcash.Chain.Historical.PoolLedger

/-- Resource and primitive assumptions of the actual staged checker, applied
to the original preparation and the actual post-Script exchange bundle. -/
structure LocalProofExchanges (p : Interpreters) (backend : Backend Id) : Prop where
  sha : ∀ reqs, Sha256.Batch.Truthful p.sha reqs (backend.sha reqs)
  blake : ∀ reqs, Blake2b256.Batch.Truthful p.blake reqs (backend.blake reqs)
  bounds : ∀ c (x : Candidate) scope, prepareM backend c x.source = .ok scope →
    ∃ plan, MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan
  completion : ∀ c (x : Candidate) scope, prepareM backend c x.source = .ok scope →
    let calls : Exchanges Id := backend.authorize scope x.receipts
    (∀ reqs, Blake2b256.Batch.Truthful p.blake reqs (calls.blake reqs)) ∧
    (∀ call req replies, calls.history call req = .ok replies → Blake2b256.Batch.Truthful p.blake [req] replies) ∧
    NoteTreeStaged.Truthful p.sinsemilla calls.note ∧ SaplingTreeStaged.Truthful p.pedersen calls.sapling

/-- The actual installed edge retains the full result of the same selected
finisher, with both tree interpretations fixed by the retained path. -/
def LocalProofObserved (p : Interpreters) (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ∃ out : Finished check, out.result = edge.result ∧
    out.Completed mode keys p.sha p.blake p.sinsemilla p.pedersen
      edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt

theorem LocalProofObserved.checks {p check mode keys edge}
    (seen : LocalProofObserved p check mode keys edge) :
    MixedBlockValidation.InstalledChecks p.blake p.sinsemilla p.pedersen edge.result := by
  obtain ⟨_, same, done⟩ := seen
  simpa only [same] using done.checks

/-- Read the original bytes, exact result, and the proof inventory actually
returned to the worker before publication. -/
theorem validateLocalProofsM_completed {p backend check mode keys script localSprout c x}
    {ok : Checked c x} (contracts : LocalProofExchanges p backend)
    (success : validateLocalProofsM check mode keys backend script localSprout c x = .ok ok) :
    ∃ (out : Finished check) (same : out.result = ok.result),
      ok.localAuthorization = same ▸ out.sapling ∧
      ok.localAction = same ▸ (out.action.map (⟨check, ·⟩)) ∧
      out.Completed mode keys p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt := by
  obtain ⟨scope, sprout, _, out, prepared, _, finished, same, localSapling, localAction⟩ :=
    validateLocalProofsM_steps success
  obtain ⟨plan, planned, count, bound⟩ := contracts.bounds c x scope prepared
  obtain ⟨bt, ht, nt, st⟩ := contracts.completion c x scope prepared
  let calls := backend.authorize scope x.receipts
  have pureDone := finishLocalProofsM_success_truthful calls.blake bt calls.history ht calls.note nt calls.sapling st finished
  exact ⟨out, same, localSapling, localAction, finishLocalProofs_completed
    (MixedBlockValidation.prepareExactM_success_source p.sha p.blake backend.sha backend.blake contracts.sha
      contracts.blake backend.job c.active.state planned count bound x.source.receivedAt scope prepared)
    (MixedBlockValidation.prepareExactM_success_preparation prepared) pureDone⟩

theorem validateLocalProofsM_source {p backend check mode keys script localSprout c x}
    {ok : Checked c x} (contracts : LocalProofExchanges p backend)
    (success : validateLocalProofsM check mode keys backend script localSprout c x = .ok ok) :
    ∃ (out : Finished check) (same : out.result = ok.result),
      ok.localAction = same ▸ (out.action.map (⟨check, ·⟩)) ∧
      out.Source mode keys p.sha p.blake c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt := by
  obtain ⟨out, same, _, attached, completed⟩ := validateLocalProofsM_completed contracts success
  exact ⟨out, same, attached, completed.source⟩

theorem validateLocalProofsM_observed {p backend check mode keys script localSprout c x}
    {ok : Checked c x} (contracts : LocalProofExchanges p backend)
    (success : validateLocalProofsM check mode keys backend script localSprout c x = .ok ok) :
    LocalProofObserved p check mode keys (recorded ok) := by
  obtain ⟨out, same, _, _, completed⟩ := validateLocalProofsM_completed contracts success
  exact ⟨out, same, completed⟩

/-- Keep a certified common prefix and then extend only by successful
checks of the selected mode. No independent native observation is required
of the locally checked suffix. -/
inductive RetainedProofs (p : Interpreters) (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) : Path → Prop where
  | common : Certified p path → RetainedProofs p check mode keys path
  | step {parent issued source result} : RetainedProofs p check mode keys parent →
      LocalProofObserved p check mode keys ⟨issued, source, parent.state, result⟩ →
      RetainedProofs p check mode keys ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem RetainedProofs.spine {p check mode keys path} (retained : RetainedProofs p check mode keys path) :
    ∃ start edges, Suffix ⟨start, []⟩ edges path := by
  induction retained with
  | common history => exact history.spine
  | step _ _ ih =>
    obtain ⟨start, edges, spine⟩ := ih
    exact ⟨start, _, .next spine⟩

theorem RetainedProofs.rewind {p check mode keys path generation handles base}
    (retained : RetainedProofs p check mode keys path) (success : rewind generation path handles = .ok base) :
    RetainedProofs p check mode keys base := by
  induction handles generalizing path with
  | nil => exact (Except.ok.inj success) ▸ retained
  | cons handle rest ih =>
    cases retained with
    | common prefixHistory => exact .common (rewind_cut prefixHistory success).1
    | @step parent issued input result prior seen =>
      by_cases good : applicable generation result.after ⟨issued, input, parent.state, result⟩ handle = true
      · simp only [Branch.rewind, undo, good, ↓reduceIte] at success
        exact ih prior success
      · simp [Branch.rewind, undo, good] at success

theorem Suffix.localProofs {p check mode keys base fresh tip} (suffix : Suffix base fresh tip)
    (common : RetainedProofs p check mode keys base)
    (checked : ∀ edge ∈ fresh, LocalProofObserved p check mode keys edge) :
    RetainedProofs p check mode keys tip := by
  induction suffix with
  | here => exact common
  | @next earlier parent issued source result _ ih =>
    exact .step (ih fun edge mem => checked edge (List.mem_append_left _ mem)) (checked _ (by simp))

theorem switchLocalProofs_history {p verifier mode keys backend script localSprout c handles blocks}
    (contracts : LocalProofExchanges p backend) (before : RetainedProofs p verifier mode keys c.active)
    (success : (switchM (validateLocalProofsM verifier mode keys backend script localSprout) c handles blocks).failure = none) :
    let next := (switchM (validateLocalProofsM verifier mode keys backend script localSprout) c handles blocks).published.active
    RetainedProofs p verifier mode keys next ∧
      ∃ base fresh, rewind c.generation c.active handles = .ok base ∧ Suffix base fresh next ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, LocalProofObserved p verifier mode keys edge := by
  obtain ⟨base, fresh, cut, suffix, originals, checked⟩ := switch_observed_suffix
    (fun _ _ _ done => validateLocalProofsM_observed contracts done) success
  exact ⟨suffix.localProofs (before.rewind cut) checked, base, fresh, cut, suffix, originals, checked⟩

theorem RetainedProofs.invariant {p check mode keys path} (retained : RetainedProofs p check mode keys path) :
    StateInvariant path.state := by
  induction retained with
  | common certificate => exact Zcash.Chain.Historical.acceptedHistory_stateInvariant _ certificate.ledgerEpoch.1
  | step _ observed ih =>
    obtain ⟨out, same, source⟩ := observed
    simpa only [same] using source.source.invariant ih

theorem RetainedProofs.history {p check mode keys path} (retained : RetainedProofs p check mode keys path) :
    CheckedHistory.HistoryOf p.blake (occurrences path) path.state := by
  induction retained with
  | common certificate => exact certificate.ledgerEpoch.2.1
  | step _ observed ih =>
    obtain ⟨out, same, source⟩ := observed
    simpa [same, occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append,
      ByteArray.extract_zero_size] using source.source.extendHistory ih

theorem RetainedProofs.work {p check mode keys path} (retained : RetainedProofs p check mode keys path) :
    SourceTotal path path.state.chainWork := by
  induction retained with
  | common certified => exact stored_total certified
  | @step parent issued input result _ observed ih =>
    obtain ⟨out, same, h⟩ := observed
    cases same
    have bound := h.source.preparation.binding
    obtain ⟨_, _, ⟨_, _, _, _, _, canonical, _⟩⟩ := h.source.preparation.admission.header
    obtain ⟨target, decoded, _⟩ := canonical
    change Zcash.Header.Compact.decodeCompact out.result.commitments.projection.block.nBits = some target at decoded
    have hw : Zcash.Header.Compact.workFor out.result.prepared.block.nBits = some (2 ^ 256 / (target + 1)) := by
      rw [show out.result.prepared.block = out.result.commitments.projection.block from bound.2.1]
      simp [Zcash.Header.Compact.workFor, decoded]
    obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := h.source.transition
    have score := effects.2.2.2.1
    change out.result.after.chainWork = out.result.prepared.before.chainWork +
      (Zcash.Header.Compact.workFor out.result.prepared.block.nBits).getD 0 at score
    rw [show out.result.prepared.before = parent.state from bound.1, hw] at score
    change SourceTotal _ out.result.after.chainWork
    rw [score]
    exact .step ih ((Zcash.Header.Compact.workFor_eq_some_iff _ _).mp hw)

/-- Proof rejection (or another failed private continuation) cannot publish
any prefix of that attempt. An independently successful following attempt
installs only its own result, from the unchanged parent. -/
theorem localProofs_healthyAfterFailure {p check mode keys backend script localSprout c handles blocks x}
    (contracts : LocalProofExchanges p backend) (before : RetainedProofs p check mode keys c.active)
    (failed : (switchM (validateLocalProofsM check mode keys backend script localSprout) c handles blocks).failure ≠ none)
    {ok : Checked (switchM (validateLocalProofsM check mode keys backend script localSprout) c handles blocks).published x}
    (success : validateLocalProofsM check mode keys backend script localSprout
      (switchM (validateLocalProofsM check mode keys backend script localSprout) c handles blocks).published x = .ok ok) :
    (switchM (validateLocalProofsM check mode keys backend script localSprout) c handles blocks).published.active = c.active ∧
      RetainedProofs p check mode keys (install ok).active := by
  obtain ⟨kept, done⟩ := healthy_after_failure failed success
  have retained : RetainedProofs p check mode keys
      (switchM (validateLocalProofsM check mode keys backend script localSprout) c handles blocks).published.active :=
    kept.symm ▸ before
  have succeeded := (switchLocalProofs_history contracts retained (handles := []) (blocks := [x]) (by rw [done])).1
  rw [done] at succeeded
  exact ⟨kept, succeeded⟩

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood

/-- Taking a contender through the actual checker extends its owning parent's
certificate; it does not ask for a parallel native acceptance of the edge. -/
theorem completeLocalProofs {p verifier mode keys backend script localSprout s rank attempt parent candidate}
    {ok : Checked parent candidate} (contracts : LocalProofExchanges p backend)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p verifier mode keys tip.path)
    (ready : checkedAt s rank attempt = .ok (parent, candidate))
    (checked : validateLocalProofsM verifier mode keys backend script localSprout parent candidate = .ok ok) :
    ∀ tip ∈ (completeM (validateLocalProofsM verifier mode keys backend script localSprout) s rank attempt).1.tips,
      RetainedProofs p verifier mode keys tip.path := by
  have completed := (complete_success ready checked).2.1
  obtain ⟨_, _, _, original, prior, _, same, _, _⟩ := checkedAt_info ready
  intro tip member
  rw [completed] at member
  rcases List.mem_cons.mp member with rfl | earlier
  · have retained : RetainedProofs p verifier mode keys parent.active := by
      cases same
      exact contenders original prior
    exact .step retained (validateLocalProofsM_observed contracts checked)
  · exact contenders tip earlier

/-- Native proof provenance is not needed to compare work. Every retained
contender's score is derived from its accepted header ancestry; tie-breaking
is over the declared eligible set. -/
theorem greatest_of_work {s : Book} {t : Tip}
    (stored : ∀ u ∈ s.tips, SourceTotal u.path u.path.state.chainWork)
    (selected : winner s = some t) : Greatest s.tips s.limits s.current.active t :=
  greatest_of_eligible_work (fun _ mem => stored _ (eligible_iff.mp mem).1) selected

/-- Actual successful publication uses the selected contender's parent, exact
chronological replacement and newly checked proof inventories. It neither
installs the stored contender nor reuses a stored verifier verdict. -/
theorem publishLocalProofs {p verifier mode keys backend script localSprout s ticketKey}
    (contracts : LocalProofExchanges p backend)
    (before : RetainedProofs p verifier mode keys s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p verifier mode keys tip.path)
    (published : (publish (validateLocalProofsM verifier mode keys backend script localSprout) s ticketKey).status = .published) :
    let next := (publish (validateLocalProofsM verifier mode keys backend script localSprout) s ticketKey).book.current.active
    RetainedProofs p verifier mode keys next ∧
      ∃ tip base fresh, ticketKey = ticket s tip ∧ Greatest s.tips s.limits s.current.active tip ∧ Matches next tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh next ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        ∀ edge ∈ fresh, LocalProofObserved p verifier mode keys edge := by
  let check := validateLocalProofsM verifier mode keys backend script localSprout
  have live : plan s = .ok ticketKey := by
    apply Classical.byContradiction
    intro miss
    rw [stale (check := check) miss] at published
    contradiction
  obtain ⟨tip, chosen, owned, ran⟩ := bound (check := check) live
  rw [ran] at published ⊢
  obtain ⟨done, matched, installed⟩ := finish_success published
  obtain ⟨history, base, fresh, cut, suffix, originals, checked⟩ := switchLocalProofs_history contracts before done
  rw [installed]
  exact ⟨history, tip, base, fresh, owned, greatest_of_work (fun _ mem => (contenders _ mem).work)
    (nomination chosen).1, matched, cut, suffix, originals, checked⟩

end Zcash.Chain.Historical.Selection
