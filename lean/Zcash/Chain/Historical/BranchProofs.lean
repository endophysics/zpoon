module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Chain.Historical.BranchLedgerProofs
public import Zcash.Validation.Historical.SaplingGroth16.LocalFinishProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives

abbrev Certified (p : Interpreters) := BranchHistory p.sha p.blake p.sinsemilla p.pedersen
abbrev Extension (p : Interpreters) := Forward p.sha p.blake p.sinsemilla p.pedersen

def recorded {c x} (ok : Checked c x) : Edge :=
  ⟨c.generation + 1, x.source, c.active.state, ok.result⟩

/-- The checker used on the whole alternative has one interpretation. Only
successful calls need a refinement; refusal need not mean consensus invalidity. -/
def Refines (p : Interpreters) (check : Checker Id) : Prop :=
  ∀ c x ok, check c x = .ok ok → Observed p.sha p.blake p.sinsemilla p.pedersen (recorded ok)

theorem validate_refines (p : Interpreters) : Refines p (validate p) := by
  intro c x ok success
  obtain ⟨scope, ready, done⟩ := validate_steps success
  exact .pure ready done

/-- The exchanges available after Script capture must refine the same BLAKE
interpretation as preparation; the two tree meanings are not chosen afresh.
The resource premise is attached only to actual successful original plans. -/
theorem staged_observed {p : Interpreters} {backend : Backend Id} {c x} {ok : Checked c x}
    (success : validateM backend c x = .ok ok)
    {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bounded : MixedBlockCommitments.Staged.ResourceBound plan)
    (st : ∀ req, Sha256.Batch.Truthful p.sha req (backend.sha req))
    (bt : ∀ req, Blake2b256.Batch.Truthful p.blake req (backend.blake req))
    (truth : ∀ scope, prepareM backend c x.source = .ok scope →
      let a : Exchanges Id := backend.authorize scope x.receipts
      a.blake = backend.blake ∧
      (∀ call req replies, a.history call req = .ok replies → Blake2b256.Batch.Truthful p.blake [req] replies) ∧
      NoteTreeStaged.Truthful p.sinsemilla a.note ∧ SaplingTreeStaged.Truthful p.pedersen a.sapling) :
    Observed p.sha p.blake p.sinsemilla p.pedersen (recorded ok) := by
  obtain ⟨scope, ready, done⟩ := validateM_steps success
  obtain ⟨same, ht, nt, pt⟩ := truth scope ready
  dsimp only at done
  rw [same] at done
  exact .staged backend.sha backend.blake st bt _ ht _ nt _ pt backend.job _ planned count bounded ready done

/-- Local evidence at the exact installed edge. The two tree interpretations
are fixed by the selected checker, not by a post-publication witness choice. -/
def LocalObserved (p : Interpreters) (keys : SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ∃ accepted : SaplingGroth16.LocalAccepted keys,
    accepted.result = edge.result ∧
    SaplingGroth16.LocalSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
      edge.source.receivedAt accepted ∧
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine p.pedersen)
      (SaplingTreeValidation.plan edge.result.prepared edge.result.commitments.projection) =
        .ok edge.after.sapling.current

theorem validateLocal_source {keys p c x} {ok : Checked c x}
    (success : validateLocal keys p c x = .ok ok) : LocalObserved p keys (recorded ok) := by
  obtain ⟨scope, accepted, ready, done, same⟩ := validateLocal_steps success
  refine ⟨accepted, same, ?_, ?_⟩
  · exact SaplingGroth16.finishLocal_success_source
      (MixedBlockValidation.prepare_success_source _ _ _ _ _ scope ready)
      (MixedBlockValidation.prepare_success_preparation _ _ _ _ _ scope ready) done
  · simpa only [recorded, Edge.after, same] using SaplingGroth16.finishLocal_saplingTree done

theorem staged_local_source {p : Interpreters} {keys} {backend : Backend Id} {script localSprout c x}
    {ok : Checked c x} (success : validateLocalM keys backend script localSprout c x = .ok ok)
    {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bounded : MixedBlockCommitments.Staged.ResourceBound plan)
    (st : ∀ req, Sha256.Batch.Truthful p.sha req (backend.sha req))
    (bt : ∀ req, Blake2b256.Batch.Truthful p.blake req (backend.blake req))
    (truth : ∀ scope, prepareM backend c x.source = .ok scope →
      let a : Exchanges Id := backend.authorize scope x.receipts
      a.blake = backend.blake ∧
      (∀ call req replies, a.history call req = .ok replies → Blake2b256.Batch.Truthful p.blake [req] replies) ∧
      NoteTreeStaged.Truthful p.sinsemilla a.note ∧ SaplingTreeStaged.Truthful p.pedersen a.sapling) :
    LocalObserved p keys (recorded ok) := by
  obtain ⟨scope, sprout, accepted, ready, done, sameResult⟩ := validateLocalM_steps success
  obtain ⟨same, ht, nt, pt⟩ := truth scope ready
  dsimp only at done
  rw [same] at done
  let calls := backend.authorize scope x.receipts
  have pureDone := SaplingGroth16.finishLocalM_success_truthful keys p.blake backend.blake bt calls.history ht
    calls.note nt calls.sapling pt backend.job calls.noteJob scope calls.receipts accepted done
  refine ⟨accepted, sameResult, ?_, ?_⟩
  · exact SaplingGroth16.finishLocal_success_source
      (MixedBlockValidation.prepareExactM_success_source p.sha p.blake backend.sha backend.blake st bt
        backend.job c.active.state planned count bounded x.source.receivedAt scope ready)
      (MixedBlockValidation.prepareExactM_success_preparation ready) pureDone
  · simpa only [recorded, Edge.after, sameResult] using SaplingGroth16.finishLocal_saplingTree pureDone

theorem construction {p : Interpreters} {check : Checker Id} {c x} {ok : Checked c x}
    (sound : Refines p check) (certified : Certified p c.active) (success : check c x = .ok ok) :
    Journal p.sha p.blake (recorded ok) ∧ Certified p (install ok).active ∧
      (install ok).active.records = recorded ok :: c.active.records ∧
      (install ok).active.state = ok.result.after := by
  have observed := sound c x ok success
  exact ⟨journal_of_source observed.source, .step certified observed, rfl, rfl⟩

@[simp] theorem applicable_self (generation : Nat) (e : Edge) :
    applicable generation e.after e (handle generation e) = true := by
  simp [applicable, handle, ConsensusEq.refl]

theorem wrong_child {generation child key} {e : Edge} (wrong : ¬ ConsensusEq child e.after) :
    applicable generation child e key = false := by simp [applicable, sameState, wrong]

theorem wrong_generation {generation child e} {key : Handle} (wrong : key.generation ≠ generation) :
    applicable generation child e key = false := by simp [applicable, wrong]

theorem inverse {p c x} {ok : Checked c x} (success : validate p c x = .ok ok) :
    Journal p.sha p.blake (recorded ok) ∧
    undo (install ok).generation (install ok).active (handle (install ok).generation (recorded ok)) = .ok c.active ∧
    ConsensusEq (restore (recorded ok)) c.active.state := by
  refine ⟨journal_of_source (validate_refines p c x ok success).source, ?_, ConsensusEq.refl _⟩
  change undo _ ⟨(recorded ok).after, recorded ok :: c.active.records⟩ _ = _
  simp only [undo, applicable_self, ↓reduceIte]
  rfl

/-- A chronological source suffix is undone in reverse, never by inverting a
hash, changing a count, or finding the most recent equal root. -/
theorem Suffix.restore_all {base edges tip} (h : Suffix base edges tip) (generation : Nat) :
    rewind generation tip (edges.reverse.map (handle generation)) = .ok base := by
  induction h with
  | here => rfl
  | @next earlier parent issued source result _ ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    have applies : applicable generation result.after edge (handle generation edge) = true :=
      applicable_self generation edge
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, rewind, Zcash.Chain.Retained.rewind, undo]
    rw [ite_eq_left applies]
    exact ih

/-- The converse direction: successful selection from a certified path can
only give an actual cut of that same fixed history. -/
theorem rewind_cut {p : Interpreters} {generation tip keys base}
    (history : Certified p tip) (success : rewind generation tip keys = .ok base) :
    Certified p base ∧ ∃ edges, Extension p base edges tip ∧ edges.length = keys.length := by
  induction keys generalizing tip with
  | nil =>
    simp only [rewind, Zcash.Chain.Retained.rewind, Except.ok.injEq] at success
    subst tip
    exact ⟨history, [], .here, rfl⟩
  | cons key rest ih =>
    cases history with
    | genesis init => simp [rewind, Zcash.Chain.Retained.rewind, undo] at success
    | @step parent issued source result prior observed =>
      by_cases good : applicable generation result.after ⟨issued, source, parent.state, result⟩ key = true
      · simp only [rewind, Zcash.Chain.Retained.rewind, undo, good, ↓reduceIte] at success
        obtain ⟨certified, edges, path, length⟩ := ih prior success
        exact ⟨certified, _, .next path observed, by simp [length]⟩
      · simp [rewind, Zcash.Chain.Retained.rewind, undo, good] at success

/-- The source sequence is chronological and its occurrences keep the actual
buffers and receipt times, including repeated transaction identifiers. -/
theorem rebuild_history {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {base earlier progress blocks result} {work : Controller} (path : Extension p base earlier work.active)
    (success : rebuildM check work progress blocks = .ok result) :
    ∃ later, Extension p base (earlier ++ later) result.active ∧
      later.map Edge.source = blocks.map Candidate.source ∧
      result.generation = work.generation + blocks.length := by
  induction blocks generalizing earlier work progress with
  | nil =>
    change Except.ok work = _ at success
    cases success
    exact ⟨[], by simpa using path, rfl, rfl⟩
  | cons x rest ih =>
    cases h : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] at success
    | ok accepted =>
      have tail : rebuildM check (install accepted) (progress + 1) rest = .ok result := by
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] using success
      have next : Extension p base (earlier ++ [recorded accepted]) (install accepted).active :=
        .next path (sound work x accepted h)
      obtain ⟨later, built, sources, gen⟩ := ih next tail
      exact ⟨recorded accepted :: later, by simpa using built, by simp [sources, recorded],
        by simp only [install, List.length_cons] at gen ⊢; omega⟩

/-- A successful atomic switch gives the retained prefix and a new original
history, not an arbitrary set of after-images. This is the same cut to which
the fixed-tree, inventory and monetary results apply. -/
theorem switch_success {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {c : Controller} {keys blocks} (history : Certified p c.active)
    (success : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published
    Certified p next.active ∧ c.generation < next.generation ∧
    ∃ base old fresh, Certified p base ∧ Extension p base old c.active ∧
      Extension p base fresh next.active ∧ fresh.map Edge.source = blocks.map Candidate.source := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at success
  | ok base =>
    obtain ⟨certified, old, discarded, _⟩ := rewind_cut history cut
    cases h : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, h, settle, Zcash.Chain.Retained.settle] at success
    | ok result =>
      obtain ⟨fresh, built, sources, gen⟩ := rebuild_history sound (base := base) .here h
      simp only [List.nil_append] at built
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, h, settle, Zcash.Chain.Retained.settle]
      split <;> refine ⟨built.history certified, ?_, base, old, fresh, certified, discarded, built, sources⟩ <;>
        simp only [retire] at * <;> omega

/-- Attach an edge predicate to the exact chronological suffix that was
actually installed, without requiring the removed native Sapling verdict. -/
theorem rebuild_suffix {check : Checker Id} {observed : Edge → Prop}
    (sound : ∀ c x (ok : Checked c x), check c x = .ok ok → observed (recorded ok))
    {base earlier progress blocks result} {work : Controller} (path : Suffix base earlier work.active)
    (success : rebuildM check work progress blocks = .ok result) :
    ∃ later, Suffix base (earlier ++ later) result.active ∧
      later.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ later, observed edge := by
  induction blocks generalizing earlier work progress with
  | nil =>
    change Except.ok work = _ at success
    cases success
    exact ⟨[], by simpa using path, rfl, by simp⟩
  | cons x rest ih =>
    cases h : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] at success
    | ok accepted =>
      have tail : rebuildM check (install accepted) (progress + 1) rest = .ok result := by
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] using success
      have next : Suffix base (earlier ++ [recorded accepted]) (install accepted).active := .next path
      obtain ⟨later, built, sources, checked⟩ := ih next tail
      refine ⟨recorded accepted :: later, by simpa using built, by simp [sources, recorded], ?_⟩
      intro edge member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact sound work x accepted h
      · exact checked edge inTail

/-- Only successfully checked private work becomes a new suffix. A caller
may supply a staged refinement to this theorem, but never a replacement
result or an authorization witness detached from the checker invocation. -/
theorem switch_observed_suffix {check : Checker Id} {observed : Edge → Prop}
    (sound : ∀ c x (ok : Checked c x), check c x = .ok ok → observed (recorded ok))
    {c : Controller} {keys blocks}
    (success : (switchM check c keys blocks).failure = none) :
    ∃ base fresh, rewind c.generation c.active keys = .ok base ∧
      Suffix base fresh (switchM check c keys blocks).published.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, observed edge := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at success
  | ok base =>
    cases h : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, h, settle, Zcash.Chain.Retained.settle] at success
    | ok result =>
      obtain ⟨fresh, built, sources, checked⟩ := rebuild_suffix sound (base := base) .here h
      simp only [List.nil_append] at built
      refine ⟨base, fresh, rfl, ?_, sources, checked⟩
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, h, settle, Zcash.Chain.Retained.settle]
      split <;> exact built

theorem switchLocal_source {p : Interpreters} {localKeys c keys blocks}
    (success : (switchM (validateLocal localKeys p) c keys blocks).failure = none) :
    ∃ base fresh, rewind c.generation c.active keys = .ok base ∧
      Suffix base fresh (switchM (validateLocal localKeys p) c keys blocks).published.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, LocalObserved p localKeys edge :=
  switch_observed_suffix (fun _ _ _ h => validateLocal_source h) success

/-- Independent replay judgement: success of the original validator at each
step, with the exact receipt vector and context, but no controller or journal. -/
inductive Replay (p : Interpreters) : State → List Candidate → State → Prop where
  | nil : Replay p state [] state
  | cons {x : Candidate} : MixedBlockValidation.validateExact p.sha p.blake p.sinsemilla p.pedersen before
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt (fun _ => x.receipts) = .ok result →
      Replay p result.after rest final → Replay p before (x :: rest) final

theorem replay_equivalence {p work progress blocks result target}
    (success : rebuildM (m := Id) (validate p) work progress blocks = .ok result)
    (source : Replay p work.active.state blocks target) : result.active.state = target := by
  induction blocks generalizing work progress with
  | nil =>
    change Except.ok work = _ at success
    cases success
    cases source
    rfl
  | cons x rest ih =>
    cases h : validate p work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] at success
    | ok ok =>
      obtain ⟨scope, ready, done⟩ := validate_steps h
      cases source with
      | cons direct tail =>
        simp [MixedBlockValidation.validateExact, ready, done, bind, Except.bind] at direct
        cases direct
        apply ih (work := install ok) (progress := progress + 1) _ tail
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] using success

/-- Starting with the retained common cut, the published alternative is
exactly the endpoint of a separate original-buffer validation, including
the empty suffix. No branch selection or validator completeness premise. -/
theorem switch_replay {p : Interpreters} {c : Controller} {base old blocks target}
    (cut : Suffix base old c.active) (replay : Replay p base.state blocks target)
    (success : (switchBranch p c (old.reverse.map (handle c.generation)) blocks).failure = none) :
    (switchBranch p c (old.reverse.map (handle c.generation)) blocks).published.active.state = target := by
  have restored := cut.restore_all c.generation
  cases h : rebuildM (m := Id) (validate p) ⟨base, c.generation⟩ 0 blocks with
  | error e => simp only [switchBranch, switchM, Zcash.Chain.Retained.switchM, restored, bind, pure, h, settle, Zcash.Chain.Retained.settle, reduceCtorEq] at success
  | ok result =>
    have same := replay_equivalence h replay
    simp only [switchBranch, switchM, Zcash.Chain.Retained.switchM, restored, bind, pure, h, settle, Zcash.Chain.Retained.settle]
    split <;> exact same

theorem atomic_failure {check : Checker Id} {c keys blocks}
    (failed : (switchM check c keys blocks).failure ≠ none) :
    (switchM check c keys blocks).published.active = c.active := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure, retire]
  | ok base =>
    cases h : rebuildM check ⟨base, c.generation⟩ 0 blocks <;>
      simp [switchM, Zcash.Chain.Retained.switchM, cut, h, bind, pure, settle, Zcash.Chain.Retained.settle] at failed ⊢

theorem stale_resume {check : Checker Id} {c : Controller} {plan : Pending} {live}
    (old : plan.generation ≠ c.generation) :
    resumeM check c plan live = ⟨retire c, some .stale, 0⟩ := by
  simp [resumeM, current, old, pure]

open Zcash.Primitives.Historical (Job) in
theorem retry_only {c : Controller} {plan : Pending} {live : LiveCompletion} {mode} {wire : List Job → List Job}
    (check : Checker Id) (fresh : current c plan live.owner live.response.source = true)
    (gap : live.response.receipts.length < (wire plan.jobs).length)
    (positive : live.response.receipts.all (·.ok) = true) :
    (resumeM check c plan live mode wire).published =
      if covered (live.response.receipts.map (·.job)) (wire plan.jobs) then c else retire c := by
  cases h : covered (live.response.receipts.map (·.job)) (wire plan.jobs) <;>
    simp [resumeM, fresh, h, gap, positive, pure]

open Zcash.Primitives.Historical (Job) in
theorem terminal_checked {c : Controller} {plan : Pending} {live : LiveCompletion} {mode} {wire : List Job → List Job}
    (check : Checker Id) (fresh : current c plan live.owner live.response.source = true)
    (associated : covered (live.response.receipts.map (·.job)) (wire plan.jobs) = true)
    (negative : live.response.receipts.all (·.ok) = false) :
    resumeM check c plan live mode wire = releaseLive c plan (switchM check c [] [live.response]) mode := by
  simp [resumeM, fresh, associated, negative, pure, bind]

theorem healthy_after_failure {check : Checker Id} {c keys blocks x}
    (failed : (switchM check c keys blocks).failure ≠ none)
    {ok : Checked (switchM check c keys blocks).published x}
    (accepted : check (switchM check c keys blocks).published x = .ok ok) :
    (switchM check c keys blocks).published.active = c.active ∧
    switchM check (switchM check c keys blocks).published [] [x] = ⟨install ok, none, 1⟩ := by
  refine ⟨atomic_failure failed, ?_⟩
  simp only [switchM, Zcash.Chain.Retained.switchM, rewind, Zcash.Chain.Retained.rewind, rebuildM, Zcash.Chain.Retained.rebuildM, bind, pure, settle, Zcash.Chain.Retained.settle] at accepted ⊢
  rw [accepted]
  rfl

/-- Exactly the scopes handed to the sequential checker. The failing call is
included; a later call exists only after a real success on the preceding one. -/
inductive Issued (check : Checker Id) : Controller → List Candidate → Controller → Candidate → Prop where
  | here : Issued check work (x :: rest) work x
  | next {work x} {ok : Checked work x} : check work x = .ok ok →
      Issued check (install ok) rest scope input → Issued check work (x :: rest) scope input

/-- The first unused generation after an attempt, before the special handling
of an empty replacement. It depends on actual checks, not requested length. -/
def nextUnused : Except Stop Controller → Nat
  | .error stop => stop.issued + 1
  | .ok work => work.generation

theorem rebuild_monotone (check : Checker Id) (work : Controller) (progress : Nat)
    (blocks : List Candidate) :
    work.generation ≤ nextUnused (rebuildM check work progress blocks) := by
  induction blocks generalizing work progress with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    cases h : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind]
      exact Nat.le_trans (Nat.le_succ _) (ih (install ok) (progress + 1))

theorem Issued.bound {check work blocks scope x} (issued : Issued check work blocks scope x)
    (progress : Nat) :
    scope.generation < nextUnused (rebuildM check work progress blocks) := by
  induction issued generalizing progress with
  | @here work x rest =>
    cases h : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind]
      exact rebuild_monotone check (install ok) (progress + 1) rest
  | next h _ ih =>
    simpa only [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind] using ih (progress + 1)

theorem issued_before_publication {check : Checker Id} {c : Controller} {keys blocks base scope x}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued check ⟨base, c.generation⟩ blocks scope x) :
    scope.generation < (switchM check c keys blocks).published.generation := by
  have bound := issued.bound 0
  cases h : rebuildM check ⟨base, c.generation⟩ 0 blocks with
  | error stop =>
    rw [h] at bound
    simpa only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind, settle, Zcash.Chain.Retained.settle, nextUnused] using bound
  | ok work =>
    rw [h] at bound
    change scope.generation < work.generation at bound
    simp only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind, settle, Zcash.Chain.Retained.settle]
    split
    · exact Nat.lt_succ_of_lt bound
    · exact bound

theorem switch_fresh (check : Checker Id) (c : Controller) (keys : List Handle) (blocks : List Candidate) :
    c.generation < (switchM check c keys blocks).published.generation := by
  cases cut : rewind c.generation c.active keys with
  | error reason => simp [switchM, Zcash.Chain.Retained.switchM, cut, retire, pure]
  | ok base =>
    cases blocks with
    | nil => simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuildM, Zcash.Chain.Retained.rebuildM, settle, Zcash.Chain.Retained.settle, retire, pure, bind]
    | cons x rest =>
      exact issued_before_publication (check := check) (blocks := x :: rest)
        (scope := ⟨base, c.generation⟩) (x := x) cut .here

theorem resume_monotone (check : Checker Id) (c : Controller) (plan : Pending) (live : LiveCompletion) :
    c.generation ≤ (resumeM check c plan live).published.generation := by
  have newer := Nat.le_of_lt (switch_fresh check c [] [live.response])
  simp only [resumeM, pure, bind]
  split <;> try exact Nat.le_succ _
  split <;> try exact Nat.le_succ _
  split <;> try exact Nat.le_refl _
  generalize switchM check c [] [live.response] = answer at *
  simp only [releaseLive]
  split
  · split
    · split <;> first | exact newer | simp [retire]
    · simp [retire]
  · exact newer

/-- Finite future of a published session. Preparation, snapshots and a live
coverage retry may keep the controller. A new session is not a transition. -/
inductive Reachable : Controller → Controller → Prop where
  | refl : Reachable c c
  | switch {c d} (check : Checker Id) (keys blocks) : Reachable c d →
      Reachable c (switchM check d keys blocks).published
  | detachAt {c d} (keys) : Reachable c d → Reachable c (detach d keys).published
  | resume {c d} (check : Checker Id) (plan live) : Reachable c d →
      Reachable c (resumeM check d plan live).published
  | refuse {c d} : Reachable c d → Reachable c (retire d)

theorem Reachable.monotone {c later} (steps : Reachable c later) : c.generation ≤ later.generation := by
  induction steps with
  | refl => exact Nat.le_refl _
  | switch check keys blocks _ ih => exact Nat.le_trans ih (Nat.le_of_lt (switch_fresh check _ keys blocks))
  | detachAt keys _ ih =>
    unfold detach
    split <;> exact Nat.le_trans ih (Nat.le_succ _)
  | resume check plan live _ ih => exact Nat.le_trans ih (resume_monotone check _ plan live)
  | refuse _ ih => exact Nat.le_trans ih (Nat.le_succ _)

/-- Even when the first part of the attempted suffix exactly reconstructed
the old tip, *every* preparation from that attempt is permanently stale.
The owner embedded in its response also fails against a fresh pending slot. -/
theorem abandoned_rejected {check laterCheck : Checker Id} {c : Controller} {keys blocks base scope x}
    {backend : Backend Id} {prepared later} (replacement : Pending) (response : Candidate)
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued check ⟨base, c.generation⟩ blocks scope x)
    (_prepared : prepareM backend scope x.source = .ok prepared)
    (failed : (switchM check c keys blocks).failure ≠ none)
    (future : Reachable (switchM check c keys blocks).published later) :
    let plan := pending scope x.source prepared
    let live : LiveCompletion := ⟨scope.generation, response⟩
    (switchM check c keys blocks).published.active = c.active ∧ scope.generation < later.generation ∧
    resumeM laterCheck later plan live = ⟨retire later, some .stale, 0⟩ ∧
    resumeM laterCheck later replacement live = ⟨retire later, some .stale, 0⟩ := by
  have old := Nat.lt_of_lt_of_le (issued_before_publication cut issued) future.monotone
  refine ⟨atomic_failure failed, old, stale_resume (Nat.ne_of_lt old), ?_⟩
  by_cases same : replacement.generation = later.generation
  · simp [resumeM, current, same, Nat.ne_of_lt old, pure]
  · exact stale_resume same

end Zcash.Chain.Historical.Branch
