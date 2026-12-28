module

public import Zcash.Chain.Historical.SproutExec
public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Validation.Historical.ConcreteSproutHistoryProofs
import all Zcash.Chain.Historical.SproutExec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation (SproutAcceptedSource SproutParentInterprets)

/-- The selected checker is bound to the exact original block, prior state,
receipt vector used by completion, and chosen local Script profile. This is
not a claim about whether a particular provider supports all historical jobs. -/
def SproutCheckerRefines (p : Interpreters) (script : ScriptLocal.Profile) (check : Checker Id) : Prop :=
  ∀ c x accepted, check c x = .ok accepted →
    SproutAcceptedSource p.sha p.blake c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩
      x.source.receivedAt accepted.result ∧ script.check accepted.result.receipts = true

theorem validateSprout_refines (p : Interpreters) (script : ScriptLocal.Profile) :
    SproutCheckerRefines p script (validateSprout p script) := by
  intro c x accepted done
  cases p₀ : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt with
  | error e => simp [validateSprout, p₀, Except.mapError, bind, Except.bind] at done
  | ok scope =>
    cases p₁ : MixedBlockValidation.prepareSprout scope with
    | error e => simp [validateSprout, p₀, p₁, Except.mapError, bind, Except.bind] at done
    | ok ready =>
      by_cases scriptOk : script.check x.receipts = true
      · cases finish : MixedBlockValidation.finishSprout p.blake p.sinsemilla p.pedersen scope ready x.receipts with
        | error e => simp [validateSprout, p₀, p₁, scriptOk, finish, Except.mapError, bind, Except.bind] at done
        | ok value =>
          simp [validateSprout, p₀, p₁, scriptOk, finish, Except.mapError, bind, Except.bind, pure, Except.pure] at done
          cases Except.ok.inj done
          have source := MixedBlockValidation.prepare_success_source p.sha p.blake c.active.state
            ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope p₀
          have preparation := MixedBlockValidation.prepare_success_preparation p.sha p.blake c.active.state
            ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope p₀
          exact ⟨MixedBlockValidation.finishSprout_source source preparation finish,
            (MixedBlockValidation.finishSprout_installed finish).receiptsEq.symm ▸ scriptOk⟩
      · simp [validateSprout, p₀, p₁, scriptOk, Except.mapError, bind, Except.bind] at done

theorem validateSproutM_steps {backend : Backend Id} {script c x} {accepted : Checked c x}
    (done : validateSproutM backend script c x = .ok accepted) :
    ∃ (scope : MixedBlockValidation.Prepared) (ready : MixedBlockValidation.SproutReady scope),
      prepareM backend c x.source = .ok scope ∧ MixedBlockValidation.prepareSprout scope = .ok ready ∧
      let calls : Exchanges Id := backend.authorize scope x.receipts
      script.check calls.receipts = true ∧
        MixedBlockValidation.finishSproutM (m := Id) calls.blake calls.history calls.note calls.sapling
          backend.job calls.noteJob scope ready calls.receipts = .ok accepted.result := by
  cases p₀ : prepareM backend c x.source with
  | error e => simp [validateSproutM, p₀, bind, pure] at done
  | ok scope =>
    cases p₁ : MixedBlockValidation.prepareSprout scope with
    | error e => simp [validateSproutM, p₀, p₁, bind, pure] at done
    | ok ready =>
      let calls : Exchanges Id := backend.authorize scope x.receipts
      by_cases gate : script.check calls.receipts = true
      · cases f : MixedBlockValidation.finishSproutM (m := Id) calls.blake calls.history calls.note calls.sapling
            backend.job calls.noteJob scope ready calls.receipts with
        | error e =>
          dsimp only [calls] at gate f
          simp [validateSproutM, p₀, p₁, gate, f, bind, pure, Except.map, Except.mapError] at done
        | ok result =>
          dsimp only [calls] at gate f
          simp [validateSproutM, p₀, p₁, gate, f, bind, pure, Except.map, Except.mapError] at done
          cases Except.ok.inj done
          exact ⟨scope, ready, rfl, p₁, gate, f⟩
      · dsimp only [calls] at gate
        simp [validateSproutM, p₀, p₁, gate, bind, pure] at done

/-- Interpret the actual staged branch checker. Its backend truth premises
cover only the reached digest/commitment exchanges, not native Sprout jobs.
Exact receipt comparison and the independent source model supply those jobs. -/
theorem validateSproutM_refines (p : Interpreters) (backend : Backend Id) (script : ScriptLocal.Profile)
    (sha : ∀ req, Sha256.Batch.Truthful p.sha req (backend.sha req))
    (blake : ∀ req, Blake2b256.Batch.Truthful p.blake req (backend.blake req))
    (truth : ∀ (c : Controller) (x : Candidate) scope, prepareM backend c x.source = .ok scope →
      let calls : Exchanges Id := backend.authorize scope x.receipts
      (∀ req, Blake2b256.Batch.Truthful p.blake req (calls.blake req)) ∧
      (∀ call req replies, calls.history call req = .ok replies → Blake2b256.Batch.Truthful p.blake [req] replies) ∧
      NoteTreeStaged.Truthful p.sinsemilla calls.note ∧ SaplingTreeStaged.Truthful p.pedersen calls.sapling)
    (resources : ∀ (c : Controller) (x : Candidate) (accepted : Checked c x),
      validateSproutM backend script c x = .ok accepted → ∃ plan,
        MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan ∧
        MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
        MixedBlockCommitments.Staged.ResourceBound plan) :
    SproutCheckerRefines p script (validateSproutM backend script) := by
  intro c x accepted done
  obtain ⟨scope, ready, p₀, _, gate, finished⟩ := validateSproutM_steps done
  obtain ⟨_, planned, count, bound⟩ := resources c x accepted done
  obtain ⟨b, h, n, s⟩ := truth c x scope p₀
  let calls : Exchanges Id := backend.authorize scope x.receipts
  have raw := MixedBlockValidation.prepareExactM_success_source p.sha p.blake backend.sha backend.blake
    sha blake backend.job c.active.state planned count bound x.source.receivedAt scope p₀
  have pure := MixedBlockValidation.finishSproutM_success_truthful p.blake calls.blake b calls.history h
    calls.note n calls.sapling s finished
  exact ⟨MixedBlockValidation.finishSprout_source raw
      (MixedBlockValidation.prepareExactM_success_preparation p₀) pure,
    (MixedBlockValidation.finishSprout_installed pure).receiptsEq.symm ▸ gate⟩

/-- Every step of this retained path used the selected source-bound construction.
The genesis check interprets its locally derived empty tree, not an imported
snapshot or a blanket assertion about historical native operations. -/
inductive SproutHistory (p : Interpreters) (script : ScriptLocal.Profile) : Path → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state →
      ConcreteSprout.checkProfile profile = true → SproutHistory p script ⟨state, []⟩
  | step {parent issued source result} : SproutHistory p script parent →
      SproutAcceptedSource p.sha p.blake parent.state ⟨source.raw, 0, source.raw.size⟩ source.receivedAt result →
      script.check result.receipts = true →
      SproutHistory p script ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

/-- Each retained state inherits the ordinary invariant from actual genesis
and checked installation, with no supplied snapshot invariant. -/
theorem SproutHistory.stateInvariant {p script path} (prior : SproutHistory p script path) :
    StateInvariant path.state := by
  induction prior with
  | genesis init _ => exact initializeGenesis_stateInvariant _ _ _ _ init
  | step _ accepted _ ih => exact accepted.stateInvariant ih

/-- Retained occurrences install the ordered fold of their own original
transactions, starting from their own parent nullifier set and balance. -/
theorem SproutHistory.edgeFold {p script path} (prior : SproutHistory p script path)
    {edge : Edge} (retained : edge ∈ path.records) :
    MixedBlockValidation.SproutFoldEffects edge.before edge.result := by
  induction prior with
  | genesis => simp at retained
  | step older source _ ih =>
    rcases List.mem_cons.mp retained with rfl | earlier
    · exact source.installed_fold older.stateInvariant
    · exact ih earlier

def Path.sproutLeaves (path : Path) : List Hash32 :=
  path.records.reverse.flatMap (fun edge => edge.result.sproutLeaves)

theorem SproutHistory.interprets {p script path} (prior : SproutHistory p script path) :
    SproutParentInterprets path.state.sprout path.sproutLeaves := by
  induction prior with
  | genesis init checked => exact MixedBlockValidation.initializeGenesis_sproutInterprets init checked
  | step _ accepted _ ih =>
    simpa [Path.sproutLeaves, List.reverse_cons, List.flatMap_append] using accepted.extension ih

theorem SproutHistory.edgeSource {p script path} (prior : SproutHistory p script path)
    {edge : Edge} (retained : edge ∈ path.records) :
    SproutAcceptedSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
      edge.source.receivedAt edge.result ∧ script.check edge.result.receipts = true := by
  induction prior with
  | genesis => simp at retained
  | step _ source scriptCheck ih =>
    rcases List.mem_cons.mp retained with rfl | earlier
    · exact ⟨source, scriptCheck⟩
    · exact ih earlier

/-- At every retained occurrence the exact original input and selected parent
bind the remaining native premises. Neither opaque Sprout operation is among
them, including on the newly published alternative suffix. -/
theorem SproutHistory.residual {p script path} (prior : SproutHistory p script path)
    (primitives : HistoricalPrimitives)
    (native : ∀ edge ∈ path.records, ∀ job receipt,
      (job, receipt) ∈ edge.result.prepared.jobs.zip edge.result.receipts →
      ¬ MixedBlockValidation.LocallyComparedTreeJob job.kind → SourceNativeJob primitives
        (nextNativeContext edge.source.raw edge.before edge.result.prepared.block edge.result.prepared.era)
        job receipt) :
    ∀ edge ∈ path.records, MixedBlockValidation.ResidualSproutNativeMeanings primitives
      (nextNativeContext edge.source.raw edge.before edge.result.prepared.block edge.result.prepared.era)
      edge.result.checked.scope edge.result.receipts := by
  intro edge retained
  have source := (prior.edgeSource retained).1
  simpa using source.residual primitives (by simpa using native edge retained)

/-- Successful rewind takes a cut of this exact path; it never obtains a tree
or anchor image from the caller's handles. -/
theorem SproutHistory.rewind {p script tip generation keys base} (prior : SproutHistory p script tip)
    (done : Branch.rewind generation tip keys = .ok base) :
    SproutHistory p script base ∧ ∃ old, Suffix base old tip ∧ old.length = keys.length := by
  induction keys generalizing tip with
  | nil =>
    simp only [Branch.rewind, Zcash.Chain.Retained.rewind, Except.ok.injEq] at done
    subst base
    exact ⟨prior, [], .here, rfl⟩
  | cons key rest ih =>
    cases prior with
    | genesis init checked => simp [Branch.rewind, Zcash.Chain.Retained.rewind, undo] at done
    | @step parent issued source result prior modeled checked =>
      by_cases good : applicable generation result.after ⟨issued, source, parent.state, result⟩ key = true
      · simp only [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good, ↓reduceIte] at done
        obtain ⟨previous, old, discarded, length⟩ := ih prior done
        exact ⟨previous, _, .next discarded, by simp [length]⟩
      · simp [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good] at done

private theorem rebuild_sprout {p script check} (sound : SproutCheckerRefines p script check)
    {base earlier progress blocks result} {work : Controller} (cut : Suffix base earlier work.active)
    (before : SproutHistory p script work.active) (done : rebuildM check work progress blocks = .ok result) :
    ∃ fresh, SproutHistory p script result.active ∧ Suffix base (earlier ++ fresh) result.active ∧
      fresh.map Edge.source = blocks.map Candidate.source := by
  induction blocks generalizing work earlier progress with
  | nil =>
    change Except.ok work = _ at done
    cases done
    exact ⟨[], before, by simpa using cut, rfl⟩
  | cons x rest ih =>
    cases accepted : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, accepted, bind, pure] at done
    | ok ok =>
      obtain ⟨modeled, classified⟩ := sound work x ok accepted
      have next : SproutHistory p script (install ok).active := .step before modeled classified
      have extended : Suffix base (earlier ++ [recorded ok]) (install ok).active := .next cut
      have tail : rebuildM check (install ok) (progress + 1) rest = .ok result := by
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, accepted, bind, pure] using done
      obtain ⟨fresh, inherited, built, sources⟩ := ih extended next tail
      exact ⟨recorded ok :: fresh, inherited, by simpa using built, by simp [sources, recorded]⟩

/-- Actual atomic publication has the retained common cut and a source-bound
replacement of its own. The old branch never supplies replacement anchors. -/
theorem SproutCheckerRefines.publish {p script check} (sound : SproutCheckerRefines p script check)
    {c keys blocks} (prior : SproutHistory p script c.active)
    (done : (switchM check c keys blocks).failure = none) :
    let tip := (switchM check c keys blocks).published.active
    SproutHistory p script tip ∧ ∃ base old fresh,
      SproutHistory p script base ∧ Suffix base old c.active ∧ Suffix base fresh tip ∧
      fresh.map Edge.source = blocks.map Candidate.source := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at done
  | ok base =>
    obtain ⟨previous, old, discarded, _⟩ := prior.rewind cut
    cases built : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure,
        settle, Zcash.Chain.Retained.settle] at done
    | ok result =>
      obtain ⟨fresh, new, retained, sources⟩ := rebuild_sprout sound .here previous built
      simp only [List.nil_append] at retained
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure,
        settle, Zcash.Chain.Retained.settle]
      split <;> exact ⟨new, base, old, fresh, previous, discarded, retained, sources⟩

/-- Successful publication preserves the original ordered preparation
effects at every retained occurrence, including the fresh replacement suffix. -/
theorem SproutCheckerRefines.published_fold {p script check} (sound : SproutCheckerRefines p script check)
    {c keys blocks} (prior : SproutHistory p script c.active)
    (done : (switchM check c keys blocks).failure = none) :
    let tip := (switchM check c keys blocks).published.active
    ∀ edge ∈ tip.records, MixedBlockValidation.SproutFoldEffects edge.before edge.result := by
  intro _ edge retained
  exact (sound.publish prior done).1.edgeFold retained

theorem switchSprout_success {p script c keys blocks} (prior : SproutHistory p script c.active)
    (done : (switchSprout p script c keys blocks).failure = none) :
    let tip := (switchSprout p script c keys blocks).published.active
    SproutHistory p script tip ∧ ∃ base old fresh,
      SproutHistory p script base ∧ Suffix base old c.active ∧ Suffix base fresh tip ∧
      fresh.map Edge.source = blocks.map Candidate.source :=
  (validateSprout_refines p script).publish prior done

/-- All state coordinates and retained records are preserved on failure.
Generation retirement is still the existing branch controller policy. -/
theorem switchSprout_failure {p script c keys blocks}
    (failed : (switchSprout p script c keys blocks).failure ≠ none) :
    (switchSprout p script c keys blocks).published.active = c.active :=
  atomic_failure failed

end Zcash.Chain.Historical.Branch
