import Zcash.Validator.Historical.MonetaryHistory
import Zcash.Validator.Historical.PublicationOutcomes
import Zcash.Runtime.Historical.ReturnedOpeningFamily

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical.Monetary
open Zcash.Runtime Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sprout.Statement
open Zcash.Network.Historical

local notation "Concrete" => WorkerLocalExecution.interpretations

/-- The selected result of the reached mandatory-spool replay, not an
arbitrary result with an equal tip state. This is the result-indexed
projection of `InstalledAt.replay` used by the opening adapters. -/
def MonetaryReplayAt (i j : Index) (winner : Selection.Tip) (chosen : Selection.Result) : Prop :=
  ∃ (ctx : AttemptContext) (spool : Report.Attempts) (failed : IO.Ref Bool) (entry picked sealed : World),
    ctx.invocation = i.invocation ∧ chosen.status = .published ∧ chosen.book = j.book ∧
    chosen.progress = (Selection.replacement i.book winner).length ∧
    chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
      (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)
      entry = .ok chosen picked ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run (publicationCommand i winner) entry =
      .ok (publishTransition (Selection.ticket i.book winner) chosen, true) sealed

/-- The residual origin assumptions in `ReplayEdgeSecurity`, without its
source-era (deterministic) field or an independent extraction choice. -/
def MonetaryOriginSecurity {i : Index} {boundary script native circuit}
    (previous : MonetaryHistory boundary script native circuit i.book.current.active)
    (winner : Selection.Tip) (chosen : Selection.Result)
    {authorized : ∀ {e}, SelectedFamily Concrete boundary.primitives e → Prop}
    (selection : ExtractionChoice Concrete boundary.primitives authorized) (edge : Edge) : Prop :=
  ∀ {parent edges current}
    (retained : ExtractedSuffix Concrete boundary.primitives boundary.authority
      boundary.base boundary.initial parent edges current),
    parent.state = edge.before →
    (∃ after, Suffix ⟨edge.after, edge :: parent.records⟩ after chosen.book.current.active) →
    let k := previous.edges.length - (i.book.current.active.records.length - (Selection.ticket i.book winner).ancestor)
    retained.trace.take k = previous.source.trace.take k →
    (∀ block ∈ retained.trace.drop k, selection.Chosen block.selected) →
    ∀ family : SelectedFamily Concrete boundary.primitives edge, selection.Chosen family →
      OpeningSecurity Concrete boundary.primitives boundary.base boundary.notes boundary.witnesses boundary.authority
        parent current (retained.creators boundary.certified) family.authorized.openings

/-- Only per-occurrence designated extraction and private/cryptographic
exclusions. Startup keys, ordered original verification and signature
inventories, replay membership, source era and the rewind are read back. -/
structure MonetarySecurity {i : Index} {boundary native circuit}
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (winner : Selection.Tip) (chosen : Selection.Result) (keys : SaplingGroth16.Keys) where
  extract : ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e →
    FullLocalOpeningSecurity keys boundary.primitives e
  origin : ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e →
    MonetaryOriginSecurity previous winner chosen (FullLocalReplay.extractionChoice extract) e
  sproutExtract : ∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b),
    ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge → SproutExtractionReturn circuit call.row
  sproutOrigin : ∀ route : ReturnedSproutReplay Concrete i.provider.script circuit Ed25519.concreteSha512
      i.book (Selection.ticket i.book winner) chosen,
    (∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b)
      (member : ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge),
      route.extract call member = sproutExtract call member) →
    ReturnedSproutSecurity previous.sproutContext route boundary.base boundary.initialSprout boundary.cutOpenings

/-- Security is supplied only for this invocation's actual sealed result
and the exact keys chosen by startup. It supplies neither an incumbent
replacement history nor any certificate for a rejected contender. -/
abbrev MonetarySupply (sdk : Deployment) {i : Index} {boundary native circuit}
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active) (winner : Selection.Tip) :=
  ∀ (selected : LocalSource.StartupSelection sdk i.provider) {j result chosen},
    InstalledAt i j winner result → MonetaryReplayAt i j winner chosen →
    MonetarySecurity previous winner chosen selected.saplingKey

/-- The exact ordered common and replacement suffixes. The fresh source
families and Sprout returns are tied to the same selection and cut as the
continuation, rather than merely to its public asset total. -/
def MonetaryLineage {sdk : Deployment} {i : Index} {boundary native circuit}
    {previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active}
    {winner : Selection.Tip} {chosen : Selection.Result}
    (supply : MonetarySupply sdk previous winner) {j result}
    (installed : InstalledAt i j winner result) (reached : MonetaryReplayAt i j winner chosen)
    (next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active) : Prop :=
  ∃ (selected : LocalSource.StartupSelection sdk i.provider) (common : Path) (prior removed fresh : List Edge),
    ∃ (replay : SproutReplayCut i.book (Selection.ticket i.book winner) chosen common removed fresh)
      (route : ReturnedSproutReplay Concrete i.provider.script circuit Ed25519.concreteSha512
        i.book (Selection.ticket i.book winner) chosen),
    let security := supply selected installed reached
    Branch.rewind i.generation i.book.current.active (Selection.handles i.book winner) = .ok common ∧
    previous.edges = prior ++ removed ∧ next.edges = prior ++ fresh ∧
    fresh.map Edge.source = (Selection.replacement i.book winner).map Candidate.source ∧
    next.source.trace.take prior.length = previous.source.trace.take prior.length ∧
    (∀ block ∈ next.source.trace.drop prior.length,
      (FullLocalReplay.extractionChoice security.extract).Chosen block.selected) ∧
    next.sproutContext = replay.returnedLifecycle previous.sproutContext route ∧
    KeepsSproutAssignments previous.sproutContext next.sproutContext replay.old replay.new ∧
    (∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b)
      (member : ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge),
      route.extract call member = security.sproutExtract call member)

/-- The same receipt, selection and live history. Delivery is intentionally
not a condition on monetary installation. -/
structure MonetaryInstalledAt {sdk : Deployment} {i j : Index} {boundary native circuit}
    {winner : Selection.Tip} {chosen : Selection.Result} {result : Publication}
    {previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active}
    (supply : MonetarySupply sdk previous winner)
    (next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active) : Prop where
  installed : InstalledAt i j winner result
  book : chosen.book = j.book
  replay : MonetaryReplayAt i j winner chosen
  lineage : MonetaryLineage supply installed replay next

namespace MonetaryInstalledAt

variable {sdk : Deployment} {i j : Index} {boundary native circuit}
  {winner : Selection.Tip} {chosen : Selection.Result} {result : Publication}
  {previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active}
  {supply : MonetarySupply sdk previous winner}
  {next : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active}

theorem state (committed : MonetaryInstalledAt (j := j) (result := result) supply next) :
    result.installed.state = chosen.book.current.active.state :=
  committed.installed.installedState.trans (congrArg (·.current.active.state) committed.book).symm

def continuation (committed : MonetaryInstalledAt (j := j) (result := result) supply next) :
    MonetaryHistory boundary i.provider.script native circuit j.book.current.active :=
  next.reindex (congrArg (·.current.active) committed.book)

private theorem sameScript {memory root h s t}
    (before : LiveAt memory sdk root h i s) (after : LiveAt memory sdk root h j t) :
    i.provider.script = j.provider.script := by
  obtain ⟨pre⟩ := before.selection
  obtain ⟨post⟩ := after.selection
  exact pre.script.trans post.script.symm

/-- Carry the exact certificate to the script index of the actual live
successor, ready for another typed command. -/
def continueLocal {memory root h s t}
    (committed : MonetaryInstalledAt (j := j) (result := result) supply next)
    (before : LiveAt memory sdk root h i s) (after : LiveAt memory sdk root h j t) :
    MonetaryHistory boundary j.provider.script native circuit j.book.current.active :=
  committed.continuation.reindexScript (sameScript before after)

theorem continueLocal_sameAssignments {memory root h s t}
    (committed : MonetaryInstalledAt (j := j) (result := result) supply next)
    (before : LiveAt memory sdk root h i s) (after : LiveAt memory sdk root h j t) :
    let retained := committed.continueLocal before after
    retained.edges = next.edges ∧ retained.live = next.live ∧ retained.liveSprout = next.liveSprout ∧
      retained.source.trace = next.source.trace ∧ HEq retained.sproutContext.assignments next.sproutContext.assignments := by
  let pathEq := congrArg (·.current.active) committed.book
  obtain ⟨edges, live, sprout, trace, assignments⟩ := next.reindex_sameAssignments pathEq
  obtain ⟨edges', live', sprout', trace', assignments'⟩ :=
    (next.reindex pathEq).reindexScript_sameAssignments (sameScript before after)
  exact ⟨edges'.trans edges, live'.trans live, sprout'.trans sprout, trace'.trans trace, assignments'.trans assignments⟩

/-- Incomplete optional delivery preserves both the monetary commit and
the incomplete-report readback on the very observation returned by install. -/
theorem incomplete_observed (committed : MonetaryInstalledAt (j := j) (result := result) supply next)
    (incomplete : result.delivery = .incomplete) : result.installed.incomplete = result.installed.last := by
  rw [committed.installed.observation]
  exact committed.installed.report.incomplete.trans (by rw [incomplete, ite_eq_left rfl]; rfl)

theorem agreement (committed : MonetaryInstalledAt (j := j) (result := result) supply next) :
    OpenedAgreement boundary.base.state boundary.initial boundary.initialSprout result.installed.state
      next.live next.liveSprout (skippedValue next.edges) := by
  rw [committed.state]
  exact next.agreement

theorem conservation (committed : MonetaryInstalledAt (j := j) (result := result) supply next) :
    openedAssetValue result.installed.state next.live next.liveSprout + skippedValue next.edges + permittedLoss next.edges =
      openedAssetValue boundary.base.state boundary.initial boundary.initialSprout +
        scheduledIssuance boundary.base.state result.installed.state + seedCredit boundary.base.state result.installed.state := by
  rw [committed.state]
  exact next.conservation

theorem noAdditionalInflation (committed : MonetaryInstalledAt (j := j) (result := result) supply next) :
    openedAssetValue result.installed.state next.live next.liveSprout ≤
      openedAssetValue boundary.base.state boundary.initial boundary.initialSprout +
        scheduledIssuance boundary.base.state result.installed.state + seedCredit boundary.base.state result.installed.state := by
  rw [committed.state]
  exact next.noAdditionalInflation

theorem absoluteBound (committed : MonetaryInstalledAt (j := j) (result := result) supply next)
    (backed : 0 ≤ openedLedgerDeficit boundary.base.state boundary.initial boundary.initialSprout) :
    openedAssetValue result.installed.state next.live next.liveSprout ≤
      scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) result.installed.state.height +
        storedNsmSeedCredit boundary.base.state.profile.consensus result.installed.state.height := by
  rw [committed.state]
  exact next.absoluteBound backed

theorem publicSproutAbsoluteBound (committed : MonetaryInstalledAt (j := j) (result := result) supply next)
    (backed : 0 ≤ ledgerDeficit boundary.base.state boundary.initial) :
    assetValue result.installed.state next.live ≤
      scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) result.installed.state.height +
        storedNsmSeedCredit boundary.base.state.profile.consensus result.installed.state.height := by
  rw [committed.state]
  exact next.publicSproutAbsoluteBound backed

end MonetaryInstalledAt

private theorem replayProofs {sdk providers b}
    (selected : LocalSource.StartupSelection sdk providers) (issued : Returned (backend providers) b) :
    JoinSplitProofAuthorizer providers (replayBackend providers (configured providers false false) b) := by
  have owns : providers.sproutGroth16.mode ≠ .native := by
    change providers.proofRoute.groth16.mode ≠ .native
    rw [selected.startup.groth16]
    change (JoinSplitPlan.Groth16Mode.standalone : JoinSplitPlan.Groth16Mode) ≠ .native
    decide
  apply replayBackend_sproutAuthorizer
  intro scope rows calls ran
  have plain := selectedState_returned ran
  exact worker_sproutAuthorizer owns issued false scope rows calls (by simpa using plain)

private theorem replaySignatures {sdk providers b}
    (selected : LocalSource.StartupSelection sdk providers) (issued : Returned (backend providers) b) :
    JoinSplitSignatureAuthorizer sdk (configured providers false false b) := by
  intro scope rows calls ran
  have plain := selectedState_returned ran
  have owns : providers.joinSplitSignatures = some (.standalone sdk) := selected.startup.signatures
  exact worker_signatureAuthorizer owns issued false scope rows calls (by simpa using plain)

/-- Strengthen the opening elimination of `InstalledAt.opened` by keeping
its actual replay witness and using the selected returns at every original
occurrence. No new execution or monetary history is supplied by the caller. -/
theorem InstalledAt.monetary {memory sdk root h i j s winner result boundary native circuit}
    (installed : InstalledAt i j winner result) (current : LiveAt memory sdk root h i s)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (ancestor : boundary.base.records.length ≤ Selection.cut i.book.current.active winner.path)
    (supply : MonetarySupply sdk previous winner) :
    ∃ chosen next, MonetaryInstalledAt (j := j) (chosen := chosen) (result := result) supply next := by
  obtain ⟨selected⟩ := current.selection
  obtain ⟨ctx, spool, failed, chosen, entry, picked, sealed, invocation, published, book, progress, ran, ack⟩ :=
    installed.replay
  have reached : MonetaryReplayAt i j winner chosen :=
    ⟨ctx, spool, failed, entry, picked, sealed, invocation, published, book, progress, ran, ack⟩
  let security := supply selected installed reached
  have genesis := current.registry.monetaryGenesis boundary.certified previous.source.history.suffix
  have contenders (tip : Selection.Tip) (mem : tip ∈ Selection.eligible i.book) :=
    (current.registry.tips tip (List.mem_filter.mp mem).1).monetaryProofs genesis
  have within := (monetaryWithinCut_iff (winner := winner) previous.source.history.suffix).2 ancestor
  have domain := installed.monetaryEra book boundary.certified previous.source ancestor boundary.secure
  have residual (e : Edge) (mem : ReplayScope i.book (Selection.ticket i.book winner) chosen e) :
      ReplayEdgeSecurity boundary.certified previous.source (Selection.ticket i.book winner) chosen
        (FullLocalReplay.extractionChoice security.extract) e :=
    ⟨⟨domain e mem⟩, security.origin e mem⟩
  have observed : Returned (chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
      (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)) chosen :=
    ⟨entry, picked, ran⟩
  have localSelection := WorkerLocalExecution.LocalSelection.ofStartup selected.startup
  have laws := WorkerLocalExecution.configuredLocalIO localSelection false true
  have opened := streamedFullLocalPublished laws selected.sapling localSelection.pedersen localSelection.blake
    boundary.certified previous.source previous.authorized contenders within observed published security.extract residual
  let route := streamedReturnedSproutReplay (signatureMode := .standalone sdk)
    ⟨laws.resources, laws.preparation, laws.completion⟩ selected.startup.sprout
    (fun _ => replayProofs selected) (fun _ => replaySignatures selected) localSelection.blake
    observed published domain security.sproutExtract
  have selectedReturn {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b)
      (mem : ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge) :
      route.extract call mem = security.sproutExtract call mem := rfl
  obtain ⟨tip, common, prior, removed, fresh, _, live, _, liveSprout, _, next, replay,
    owned, best, _, oldEdges, sources, fixed, retained, authorized, keeps, _, _, accounting⟩ :=
    opened.openedFromReturns previous.sprout route (security.sproutOrigin route selectedReturn)
  have rank : tip.rank = winner.rank := congrArg Selection.Ticket.rank owned.symm
  have same := current.registry.unique tip best.1 winner installed.greatest.1 rank
  subst tip
  have traces := retained.trans fixed
  have allAuthorized : ∀ block ∈ next.trace, ReplaySelected block.selected := by
    intro block mem
    rw [← List.take_append_drop prior.length next.trace] at mem
    rcases List.mem_append.mp mem with old | new
    · rw [traces] at old
      exact previous.authorized block (List.mem_of_mem_take old)
    · obtain ⟨scope, use⟩ := (authorized block new).authorizedAt
      exact .inr ⟨_, security.extract block.edge scope, use⟩
  let nextHistory : MonetaryHistory boundary i.provider.script native circuit chosen.book.current.active :=
    ⟨prior ++ fresh, live, liveSprout, next, allAuthorized, replay.returnedLifecycle previous.sproutContext route,
      accounting.sprout⟩
  obtain ⟨other, ownOther, restored⟩ := replay.rewound
  have ancestor : Selection.cut i.book.current.active other.path = Selection.cut i.book.current.active winner.path :=
    congrArg Selection.Ticket.ancestor ownOther.symm
  have handles : Selection.handles i.book other = Selection.handles i.book winner := by simp only [Selection.handles, ancestor]
  refine ⟨chosen, nextHistory, installed, book, reached, selected, common, prior, removed, fresh, replay, route,
    ?_, oldEdges, rfl, sources, traces, authorized, rfl, keeps, selectedReturn⟩
  rwa [← handles]

/-- Consume the actual typed install and immediately read back the same
observation from the live handle, even if optional report delivery failed. -/
theorem install_monetary_observe {memory sdk root h i s ticket winner boundary native circuit}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active)
    (ancestor : boundary.base.records.length ≤ Selection.cut i.book.current.active winner.path)
    (supply : MonetarySupply sdk previous winner) :
    At (do
      let publication ← install h ticket
      let installed ← observe h
      pure (publication, installed)) s (fun out t => ∃ result j chosen next,
      out = (.ok result, .ok result.installed) ∧ LiveAt memory sdk root h j t ∧
      MonetaryInstalledAt (j := j) (chosen := chosen) (result := result) supply next) := by
  apply (install_complete current nomination host finish).bind
  rintro _ u ⟨result, j, rfl, live, installed, _, _⟩
  obtain ⟨chosen, next, money⟩ := installed.monetary current previous ancestor supply
  apply (observe_complete live).bind
  rintro _ _ ⟨rfl, after⟩
  exact At.pure ⟨result, j, chosen, next, by rw [installed.observation], after, money⟩

/-- Any typed result that certifies retention, including quota or
operational interruption, transfers the exact previous certificate to
the new live index. Generation/report changes are not accounting steps. -/
def Retains.monetary {i j : Index} {boundary native circuit} (kept : Retains i j)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active) :
    MonetaryHistory boundary j.provider.script native circuit j.book.current.active :=
  (previous.reindex kept.active.symm).reindexScript (congrArg Providers.script kept.provider.symm)

theorem Retains.monetary_sameAssignments {i j : Index} {boundary native circuit} (kept : Retains i j)
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active) :
    let unchanged := kept.monetary previous
    unchanged.edges = previous.edges ∧ unchanged.live = previous.live ∧ unchanged.liveSprout = previous.liveSprout ∧
      unchanged.source.trace = previous.source.trace ∧
      HEq unchanged.sproutContext.assignments previous.sproutContext.assignments := by
  obtain ⟨edges, live, sprout, trace, assignments⟩ := previous.reindex_sameAssignments kept.active.symm
  obtain ⟨edges', live', sprout', trace', assignments'⟩ :=
    (previous.reindex kept.active.symm).reindexScript_sameAssignments (congrArg Providers.script kept.provider.symm)
  exact ⟨edges'.trans edges, live'.trans live, sprout'.trans sprout, trace'.trans trace, assignments'.trans assignments⟩

/-- Even after *all* replacement attempts have succeeded privately, a
refused mandatory decision leaves the old inventory and selected returns
in place. The certificate is transported by exact path equality, not
re-built from a candidate, a work score, or a successful report. -/
theorem install_spool_denied_monetary_observe {memory sdk root h i s ticket winner boundary native circuit}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (previous : MonetaryHistory boundary i.provider.script native circuit i.book.current.active) :
    At (do
      let publication ← install h ticket
      let installed ← observe h
      pure (publication, installed)) s (fun out t => ∃ result j,
      out = (.ok result, .ok result.installed) ∧ LiveAt memory sdk root h j t ∧
      ∃ withheld : WithheldAt i j winner result,
      let unchanged := withheld.retained.monetary previous
      result.installed.state = i.state ∧ unchanged.edges = previous.edges ∧ unchanged.live = previous.live ∧
      unchanged.liveSprout = previous.liveSprout ∧ unchanged.source.trace = previous.source.trace ∧
      HEq unchanged.sproutContext.assignments previous.sproutContext.assignments) := by
  apply (install_spool_denied current nomination host finish).bind
  rintro _ u ⟨result, j, rfl, live, withheld⟩
  apply (observe_complete live).bind
  rintro _ _ ⟨rfl, after⟩
  exact At.pure ⟨result, j, by rw [withheld.observation], after, withheld,
    (congrArg Observation.state withheld.observation).trans (congrArg Path.state withheld.retained.active),
    withheld.retained.monetary_sameAssignments previous⟩

end Zcash.Validator.Historical.Proofs
