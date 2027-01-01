module

public import Zcash.Runtime.NU8HistoricalLocalSaplingSource
public import Zcash.Runtime.NU8HistoricalLocalActionSource
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingOwnership
import Zcash.Chain.Historical.SaplingV4Proofs
import Zcash.Chain.Historical.SaplingReadbackProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Chain.Historical

/-- Independent contextual admissions of the same original projected transactions. -/
abbrev TransactionAdmission (parent : State) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ tx ∈ scope.commitments.projection.block.transactions,
    SourceTransaction parent.profile.consensus scope.prepared.era (parent.height + 1)
      scope.commitments.projection.block.time tx

/-- Obtain the original block framing directly from the independent projection. -/
theorem originalFrame {sha blake raw projection}
    (source : MixedBlockProjection.Source sha blake ⟨raw, 0, raw.size⟩ projection) :
    Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view ⟨raw, raw.size, raw.size⟩ := by
  obtain ⟨plan, _, wire, _, _, assembled⟩ := source
  exact (congrArg MixedBlockProjection.Projection.view assembled).symm ▸ wire

open SaplingGroth16 (Keys EquationRows V4SpendSignature)
open SaplingAuthorization (Rows Plan)

/-- V4 validity uses the selected deployment's nonce rules and ZIP 243 branch.
The represented fields, signed message and binding key come from `SourcePlan`. -/
structure SaplingV4Valid (keys : Keys) (site : SaplingV4.Occurrence) : Prop where
  represented : SaplingV4.Domain RedJubjub.group site
  equations : ∀ plan : Plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan →
    Rows (V4SpendSignature site plan.message) site.transaction.spends plan.spends ∧
    SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
      plan.bindingKey plan.message site.bindingSignature ∧
    EquationRows keys site.transaction.bytes .spend plan.spends (site.transaction.spends.map (·.proofSpan)) ∧
    EquationRows keys site.transaction.bytes .output plan.outputs (site.transaction.saplingOutputs.map (·.proofSpan))

/-- V5/V6 validity uses the physical common anchor, ZIP 244/233 context and
both distinct Sapling proof equations. The binding is required even if there
is no Spend signature. -/
structure SaplingModernValid (keys : Keys) (site : SaplingAuthorization.Occurrence) : Prop where
  represented : SaplingAuthorization.Domain RedJubjub.group site
  equations : ∀ plan : Plan, SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan →
    RedJubjub.Spends site plan ∧ RedJubjub.Binding site plan ∧
    EquationRows keys site.transaction.bytes .spend plan.spends site.component.spendProofs ∧
    EquationRows keys site.transaction.bytes .output plan.outputs site.component.outputProofs

/-- Validity for the original Sapling occurrences, before local selection or
verification. The integration does not receive a successful selector, plan,
crypto call, or receipt for any occurrence. -/
structure SaplingSource (keys : Keys) (scope : MixedBlockValidation.Prepared) : Prop where
  legacy : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → SaplingV4Valid keys site
  modern : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → SaplingModernValid keys site

private theorem SaplingV4Valid.lower {keys raw site} {scope : MixedBlockValidation.Prepared}
    (valid : SaplingV4Valid keys site)
    (original : site.Original scope.prepared scope.commitments.projection raw) : SaplingGroth16.LegacySource keys site := by
  obtain ⟨plan, source, _⟩ := SaplingV4.buildPlan_complete RedJubjub.group Blake2b256.hash
    original valid.represented
  exact ⟨plan, source, valid.equations plan source⟩

private theorem SaplingModernValid.lower {keys raw site} {scope : MixedBlockValidation.Prepared}
    (valid : SaplingModernValid keys site)
    (original : site.Original scope.prepared scope.commitments.projection raw) : SaplingGroth16.ModernSource keys site := by
  obtain ⟨_, _, plan, _, source⟩ := SaplingAuthorization.buildPlan_complete RedJubjub.group
    Blake2b256.hash original.wire valid.represented
  refine ⟨original.wire, valid.represented.digest, plan.toFields, source.toSourceFields, ?_⟩
  intro digest message
  exact valid.equations ⟨plan.toFields, digest⟩ ⟨source.toSourceFields, message⟩

namespace SaplingOriginal

open SaplingAuthorization (sourceJobs verifyJob)

private theorem sourceJob {state : State} {block : Block} {job : Job}
    (txs : List Transaction) (contexts : List (List Output)) (start : Nat)
    (member : job ∈ sourceJobs state block contexts start txs) :
    ∃ i tx, txs[i]? = some tx ∧ semanticHasSaplingBundle tx = true ∧ job.txIndex = start + i ∧
      job = verifyJob state block (start + i)
        (if SourceModernAuthorization tx then (contexts[i]?).getD [] else []) := by
  induction txs generalizing contexts start with
  | nil => simp [sourceJobs] at member
  | cons tx rest ih =>
    simp only [sourceJobs, List.mem_append] at member
    rcases member with head | later
    · by_cases present : semanticHasSaplingBundle tx = true
      · simp [present] at head
        subst job
        exact ⟨0, tx, rfl, present, (Nat.add_zero _).symm, by cases contexts <;> simp [verifyJob]⟩
      · simp [present] at head
    · obtain ⟨index, tx, atTx, present, ordinal, same⟩ := ih (contexts.drop 1) (start + 1) later
      refine ⟨index + 1, tx, atTx, present, by omega, ?_⟩
      have context : (contexts.drop 1)[index]? = contexts[index + 1]? := by cases contexts <;> rfl
      rw [same, context, show start + 1 + index = start + (index + 1) by omega]

private theorem scheduled {prepared : Prepared} {job : Job} (canonical : CanonicalPlan prepared)
    (member : job ∈ prepared.jobs) (kind : job.kind = .sapling) :
    ∃ tx, prepared.block.transactions[job.txIndex]? = some tx ∧ semanticHasSaplingBundle tx = true ∧
      job = verifyJob prepared.before prepared.block job.txIndex
        (if SourceModernAuthorization tx then (prepared.scriptContexts[job.txIndex]?).getD [] else []) := by
  have filtered : job ∈ prepared.jobs.filter SaplingAuthorization.isSapling :=
    List.mem_filter.mpr ⟨member, by simp [SaplingAuthorization.isSapling, kind]⟩
  rw [SaplingAuthorization.canonical_jobs canonical] at filtered
  obtain ⟨i, tx, atTx, present, ordinal, same⟩ := sourceJob _ _ _ filtered
  simp only [Nat.zero_add] at ordinal same
  exact ⟨tx, ordinal.symm ▸ atTx, present, ordinal.symm ▸ same⟩

private theorem legacyOriginal {sha blake parent raw time scope job tx view}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (atTx : scope.commitments.projection.block.transactions[job.txIndex]? = some tx)
    (atView : scope.commitments.projection.view.transactions[job.txIndex]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) (format : SourceTransactionFormat scope.prepared.era tx)
    (owned : job = verifyJob scope.prepared.before scope.prepared.block job.txIndex
        (if SourceModernAuthorization tx then (scope.prepared.scriptContexts[job.txIndex]?).getD [] else [])) :
    ∃ site : SaplingV4.Occurrence, site.job = job ∧ site.Original scope.prepared scope.commitments.projection raw := by
  have projection := prep.commitments.projection
  obtain ⟨version, flag, _⟩ := UtxoProvenance.v4Fields projection atTx atView
  obtain ⟨wire, bytes, _, _⟩ := (originalFrame projection).transaction_at atView
  change Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next at wire
  have selected := wire.2.2.2.choose_spec.2.1
  have nonmodern : ¬ SourceModernAuthorization tx := by simp [SourceModernAuthorization, version, selected.2.1]
  have rows := SaplingHistory.transactionReadback projection atTx atView
  have nonempty : 0 < view.spends.length + view.saplingOutputs.length := by
    by_contra! empty
    have noSpend : view.spends = [] := List.length_eq_zero_iff.mp (by omega)
    have noOutput : view.saplingOutputs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [semanticHasSaplingBundle, rows.1, rows.2, SaplingHistory.sourceSpends, SaplingHistory.sourceCommitments,
      SaplingTreeOccurrences.outputs, noSpend, noOutput] at present
  obtain ⟨signature, signatureAt⟩ := Option.isSome_iff_exists.mp (wire.binding_iff_nonempty.mpr nonempty)
  have era : eraAt scope.prepared.before.profile.consensus (scope.prepared.before.height + 1) = some scope.prepared.era := by
    rw [prep.binding.1, eraAt_matches_source]
    exact prep.admission.eraSelected
  have admitted : scope.prepared.effective.format.acceptsVersion view.version.raw view.version.overwintered
      view.groupId.toNat 0 = true := by
    change (formatFor scope.prepared.era).acceptsVersion view.version.raw view.version.overwintered view.groupId.toNat 0 = true
    cases e : scope.prepared.era <;> simp [SourceTransactionFormat, e, version, flag, selected.1, selected.2.1] at format
    all_goals simp [Zcash.Transaction.Historical.Format.acceptsVersion, selected.1, selected.2.1,
      selected.2.2, Zcash.Transaction.V4.saplingV4GroupId]
  let site : SaplingV4.Occurrence := ⟨job, view, scope.prepared.era, SaplingV4.signaturePolicyAt scope.prepared, signature⟩
  exact ⟨site, rfl, ⟨⟨atView, by simpa [site, verifyJob, nonmodern] using owned,
    congrArg Block.hash prep.binding.2.1, congrArg Block.rawSha256 prep.binding.2.1, era,
    rfl, rfl, selected, admitted, nonempty, signatureAt⟩, wire, bytes⟩⟩

private theorem original {sha blake parent raw time scope job}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) (member : job ∈ scope.prepared.jobs)
    (kind : job.kind = .sapling) :
    (∃ site : SaplingV4.Occurrence, site.job = job ∧ site.Original scope.prepared scope.commitments.projection raw) ∨
    (∃ site : SaplingAuthorization.Occurrence, site.job = job ∧
      site.Original scope.prepared scope.commitments.projection raw ∧
      SaplingV4.candidate scope.commitments.projection job = none) := by
  obtain ⟨tx, atPrepared, present, owned⟩ := scheduled prep.binding.2.2.2 member kind
  have atTx : scope.commitments.projection.block.transactions[job.txIndex]? = some tx := by
    simpa only [prep.binding.2.1] using atPrepared
  have projection := prep.commitments.projection
  have bound : job.txIndex < scope.commitments.projection.view.transactions.length := by
    rw [projection.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let view := scope.commitments.projection.view.transactions[job.txIndex]
  have atView : scope.commitments.projection.view.transactions[job.txIndex]? = some view := List.getElem?_eq_getElem bound
  have ⟨_, format, branch, _⟩ := transactions tx (List.mem_of_getElem? atTx)
  have modern (transaction : ActionAuthorization.TxView)
      (indexed : scope.commitments.projection.view.transactions[job.txIndex]? = some transaction.supported) :
      ∃ site : SaplingAuthorization.Occurrence, site.job = job ∧
        site.Original scope.prepared scope.commitments.projection raw ∧
        SaplingV4.candidate scope.commitments.projection job = none := by
    obtain ⟨site, original, _, index, _, _, scheduledSite⟩ := SaplingAuthorization.original_of_prepared
      projection prep.binding fold atTx indexed branch present
    obtain ⟨other, hit, _, sameJob⟩ := scheduled prep.binding.2.2.2 scheduledSite original.kind
    have sameTx : other = tx := Option.some.inj ((index ▸ hit : scope.prepared.block.transactions[job.txIndex]? = some other).symm.trans atPrepared)
    subst other
    have same : site.job = job := by rw [sameJob, index, ← owned]
    exact ⟨site, same, original, by cases transaction <;> simp [SaplingV4.candidate, kind, indexed, ActionAuthorization.TxView.supported]⟩
  cases selected : view with
  | legacy v =>
    rw [selected] at atView
    obtain ⟨spends, outputs⟩ := SaplingHistory.transactionReadback projection atTx atView
    simp [semanticHasSaplingBundle, spends, outputs, SaplingHistory.sourceSpends,
      SaplingHistory.sourceCommitments, SaplingTreeOccurrences.outputs] at present
  | v3 v =>
    rw [selected] at atView
    obtain ⟨spends, outputs⟩ := SaplingHistory.transactionReadback projection atTx atView
    simp [semanticHasSaplingBundle, spends, outputs, SaplingHistory.sourceSpends,
      SaplingHistory.sourceCommitments, SaplingTreeOccurrences.outputs] at present
  | v4 v => exact Or.inl (legacyOriginal prep atTx (selected ▸ atView) present format owned)
  | v5 v => exact Or.inr (modern (.v5 v) (by simpa only [selected, ActionAuthorization.TxView.supported] using atView))
  | v6 v => exact Or.inr (modern (.v6 v) (by simpa only [selected, ActionAuthorization.TxView.supported] using atView))

end SaplingOriginal

/-- Recover both original Sapling routes in the actual prepared order. -/
theorem SaplingSource.realize {keys sha blake parent raw time scope} (source : SaplingSource keys scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) : SaplingGroth16.Source keys scope := by
  intro job member kind
  rcases SaplingOriginal.original prep fold transactions member kind with ⟨site, eq, original⟩ | ⟨site, eq, original, absent⟩
  · exact Or.inl ⟨site, raw, eq, original, (source.legacy site raw original).lower original⟩
  · exact Or.inr ⟨site, raw, eq, original, absent, (source.modern site raw original).lower original⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
