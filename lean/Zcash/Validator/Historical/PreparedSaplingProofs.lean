module

public import Zcash.Runtime.Historical.LocalOriginalFailuresSapling
public import Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
import all Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingOwnership
import Zcash.Chain.Historical.SaplingV4Proofs
import Zcash.Chain.Historical.SaplingReadbackProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Plan Rows)
open Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

/-- The non-proof part of the V4 Sapling authorization. Original scalar and
point representations and the original signature equations are required,
but neither success nor failure of either proof circuit is assumed. -/
structure V4ProofDomain (site : SaplingV4.Occurrence) : Prop where
  represented : SaplingV4.Domain RedJubjub.group site
  signatures : ∀ plan : Plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan →
    Rows (V4SpendSignature site plan.message) site.transaction.spends plan.spends ∧
    SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
      plan.bindingKey plan.message site.bindingSignature

/-- The non-proof part of the V5/V6 Sapling authorization. The represented
fields and ZIP 244/233 signing context are original, and both kinds of
signature equation are required, including binding on output-only bundles. -/
structure ModernProofDomain (site : SaplingAuthorization.Occurrence) : Prop where
  represented : SaplingAuthorization.Domain RedJubjub.group site
  signatures : ∀ plan : Plan, SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan →
    RedJubjub.Spends site plan ∧ RedJubjub.Binding site plan

private theorem proofCases {keys : Keys} {raw : ByteArray} {kind : SaplingCircuitKind}
    {inputs : List kind.Inputs} {spans : List Span} (lengths : inputs.length = spans.length) :
    EquationRows keys raw kind inputs spans ∨
      ∃ index error, ProofRefusalAt keys raw kind inputs spans index error := by
  classical
  induction inputs generalizing spans with
  | nil =>
    cases spans with
    | nil => exact .inl .nil
    | cons => simp at lengths
  | cons input rest ih =>
    cases spans with
    | nil => simp at lengths
    | cons span tail =>
      by_cases good : Groth16.SaplingProofEquation (keys.get kind) input (span.extract raw)
      · rcases ih (by simpa using lengths) with earlier | ⟨index,error,bad⟩
        · exact .inl (.cons good earlier)
        · obtain ⟨before,prior,badInput,badSpan,after,trailing,ins,wire,ordinal,valid,refused⟩ := bad
          exact .inr ⟨index+1,error,input::before,span::prior,badInput,badSpan,after,trailing,
            by simp [ins],by simp [wire],by simp [ordinal],.cons good valid,refused⟩
      · cases checked : Groth16.checkSaplingProof (keys.get kind) input (span.extract raw) with
        | ok u => cases u; exact (good (Groth16.checkSaplingProof_iff.mp checked)).elim
        | error error =>
          exact .inr ⟨0,error,[],[],input,span,rest,tail,rfl,rfl,rfl,.nil,.of_error checked⟩

private inductive BundleProofCases (keys : Keys) (raw : ByteArray) (plan : Plan)
    (spendSpans outputSpans : List Span) : Prop where
  | valid : EquationRows keys raw .spend plan.spends spendSpans →
      EquationRows keys raw .output plan.outputs outputSpans → BundleProofCases keys raw plan spendSpans outputSpans
  | spend {index error} : ProofRefusalAt keys raw .spend plan.spends spendSpans index error →
      BundleProofCases keys raw plan spendSpans outputSpans
  | output {index error} : EquationRows keys raw .spend plan.spends spendSpans →
      ProofRefusalAt keys raw .output plan.outputs outputSpans index error →
      BundleProofCases keys raw plan spendSpans outputSpans

private theorem bundleProofCases {keys raw} {plan : Plan} {spendSpans outputSpans}
    (spendLength : plan.spends.length = spendSpans.length)
    (outputLength : plan.outputs.length = outputSpans.length) :
    BundleProofCases keys raw plan spendSpans outputSpans := by
  rcases proofCases (kind := .spend) spendLength with spends | ⟨index,error,bad⟩
  · rcases proofCases (kind := .output) outputLength with outputs | ⟨index,error,bad⟩
    · exact .valid spends outputs
    · exact .output spends bad
  · exact .spend bad

private theorem originalPlanUnique {scope : MixedBlockValidation.Prepared} {raw site a b}
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (left : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site a)
    (right : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site b) : a = b := by
  have fields := congrArg Subtype.val (Except.ok.inj ((legacyBuild left.toSourceFields).symm.trans
    (legacyBuild right.toSourceFields)))
  have digest := Except.ok.inj (((SaplingV4.message_iff original.wire).mpr left.message).symm.trans
    ((SaplingV4.message_iff original.wire).mpr right.message))
  cases a
  cases b
  cases fields
  cases digest
  rfl

/-- Derive the first bad original proof, if any, from representation and
source signatures alone. Spend proofs precede Output proofs. -/
theorem V4ProofDomain.cases_of_original {keys : Keys} {scope : MixedBlockValidation.Prepared} {raw site}
    (original : site.Original scope.prepared scope.commitments.projection raw) (domain : V4ProofDomain site) :
    SaplingV4Valid keys site ∨ ∃ circuit index error, LegacyRefusal keys site (.proof circuit index error) := by
  obtain ⟨plan,source,_⟩ := SaplingV4.buildPlan_complete RedJubjub.group Blake2b256.hash original domain.represented
  have built := legacyBuild source.toSourceFields
  have message := (SaplingV4.message_iff original.wire).mpr source.message
  obtain ⟨signed,binding⟩ := domain.signatures plan source
  have spendLength : plan.spends.length = (site.transaction.spends.map (·.proofSpan)).length := by
    simpa only [List.length_map] using source.toSourceFields.spends.lengths.symm
  have outputLength : plan.outputs.length = (site.transaction.saplingOutputs.map (·.proofSpan)).length := by
    simpa only [List.length_map] using source.toSourceFields.outputs.lengths.symm
  cases bundleProofCases (keys := keys) (raw := site.transaction.bytes) (plan := plan) spendLength outputLength with
  | valid spends outputs =>
    refine .inl ⟨domain.represented,?_⟩
    intro other otherSource
    cases originalPlanUnique original source otherSource
    exact ⟨signed,binding,spends,outputs⟩
  | spend bad => exact .inr ⟨.spend,_,_,.spendProof built message signed binding bad⟩
  | output spends bad =>
    obtain ⟨_,checked⟩ := proofRows spends 0
    exact .inr ⟨.output,_,_,.outputProof built message signed binding checked bad⟩

private theorem modernPlan_eq {site : SaplingAuthorization.Occurrence} {plan : Plan} {tree}
    (wire : site.transaction.Wire) (message : SaplingAuthorization.signingTree site = .ok tree)
    (planSource : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan) :
    plan.message = tree.eval Blake2b256.hash := by
  have derived := SaplingAuthorization.signingTree_sound (hash := Blake2b256.hash) wire message
  have given := planSource.message
  cases tx : site.transaction with
  | v5 view =>
    simp only [tx,ActionAuthorization.TxView.Wire] at wire
    simp only [tx,ActionAuthorization.TxView.CommonMessage] at given derived
    exact congrArg Zcash.Transaction.SignatureDigest.V5.Signature.raw (Except.ok.inj
      (((Zcash.Transaction.SignatureDigest.V5.digest_independent_iff _ _ wire _).mpr given).symm.trans
        ((Zcash.Transaction.SignatureDigest.V5.digest_independent_iff _ _ wire _).mpr derived)))
  | v6 view =>
    simp only [tx,ActionAuthorization.TxView.Wire] at wire
    simp only [tx,ActionAuthorization.TxView.CommonMessage] at given derived
    exact congrArg Zcash.Transaction.SignatureDigest.V6.Signature.raw (Except.ok.inj
      (((Zcash.Transaction.SignatureDigest.V6.digest_independent_iff _ _ wire _).mpr given).symm.trans
        ((Zcash.Transaction.SignatureDigest.V6.digest_independent_iff _ _ wire _).mpr derived)))

/-- Decide the original modern circuits in verifier order, starting with the
original signing context and signature equations, not a checked inventory. -/
theorem ModernProofDomain.cases_of_original {keys : Keys} {scope : MixedBlockValidation.Prepared} {raw site}
    (original : site.Original scope.prepared scope.commitments.projection raw) (domain : ModernProofDomain site) :
    SaplingModernValid keys site ∨ ∃ circuit index error, ModernRefusal keys site (.proof circuit index error) := by
  obtain ⟨_,_,p,_,derived⟩ :=
    SaplingAuthorization.buildPlan_complete RedJubjub.group Blake2b256.hash original.wire domain.represented
  obtain ⟨tree,message⟩ := SaplingAuthorization.signingTree_complete domain.represented.digest
  obtain ⟨built,planned,same⟩ := modernBuild derived.toSourceFields message
  have source : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site built.val :=
    same ▸ ⟨derived.toSourceFields,SaplingAuthorization.signingTree_sound original.wire message⟩
  obtain ⟨spends,binding⟩ := domain.signatures built.val source
  obtain ⟨signedRows,signed⟩ := spendsModern spends 0
  have bound := (Primitives.RedJubjub.tx_iff _ _ _ _).mpr binding
  let checked : RedJubjub.Checked site := ⟨built.val,built.property.1,built.property.2,signedRows.down,binding⟩
  have signatures : RedJubjub.checkOriginal site = .ok checked := by
    simp only [RedJubjub.checkOriginal, planned, signed, Except.mapError, bind, Except.bind,
      dite_eq_left bound, pure, Except.pure]
    rfl
  obtain ⟨spendCount,_,outputCount,_⟩ := SaplingAuthorization.Occurrence.inventory original
  have spendLength := source.toSourceFields.spends.lengths.symm.trans spendCount.symm
  have outputLength := source.toSourceFields.outputs.lengths.symm.trans outputCount.symm
  cases bundleProofCases (keys := keys) (raw := site.transaction.bytes) (plan := built.val)
      spendLength outputLength with
  | valid spent output =>
    refine .inl ⟨domain.represented,?_⟩
    intro other otherSource
    obtain ⟨otherBuilt,otherPlanned,otherSame⟩ := modernBuild otherSource.toSourceFields message
    have exactPlan : built.val = other := by
      rw [← Except.ok.inj (otherPlanned.symm.trans planned), otherSame]
      exact congrArg (Plan.mk other.toFields) (modernPlan_eq original.wire message otherSource).symm
    exact exactPlan ▸ ⟨spends,binding,spent,output⟩
  | spend bad => exact .inr ⟨.spend,_,_,.spendProof signatures bad⟩
  | output spent bad =>
    obtain ⟨_,spendProofs⟩ := proofRows spent 0
    exact .inr ⟨.output,_,_,.outputProof signatures spendProofs bad⟩

/-- The two original proof equations, in their own circuit and wire order. -/
def V4ProofEquations (keys : Keys) (site : SaplingV4.Occurrence) (plan : Plan) : Prop :=
  EquationRows keys site.transaction.bytes .spend plan.spends (site.transaction.spends.map (·.proofSpan)) ∧
  EquationRows keys site.transaction.bytes .output plan.outputs (site.transaction.saplingOutputs.map (·.proofSpan))

theorem v4ProofEquations_of_source {keys scope raw plan} {site : SaplingV4.Occurrence} (source : SaplingSource keys scope)
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (fields : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan) :
    V4ProofEquations keys site plan :=
  ((source.legacy site raw original).equations plan fields).2.2

/-- Both original circuits over the V5/V6 component's own ordered spans. -/
def ModernProofEquations (keys : Keys) (site : SaplingAuthorization.Occurrence) (plan : Plan) : Prop :=
  EquationRows keys site.transaction.bytes .spend plan.spends site.component.spendProofs ∧
  EquationRows keys site.transaction.bytes .output plan.outputs site.component.outputProofs

theorem modernProofEquations_of_source {keys scope raw plan} {site : SaplingAuthorization.Occurrence}
    (source : SaplingSource keys scope)
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (fields : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan) :
    ModernProofEquations keys site plan :=
  ((source.modern site raw original).equations plan fields).2.2

private theorem V4ProofDomain.authorized {keys site} (domain : V4ProofDomain site)
    (proofs : ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan) :
    SaplingV4Valid keys site :=
  ⟨domain.represented,fun plan fields =>
    let signed := domain.signatures plan fields
    ⟨signed.1,signed.2,proofs plan fields⟩⟩

private theorem ModernProofDomain.authorized {keys site} (domain : ModernProofDomain site)
    (proofs : ∀ plan, SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan →
      ModernProofEquations keys site plan) : SaplingModernValid keys site :=
  ⟨domain.represented,fun plan fields =>
    let signed := domain.signatures plan fields
    ⟨signed.1,signed.2,proofs plan fields⟩⟩

/-- Neither legacy nor modern proof equations are required on the mixed
Sapling proof domain. Every represented original still owes its signatures. -/
structure ProofScope (scope : MixedBlockValidation.Prepared) : Prop where
  legacy : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → V4ProofDomain site
  modern : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → ModernProofDomain site

theorem ProofScope.authorized {keys scope} (support : ProofScope scope)
    (legacy : ∀ (site : SaplingV4.Occurrence) raw,
      site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan)
    (modern : ∀ (site : SaplingAuthorization.Occurrence) raw,
      site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan →
        ModernProofEquations keys site plan) :
    SaplingSource keys scope :=
  ⟨fun site raw original => (support.legacy site raw original).authorized (legacy site raw original),
    fun site raw original => (support.modern site raw original).authorized (modern site raw original)⟩

/-- All represented V4 occurrences may have valid or invalid proofs. In a
mixed-format block, modern Sapling authorizations remain source-valid. -/
structure V4ProofScope (keys : Keys) (scope : MixedBlockValidation.Prepared) : Prop where
  legacy : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → V4ProofDomain site
  modern : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → SaplingModernValid keys site

theorem V4ProofScope.authorized {keys scope} (support : V4ProofScope keys scope)
    (proofs : ∀ (site : SaplingV4.Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan) :
    SaplingSource keys scope :=
  ⟨fun site raw original => (support.legacy site raw original).authorized (proofs site raw original),support.modern⟩

/-- A proof refusal retains the actual original V4 occurrence, the order
of prior authorizations, and the precise circuit and proof ordinal. -/
def V4ProofRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (job : Job) (circuit : SaplingCircuitKind) (index : Nat) (error : Groth16.CheckError) : Prop :=
  ∃ (site : SaplingV4.Occurrence), site.Original scope.prepared scope.commitments.projection raw ∧
    SourceFailureOrder.Reached (SiteValid keys scope)
      (fun target cause => site.job = target ∧ LegacyRefusal keys site cause)
      (scope.prepared.jobs.filter fun j => j.kind == .sapling) job (.proof circuit index error)

theorem V4ProofRefusal.reached {keys scope raw job circuit index error}
    (source : V4ProofRefusal keys scope raw job circuit index error) :
    ReachedRefusal keys scope job (.proof circuit index error) := by
  obtain ⟨site,original,before,after,ordered,prior,same,bad⟩ := source
  exact ⟨before,after,ordered,prior,.legacy same original bad⟩

/-- Representation and the selected keys rule out inventory and provider
errors at the reported proof site. -/
theorem V4ProofRefusal.proofError {keys scope raw job circuit index error}
    (source : V4ProofRefusal keys scope raw job circuit index error) :
    (∃ decode, error = .proof decode) ∨ error = .equation := by
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := source
  cases bad with
  | spendProof _ _ _ _ bad | outputProof _ _ _ _ _ bad => exact bad.consensus

theorem V4ProofRefusal.excluded_by_equations {keys scope raw job circuit index error}
    (source : V4ProofRefusal keys scope raw job circuit index error)
    (support : ProofScope scope)
    (proofs : ∀ (site : SaplingV4.Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan) :
    False := by
  obtain ⟨site,original,_,_,_,_,_,bad⟩ := source
  let domain := support.legacy site raw original
  obtain ⟨_,checked⟩ := ((domain.authorized (proofs site raw original)).lower original).complete original
  cases checked.symm.trans bad.run

/-- A proof refusal retains the actual original modern occurrence, including
its original transaction and previous outputs, and the complete mixed prefix. -/
def ModernProofRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (job : Job) (circuit : SaplingCircuitKind) (index : Nat) (error : Groth16.CheckError) : Prop :=
  ∃ (site : SaplingAuthorization.Occurrence), site.Original scope.prepared scope.commitments.projection raw ∧
    SaplingV4.candidate scope.commitments.projection job = none ∧
    SourceFailureOrder.Reached (SiteValid keys scope)
      (fun target cause => site.job = target ∧ ModernRefusal keys site cause)
      (scope.prepared.jobs.filter fun j => j.kind == .sapling) job (.proof circuit index error)

theorem ModernProofRefusal.reached {keys scope raw job circuit index error}
    (source : ModernProofRefusal keys scope raw job circuit index error) :
    ReachedRefusal keys scope job (.proof circuit index error) := by
  obtain ⟨site,original,absent,before,after,ordered,prior,same,bad⟩ := source
  exact ⟨before,after,ordered,prior,.modern same original absent bad⟩

theorem ModernProofRefusal.proofError {keys scope raw job circuit index error}
    (source : ModernProofRefusal keys scope raw job circuit index error) :
    (∃ decode, error = .proof decode) ∨ error = .equation := by
  obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := source
  cases bad with
  | spendProof _ bad | outputProof _ _ bad => exact bad.consensus

/-- The first failing proof across both original formats in prepared order.
The failed occurrence is bound to the same original block bytes in either case. -/
def OriginalProofRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (job : Job) (circuit : SaplingCircuitKind) (index : Nat) (error : Groth16.CheckError) : Prop :=
  V4ProofRefusal keys scope raw job circuit index error ∨ ModernProofRefusal keys scope raw job circuit index error

theorem OriginalProofRefusal.reached {keys scope raw job circuit index error}
    (source : OriginalProofRefusal keys scope raw job circuit index error) :
    ReachedRefusal keys scope job (.proof circuit index error) :=
  source.elim V4ProofRefusal.reached ModernProofRefusal.reached

theorem OriginalProofRefusal.proofError {keys scope raw job circuit index error}
    (source : OriginalProofRefusal keys scope raw job circuit index error) :
    (∃ decode, error = .proof decode) ∨ error = .equation :=
  source.elim V4ProofRefusal.proofError ModernProofRefusal.proofError

private theorem legacyScheduled {sha blake parent raw time scope siteRaw} {site : SaplingV4.Occurrence}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw,0,raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (original : site.Original scope.prepared scope.commitments.projection siteRaw) :
    site.job ∈ scope.prepared.jobs ∧ site.job.kind = .sapling := by
  obtain ⟨_,tx,_,atTx,_⟩ := prep.commitments.projection.transaction_at_role original.indexed
  have indexed : scope.prepared.block.transactions[site.job.txIndex]? = some tx := by
    simpa only [prep.binding.2.1] using atTx
  obtain ⟨version,_,_⟩ := UtxoProvenance.v4Fields prep.commitments.projection atTx original.indexed
  have v4 := original.format.2.1
  have old : ¬ SourceModernAuthorization tx := by simp [SourceModernAuthorization,version,v4]
  obtain ⟨spends,outputs⟩ := Zcash.Chain.Historical.SaplingHistory.transactionReadback
    prep.commitments.projection atTx original.indexed
  have bundled : semanticHasSaplingBundle tx = true := by
    have nonempty := original.nonempty
    cases hs : site.transaction.spends <;> cases ho : site.transaction.saplingOutputs <;>
      simp_all [semanticHasSaplingBundle,Zcash.Chain.Historical.SaplingHistory.sourceSpends,
        Zcash.Chain.Historical.SaplingHistory.sourceCommitments,SaplingTreeOccurrences.outputs]
  obtain ⟨_,context⟩ := SaplingAuthorization.contextAt fold atTx
  have member := SaplingAuthorization.saplingJob_member prep.binding.2.2.2 indexed context bundled
  -- `site.job` has the same canonical position and the empty V4 ZIP 243 context.
  exact ⟨by simpa only [old,ite_false,SaplingAuthorization.verifyJob,← original.job] using member,
    (congrArg Job.kind original.job)⟩

-- `Original` fixes the transaction and previous outputs; normalize the other
-- job fields before using membership in the canonical schedule.
private def modernCanonical (scope : MixedBlockValidation.Prepared) (site : SaplingAuthorization.Occurrence) :
    SaplingAuthorization.Occurrence :=
  ⟨SaplingAuthorization.verifyJob scope.prepared.before scope.prepared.block site.job.txIndex site.job.previousOutputs,
    site.transaction,site.balance,site.balanceSpan,site.bindingSig⟩

private theorem modernScheduled {sha blake parent raw time scope siteRaw} {site : SaplingAuthorization.Occurrence}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw,0,raw.size⟩ time scope)
    (transactions : TransactionAdmission parent scope)
    (original : site.Original scope.prepared scope.commitments.projection siteRaw) :
    let actual := modernCanonical scope site
    actual.Original scope.prepared scope.commitments.projection siteRaw ∧ actual.job ∈ scope.prepared.jobs ∧
      SaplingV4.candidate scope.commitments.projection actual.job = none := by
  obtain ⟨tx,atPrepared,_,bundled,_⟩ := original.projected
  have atTx : scope.commitments.projection.block.transactions[site.job.txIndex]? = some tx := by
    simpa only [original.block] using atPrepared
  obtain ⟨planned,other,same,found,role⟩ := prep.commitments.projection.transaction_at_role original.original
  cases Option.some.inj (found.symm.trans atTx)
  have atView := same.symm ▸ original.original
  have branch := (transactions tx (List.mem_of_getElem? atTx)).2.2.1
  obtain ⟨fields,_,_,_⟩ := SaplingAuthorization.source_fields
    (originalFrame prep.commitments.projection) atView original.original role branch
  have member := SaplingAuthorization.saplingJob_member prep.binding.2.2.2 atPrepared original.context bundled
  refine ⟨⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,original.context,original.branch,original.block,original.original,
    original.bytes,original.wire,original.componentWire,original.balance,original.signature,original.projected⟩,?_,?_⟩
  · simpa only [modernCanonical,ite_eq_left fields.modern] using member
  · have indexed := original.original
    cases t : site.transaction <;> rw [t] at indexed <;>
      simp [modernCanonical,SaplingV4.candidate,SaplingAuthorization.verifyJob,semanticBaseJob,indexed,
        ActionAuthorization.TxView.supported]

private theorem orderedCases {α ε : Type} {good : α → Prop} {bad : α → ε → Prop} {jobs : List α}
    (slot : ∀ job ∈ jobs, good job ∨ ∃ error, bad job error) :
    (∀ job ∈ jobs, good job) ∨ ∃ job error, SourceFailureOrder.Reached good bad jobs job error := by
  induction jobs with
  | nil => exact .inl (by simp)
  | cons job rest ih =>
    rcases slot job List.mem_cons_self with valid | ⟨error,bad⟩
    · rcases ih (fun job mem => slot job (List.mem_cons_of_mem _ mem)) with positive |
        ⟨failed,error,before,after,ordered,prior,rejected⟩
      · exact .inl (fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (positive j))
      · exact .inr ⟨failed,error,job::before,after,congrArg (job :: ·) ordered,
          fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (prior j),rejected⟩
    · exact .inr ⟨job,error,[],rest,rfl,by simp,bad⟩

private def SiteProofRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (job : Job) (cause : SaplingCircuitKind × Nat × Groth16.CheckError) : Prop :=
  (∃ (site : SaplingV4.Occurrence), site.job = job ∧ site.Original scope.prepared scope.commitments.projection raw ∧
    LegacyRefusal keys site (.proof cause.1 cause.2.1 cause.2.2)) ∨
  (∃ (site : SaplingAuthorization.Occurrence), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧
    SaplingV4.candidate scope.commitments.projection job = none ∧
    ModernRefusal keys site (.proof cause.1 cause.2.1 cause.2.2))

/-- Derive the first failing original circuit, in a single prepared order
across V4/V5/V6, or source authorization for every original Sapling bundle. -/
theorem ProofScope.cases_of_preparation {keys sha blake parent raw time scope}
    (support : ProofScope scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw,0,raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) :
    SaplingSource keys scope ∨
      ∃ job circuit index error, OriginalProofRefusal keys scope raw job circuit index error := by
  let jobs := scope.prepared.jobs.filter fun j => j.kind == .sapling
  have slots (job) (mem : job ∈ jobs) : SiteValid keys scope job ∨ ∃ error, SiteProofRefusal keys scope raw job error := by
    obtain ⟨member,kind⟩ := List.mem_filter.mp mem
    have sapling : job.kind = .sapling := by cases h : job.kind <;> first | rfl | rw [h] at kind; cases kind
    rcases SaplingOriginal.original prep fold transactions member sapling with
      ⟨site,same,original⟩ | ⟨site,same,original,absent⟩
    · rcases (support.legacy site raw original).cases_of_original (keys := keys) original with valid | ⟨c,i,e,bad⟩
      · exact .inl (.inl ⟨site,raw,same,original,valid.lower original⟩)
      · exact .inr ⟨⟨c,i,e⟩,.inl ⟨site,same,original,bad⟩⟩
    · rcases (support.modern site raw original).cases_of_original (keys := keys) original with valid | ⟨c,i,e,bad⟩
      · exact .inl (.inr ⟨site,raw,same,original,absent,valid.lower original⟩)
      · exact .inr ⟨⟨c,i,e⟩,.inr ⟨site,same,original,absent,bad⟩⟩
  rcases orderedCases slots with positive | ⟨job,⟨c,i,e⟩,before,after,ordered,prior,bad⟩
  · have inventory : Source keys scope := by
      intro job mem kind
      exact positive job (List.mem_filter.mpr ⟨mem,by rw [kind]; rfl⟩)
    obtain ⟨_,checked⟩ := inventory.complete
    have noRefusal {job cause} (member : job ∈ scope.prepared.jobs) (kind : job.kind = .sapling)
        (bad : SiteRefusal keys scope job cause) : False := by
      have mem : job ∈ jobs := List.mem_filter.mpr ⟨member,by rw [kind]; rfl⟩
      obtain ⟨before,after,ordered⟩ := List.append_of_mem mem
      have stopped : ReachedRefusal keys scope job cause :=
        ⟨before,after,ordered,fun job mem => positive job (ordered.symm ▸ List.mem_append_left _ mem),bad⟩
      cases checked.symm.trans stopped.checkLocal
    refine .inl ⟨?_,?_⟩
    · intro site siteRaw original
      rcases (support.legacy site siteRaw original).cases_of_original (keys := keys) original with valid | ⟨c,i,e,bad⟩
      · exact valid
      · obtain ⟨member,kind⟩ := legacyScheduled prep fold original
        exact (noRefusal member kind (.legacy rfl original bad)).elim
    · intro site siteRaw original
      obtain ⟨physical,member,absent⟩ := modernScheduled prep transactions original
      rcases (support.modern _ siteRaw physical).cases_of_original (keys := keys) physical with valid | ⟨c,i,e,bad⟩
      · refine ⟨⟨valid.represented.spends,valid.represented.outputs,valid.represented.digest⟩,?_⟩
        intro plan fields
        exact valid.equations plan ⟨⟨fields.spends,fields.outputs,fields.binding⟩,fields.message⟩
      · exact (noRefusal member rfl (.modern rfl physical absent bad)).elim
  · rcases bad with ⟨site,same,original,bad⟩ | ⟨site,same,original,absent,bad⟩
    · exact .inr ⟨job,c,i,e,.inl ⟨site,original,before,after,ordered,prior,same,bad⟩⟩
    · exact .inr ⟨job,c,i,e,.inr ⟨site,original,absent,before,after,ordered,prior,same,bad⟩⟩

/-- The V4 specialization uses the same mixed traversal, with independent
modern source validity excluding the modern failure branch. -/
theorem V4ProofScope.cases_of_preparation {keys sha blake parent raw time scope}
    (support : V4ProofScope keys scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw,0,raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) :
    SaplingSource keys scope ∨
      ∃ job circuit index error, V4ProofRefusal keys scope raw job circuit index error := by
  let mixed : ProofScope scope := ⟨support.legacy,fun site raw original =>
    let valid := support.modern site raw original
    ⟨valid.represented,fun plan fields => ⟨(valid.equations plan fields).1,(valid.equations plan fields).2.1⟩⟩⟩
  rcases mixed.cases_of_preparation (keys := keys) prep fold transactions with good | ⟨job,c,i,e,bad⟩
  · exact .inl good
  · rcases bad with legacy | ⟨site,original,_,_,_,_,_,_,bad⟩
    · exact .inr ⟨job,c,i,e,legacy⟩
    · obtain ⟨_,checked⟩ := ((support.modern site raw original).lower original).complete
      cases checked.symm.trans bad.run

end Zcash.Validation.Historical.SaplingGroth16
