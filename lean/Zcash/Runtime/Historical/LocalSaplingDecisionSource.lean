module

public import Zcash.Runtime.Historical.LocalOriginalFailuresSapling
public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.LocalSaplingDecisionFields
import all Zcash.Runtime.Historical.LocalOriginalFailuresSapling
import all Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingGroth16.Local
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.SaplingGroth16.Inventory
import all Zcash.Validation.Historical.SaplingOwnership

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe
open SaplingAuthorization (Plan Rows PointRole)

/-- A failure on the representable original domain is either a source
authorization refusal or a reached, indexed small-order point. -/
inductive DecisionSiteRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job) :
    InventoryError Groth16.CheckError → Prop where
  | authorization {error} : SiteRefusal keys scope job error → DecisionSiteRefusal keys scope job error
  | legacyPoint {site : SaplingV4.Occurrence} {raw} {role : PointRole} {i : Nat} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw →
      buildV4Fields site = .error (.pointAt role i .smallOrder) →
      LegacyPointAt site role i .smallOrder →
      DecisionSiteRefusal keys scope job (.signature (.fields job (.pointAt role i .smallOrder)))
  | modernPoint {site : SaplingAuthorization.Occurrence} {raw} {role : PointRole} {i : Nat} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw →
      SaplingV4.candidate scope.commitments.projection job = none →
      RedJubjub.build site = .error (.pointAt role i .smallOrder) →
      ModernPointAt site role i .smallOrder →
      DecisionSiteRefusal keys scope job (.signature (.fields job (.pointAt role i .smallOrder)))

def DecisionReachedRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job)
    (error : InventoryError Groth16.CheckError) : Prop :=
  SourceFailureOrder.Reached (SiteValid keys scope) (DecisionSiteRefusal keys scope)
    (scope.prepared.jobs.filter fun j => j.kind == .sapling) job error

private theorem DecisionSiteRefusal.check {keys scope job error} (source : DecisionSiteRefusal keys scope job error) :
    checkSite keys scope job = .error (.authorization job error) := by
  cases source with
  | authorization bad => exact SiteRefusal.check bad
  | @legacyPoint site raw role i same original fields _ =>
    subst job
    have selected := original.toSelected.selected
    have bad : checkOriginalV4 keys site = .error (.signature (.fields site.job (.pointAt role i .smallOrder))) := by
      simp [checkOriginalV4, fields, Except.mapError, bind, Except.bind]
    unfold checkSite
    split
    · rename_i actual found
      cases Option.some.inj (found.symm.trans selected)
      simp [bad, Except.mapError, bind, Except.bind]
    · rename_i miss; rw [selected] at miss; cases miss
  | @modernPoint site raw role i same original absent fields _ =>
    subst job
    have skip := modern_skip absent
    have selected := original.selected
    have bad : checkOriginal keys site = .error (.signature (.fields site.job (.pointAt role i .smallOrder))) := by
      simp [checkOriginal, checkInventory, RedJubjub.checkOriginal, fields, Except.mapError, bind, Except.bind]
    unfold checkSite
    split
    · rename_i hit; rw [skip] at hit; cases hit
    · split
      · rename_i hit; rw [selected] at hit; cases hit
      · rename_i actual found
        cases Option.some.inj (found.symm.trans selected)
        simp [bad, Except.mapError, bind, Except.bind]

/-- Every checked predecessor passes independently. In particular, a
small-order point in the unvisited suffix cannot mask an earlier refusal. -/
theorem DecisionReachedRefusal.checkLocal {keys scope job error}
    (source : DecisionReachedRefusal keys scope job error) :
    checkLocal keys scope = .error (.authorization job error) := by
  obtain ⟨before, after, ordered, earlier, bad⟩ := source
  have run (prior : List Job) (positive : ∀ j ∈ prior, SiteValid keys scope j) :
      checkJobs keys scope (prior ++ job :: after) = .error (.authorization job error) := by
    induction prior with
    | nil => simp [checkJobs, bad.check, bind, Except.bind]
    | cons j rest ih =>
      obtain ⟨_, checked⟩ := (positive j List.mem_cons_self).check
      have next := ih (fun row mem => positive row (List.mem_cons_of_mem _ mem))
      simp [checkJobs, checked, next, bind, Except.bind]
  have stopped := run before earlier
  rw [← ordered] at stopped
  simp only [SaplingGroth16.checkLocal, bind, Except.bind, stopped]

-- Both the signature and proof passes preserve the first failing pair.
private theorem rowCases {α β : Type} {valid : α → β → Prop} {xs : List α} {ys : List β}
    (lengths : xs.length = ys.length) : Rows valid xs ys ∨ ∃ i, BadPair valid xs ys i := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl .nil
    | cons => simp at lengths
  | cons x rest ih =>
    cases ys with
    | nil => simp at lengths
    | cons y tail =>
      by_cases good : valid x y
      · rcases ih (by simpa using lengths) with signed | ⟨index,before,prior,a,b,after,trailing,left,right,ordinal,earlier,bad⟩
        · exact .inl (.cons good signed)
        · exact .inr ⟨index+1,x::before,y::prior,a,b,after,trailing,
            by simp [left],by simp [right],by simp [ordinal],.cons good earlier,bad⟩
      · exact .inr ⟨0,[],[],x,y,rest,tail,rfl,rfl,rfl,.nil,good⟩

private theorem proofCases {keys : Keys} {raw : ByteArray} {kind : SaplingCircuitKind}
    {inputs : List kind.Inputs} {spans : List Span} (lengths : inputs.length = spans.length) :
    EquationRows keys raw kind inputs spans ∨
      ∃ index error, ProofRefusalAt keys raw kind inputs spans index error := by
  rcases rowCases (valid := fun i span => Groth16.SaplingProofEquation (keys.get kind) i (span.extract raw))
    lengths with valid | ⟨index,before,prior,i,span,after,rest,left,right,ordinal,earlier,bad⟩
  · exact .inl valid
  · cases h : Groth16.checkSaplingProof (keys.get kind) i (span.extract raw) with
    | ok u => cases u; exact (bad (Groth16.checkSaplingProof_iff.mp h)).elim
    | error e => exact .inr ⟨index,e,before,prior,i,span,after,rest,left,right,ordinal,earlier,.of_error h⟩

private theorem legacyCases {keys raw job} {scope : MixedBlockValidation.Prepared} {site : SaplingV4.Occurrence}
    (same : site.job = job) (original : site.Original scope.prepared scope.commitments.projection raw)
    (represented : LegacyDecisionFields site) :
    SiteValid keys scope job ∨ ∃ error, DecisionSiteRefusal keys scope job error := by
  classical
  rcases represented.build_cases with ⟨fields,built⟩ | ⟨role,i,failed,point⟩
  swap
  · exact .inr ⟨_, .legacyPoint same original failed point⟩
  obtain ⟨zip, planned⟩ :=
    (Zcash.Transaction.SignatureDigest.V4.plan_context_iff site.transaction site.context).mpr original.contextValid
  obtain ⟨bytes, assembled⟩ := Zcash.Transaction.SignatureDigest.V4.plan_finalMessage Blake2b256.hash planned
  have message : SaplingV4.message Blake2b256.hash site = .ok (Blake2b256.hash zip.finalPerson bytes) := by
    simp [SaplingV4.message, Zcash.Transaction.SignatureDigest.V4.digest, planned, assembled,
      bind, Except.bind, pure, Except.pure]
  let plan : Plan := ⟨fields.val, Blake2b256.hash zip.finalPerson bytes⟩
  have source : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan :=
    ⟨fields.property, (SaplingV4.message_iff original.wire).mp message⟩
  have refused (error) (evidence : LegacyRefusal keys site error) :
      SiteValid keys scope job ∨ ∃ error, DecisionSiteRefusal keys scope job error :=
    .inr ⟨error, .authorization (.legacy same original evidence)⟩
  rcases rowCases (valid := V4SpendSignature site plan.message) source.toSourceFields.spends.lengths with
    signed | ⟨index,refusedRow⟩
  · by_cases binding : SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
        plan.bindingKey plan.message site.bindingSignature
    · have spendAligned : plan.spends.length = (site.transaction.spends.map (·.proofSpan)).length := by
        simpa only [List.length_map] using source.toSourceFields.spends.lengths.symm
      have outputAligned : plan.outputs.length = (site.transaction.saplingOutputs.map (·.proofSpan)).length := by
        simpa only [List.length_map] using source.toSourceFields.outputs.lengths.symm
      rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .spend) spendAligned with
        spend | ⟨_,_,bad⟩
      · rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .output) outputAligned with
          output | ⟨_,_,bad⟩
        · exact .inl (.inl ⟨site,raw,same,original,plan,source,signed,binding,spend,output⟩)
        · obtain ⟨_,checked⟩ := proofRows spend 0
          exact refused _ (.outputProof built message signed binding checked bad)
      · exact refused _ (.spendProof built message signed binding bad)
    · exact refused _ (.binding built message signed binding)
  · exact refused _ (.spend built message refusedRow)

private theorem modernDigest_eq {site : SaplingAuthorization.Occurrence} {digest tree}
    (wire : site.transaction.Wire) (message : SaplingAuthorization.signingTree site = .ok tree)
    (given : site.transaction.CommonMessage Blake2b256.hash site.job.previousOutputs digest) :
    digest = tree.eval Blake2b256.hash := by
  have derived := SaplingAuthorization.signingTree_sound (hash := Blake2b256.hash) wire message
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

private theorem modernCases {keys raw job} {scope : MixedBlockValidation.Prepared} {site : SaplingAuthorization.Occurrence}
    (same : site.job = job) (original : site.Original scope.prepared scope.commitments.projection raw)
    (absent : SaplingV4.candidate scope.commitments.projection job = none)
    (represented : ModernDecisionFields site) :
    SiteValid keys scope job ∨ ∃ error, DecisionSiteRefusal keys scope job error := by
  classical
  obtain ⟨tree,message⟩ := SaplingAuthorization.signingTree_complete represented.digest
  rcases represented.build_cases message with ⟨built,planned⟩ | ⟨role,i,failed,point⟩
  swap
  · exact .inr ⟨_, .modernPoint same original absent failed point⟩
  have fields := built.property.1
  have digestAt : tree.eval Blake2b256.hash = built.val.message := by
    obtain ⟨actual,found,digest⟩ := built.property.2
    rw [← Except.ok.inj (found.symm.trans message)]
    exact digest
  have refused (error) (evidence : ModernRefusal keys site error) :
      SiteValid keys scope job ∨ ∃ error, DecisionSiteRefusal keys scope job error :=
    .inr ⟨error, .authorization (.modern same original absent evidence)⟩
  obtain ⟨spendCount,sigCount,outputCount,_⟩ := SaplingAuthorization.Occurrence.inventory original
  have sigAligned := fields.spends.lengths.symm.trans sigCount.symm
  rcases rowCases (valid := fun i span => Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid
      RedJubjub.group RedJubjub.crypto i.rk built.val.message (span.extract site.transaction.bytes)) sigAligned with
    signed | ⟨index,refusedRow⟩
  · obtain ⟨signedRows,earlier⟩ := spendsModern signed 0
    by_cases binding : RedJubjub.Binding site built.val
    · let checked : RedJubjub.Checked site := ⟨built.val,fields,built.property.2,signedRows.down,binding⟩
      have auth : RedJubjub.checkOriginal site = .ok checked := by
        have bound := (Primitives.RedJubjub.tx_iff _ _ _ _).mpr binding
        simp only [RedJubjub.checkOriginal, planned, earlier, Except.mapError, bind, Except.bind,
          dite_eq_left bound, pure, Except.pure]
        rfl
      rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .spend)
        (fields.spends.lengths.symm.trans spendCount.symm) with spend | ⟨_,_,bad⟩
      · rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .output)
          (fields.outputs.lengths.symm.trans outputCount.symm) with output | ⟨_,_,bad⟩
        · refine .inl (.inr ⟨site,raw,same,original,absent,original.wire,represented.digest,built.val.toFields,fields,?_⟩)
          intro digest given
          have digest_eq := (modernDigest_eq original.wire message given).trans digestAt
          cases digest_eq
          exact ⟨signed,binding,spend,output⟩
        · obtain ⟨_,spendRows⟩ := proofRows spend 0
          exact refused _ (.outputProof auth spendRows bad)
      · exact refused _ (.spendProof auth bad)
    · exact refused _ (.binding planned earlier binding)
  · exact refused _ (.spend planned refusedRow)

private theorem orderedCases {keys scope jobs}
    (slots : ∀ job ∈ jobs, SiteValid keys scope job ∨ ∃ e, DecisionSiteRefusal keys scope job e) :
    (∀ job ∈ jobs, SiteValid keys scope job) ∨
      ∃ job e, SourceFailureOrder.Reached (SiteValid keys scope) (DecisionSiteRefusal keys scope) jobs job e := by
  induction jobs with
  | nil => exact .inl (by simp)
  | cons job rest ih =>
    rcases slots job List.mem_cons_self with valid | ⟨e,bad⟩
    · rcases ih (fun job mem => slots job (List.mem_cons_of_mem _ mem)) with positive |
        ⟨failed,e,before,after,ordered,prior,refused⟩
      · exact .inl (fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (positive j))
      · exact .inr ⟨failed,e,job::before,after,congrArg (job :: ·) ordered,
          fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (prior j),refused⟩
    · exact .inr ⟨job,e,[],rest,rfl,by simp,bad⟩

/-- The original preparation fixes one mixed schedule. A refusal at a site
requires only the checks actually preceding it; the suffix is unrestricted. -/
theorem decisionCasesOfPreparation {keys parent input scope} (prep : LocalSource.Preparation parent input scope)
    (legacy : ∀ (site : SaplingV4.Occurrence), site.Original scope.prepared scope.commitments.projection input.raw →
      LegacyDecisionFields site)
    (modern : ∀ (site : SaplingAuthorization.Occurrence),
      site.Original scope.prepared scope.commitments.projection input.raw → ModernDecisionFields site) :
    Source keys scope ∨ ∃ job error, DecisionReachedRefusal keys scope job error := by
  let jobs := scope.prepared.jobs.filter fun j => j.kind == .sapling
  have slots (job) (mem : job ∈ jobs) : SiteValid keys scope job ∨ ∃ e, DecisionSiteRefusal keys scope job e := by
    obtain ⟨member,kind⟩ := List.mem_filter.mp mem
    have sapling : job.kind = .sapling := by
      cases h : job.kind <;> first | rfl | rw [h] at kind; cases kind
    rcases LocalOriginalGates.SaplingOriginal.original prep.original prep.fold prep.transactions member sapling with
      ⟨site,same,original⟩ | ⟨site,same,original,absent⟩
    · exact legacyCases same original (legacy site original)
    · exact modernCases same original absent (modern site original)
  rcases orderedCases slots with positive | negative
  · exact .inl (fun job mem kind => positive job (List.mem_filter.mpr ⟨mem,by rw [kind]; rfl⟩))
  · exact .inr negative

end Zcash.Validation.Historical.SaplingGroth16
