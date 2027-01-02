module

public import Zcash.Runtime.Historical.LocalOriginalFailuresSapling
public import Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
import all Zcash.Runtime.Historical.LocalOriginalGatesSapling
import Zcash.Chain.Historical.SaplingV4Proofs
import Zcash.Chain.Historical.SaplingReadbackProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Plan Rows)
open Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates (SaplingV4Valid)

/-- The non-proof part of the V4 Sapling authorization. Original scalar and
point representations and the original signature equations are required,
but neither success nor failure of either proof circuit is assumed. -/
structure V4ProofDomain (site : SaplingV4.Occurrence) : Prop where
  represented : SaplingV4.Domain RedJubjub.group site
  signatures : ∀ plan : Plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan →
    Rows (V4SpendSignature site plan.message) site.transaction.spends plan.spends ∧
    SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
      plan.bindingKey plan.message site.bindingSignature

private theorem equalLength {r : α → β → Prop} {xs ys} (rows : Rows r xs ys) :
    xs.length = ys.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [ih]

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
    simpa only [List.length_map] using (equalLength source.toSourceFields.spends).symm
  have outputLength : plan.outputs.length = (site.transaction.saplingOutputs.map (·.proofSpan)).length := by
    simpa only [List.length_map] using (equalLength source.toSourceFields.outputs).symm
  rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .spend) spendLength with
    spends | ⟨index,error,bad⟩
  · rcases proofCases (keys := keys) (raw := site.transaction.bytes) (kind := .output) outputLength with
      outputs | ⟨index,error,bad⟩
    · refine .inl ⟨domain.represented,?_⟩
      intro other otherSource
      cases originalPlanUnique original source otherSource
      exact ⟨signed,binding,spends,outputs⟩
    · obtain ⟨_,checked⟩ := proofRows spends 0
      exact .inr ⟨.output,index,error,.outputProof built message signed binding checked bad⟩
  · exact .inr ⟨.spend,index,error,.spendProof built message signed binding bad⟩

open Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

/-- The two original proof equations, in their own circuit and wire order. -/
def V4ProofEquations (keys : Keys) (site : SaplingV4.Occurrence) (plan : Plan) : Prop :=
  EquationRows keys site.transaction.bytes .spend plan.spends (site.transaction.spends.map (·.proofSpan)) ∧
  EquationRows keys site.transaction.bytes .output plan.outputs (site.transaction.saplingOutputs.map (·.proofSpan))

theorem v4ProofEquations_of_source {keys scope raw plan} {site : SaplingV4.Occurrence} (source : SaplingSource keys scope)
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (fields : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan) :
    V4ProofEquations keys site plan :=
  ((source.legacy site raw original).equations plan fields).2.2

/-- All represented V4 occurrences may have valid or invalid proofs. In a
mixed-format block, modern Sapling authorizations remain source-valid. -/
structure V4ProofScope (keys : Keys) (scope : MixedBlockValidation.Prepared) : Prop where
  legacy : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → V4ProofDomain site
  modern : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw → SaplingModernValid keys site

theorem V4ProofScope.authorized {keys scope} (support : V4ProofScope keys scope)
    (proofs : ∀ (site : SaplingV4.Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan) :
    SaplingSource keys scope := by
  refine ⟨?_,support.modern⟩
  intro site raw original
  let domain := support.legacy site raw original
  refine ⟨domain.represented,?_⟩
  intro plan fields
  exact ⟨(domain.signatures plan fields).1,(domain.signatures plan fields).2,proofs site raw original plan fields⟩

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

private theorem contextsLength {parent height before after txs}
    (fold : SourceOrdinaries parent height before txs after) :
    after.contextsRev.length = before.contextsRev.length + txs.length := by
  induction fold with
  | empty => simp
  | append step _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,contexts,_,_⟩ := step.spendAndReplace
    simp only [contexts,List.length_cons] at ih
    simp only [List.length_cons]
    omega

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
  obtain ⟨coinbase,ordinary,_,_,_,_,folded,txs,_,_,_,_,_,_,steps,_,_,_,_,_,contexts,_⟩ := fold
  have length : scope.prepared.scriptContexts.length = scope.prepared.block.transactions.length := by
    rw [contexts,List.length_reverse,contextsLength steps,prep.binding.2.1,txs]
    simp [sourceCoinbaseFold,Nat.add_comm]
  have bounded : site.job.txIndex < scope.prepared.scriptContexts.length := by
    rw [length]
    exact (List.getElem?_eq_some_iff.mp indexed).1
  have member := SaplingAuthorization.saplingJob_member prep.binding.2.2.2 indexed
    (List.getElem?_eq_getElem bounded) bundled
  -- `site.job` has the same canonical position and the empty V4 ZIP 243 context.
  exact ⟨by simpa only [old,ite_false,SaplingAuthorization.verifyJob,← original.job] using member,
    (congrArg Job.kind original.job)⟩

private theorem orderedCases {keys scope raw} {jobs : List Job}
    (slot : ∀ job ∈ jobs, SiteValid keys scope job ∨
      ∃ site : SaplingV4.Occurrence, ∃ circuit index error, site.job = job ∧
        site.Original scope.prepared scope.commitments.projection raw ∧ LegacyRefusal keys site (.proof circuit index error)) :
    (∀ job ∈ jobs, SiteValid keys scope job) ∨
      ∃ job, ∃ site : SaplingV4.Occurrence, ∃ circuit index error,
        site.job = job ∧ site.Original scope.prepared scope.commitments.projection raw ∧
        SourceFailureOrder.Reached (SiteValid keys scope)
          (fun target cause => site.job = target ∧ LegacyRefusal keys site cause) jobs job (.proof circuit index error) := by
  induction jobs with
  | nil => exact .inl (by simp)
  | cons job rest ih =>
    rcases slot job List.mem_cons_self with valid | ⟨site,circuit,index,error,same,original,bad⟩
    · rcases ih (fun job mem => slot job (List.mem_cons_of_mem _ mem)) with positive |
        ⟨failed,site,circuit,index,error,same,original,before,after,ordered,prior,rejected⟩
      · exact .inl (fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (positive j))
      · exact .inr ⟨failed,site,circuit,index,error,same,original,job::before,after,
          congrArg (job :: ·) ordered,
          fun j mem => (List.mem_cons.mp mem).elim (fun h => h ▸ valid) (prior j),rejected⟩
    · exact .inr ⟨job,site,circuit,index,error,same,original,[],rest,rfl,by simp,same,bad⟩

/-- Derive the first failing V4 circuit in the canonical prepared job order,
or source authorization for every original Sapling bundle. -/
theorem V4ProofScope.cases_of_preparation {keys sha blake parent raw time scope}
    (support : V4ProofScope keys scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw,0,raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) :
    SaplingSource keys scope ∨
      ∃ job circuit index error, V4ProofRefusal keys scope raw job circuit index error := by
  let jobs := scope.prepared.jobs.filter fun j => j.kind == .sapling
  have slots (job) (mem : job ∈ jobs) : SiteValid keys scope job ∨
      ∃ site : SaplingV4.Occurrence, ∃ circuit index error, site.job = job ∧
        site.Original scope.prepared scope.commitments.projection raw ∧ LegacyRefusal keys site (.proof circuit index error) := by
    obtain ⟨member,kind⟩ := List.mem_filter.mp mem
    have sapling : job.kind = .sapling := by cases h : job.kind <;> first | rfl | rw [h] at kind; cases kind
    rcases SaplingOriginal.original prep fold transactions member sapling with
      ⟨site,same,original⟩ | ⟨site,same,original,modern⟩
    · rcases (support.legacy site raw original).cases_of_original (keys := keys) original with valid | bad
      · exact .inl (.inl ⟨site,raw,same,original,valid.lower original⟩)
      · obtain ⟨circuit,index,error,bad⟩ := bad
        exact .inr ⟨site,circuit,index,error,same,original,bad⟩
    · exact .inl (.inr ⟨site,raw,same,original,modern,(support.modern site raw original).lower original⟩)
  rcases orderedCases slots with positive | ⟨job,site,circuit,index,error,same,original,reached⟩
  · have inventory : Source keys scope := by
      intro job mem kind
      exact positive job (List.mem_filter.mpr ⟨mem,by rw [kind]; rfl⟩)
    obtain ⟨_,checked⟩ := inventory.complete
    refine .inl ⟨?_,support.modern⟩
    intro site siteRaw original
    rcases (support.legacy site siteRaw original).cases_of_original (keys := keys) original with valid | ⟨circuit,index,error,bad⟩
    · exact valid
    · have scheduled := legacyScheduled prep fold original
      have mem : site.job ∈ jobs := List.mem_filter.mpr ⟨scheduled.1,by rw [scheduled.2]; rfl⟩
      obtain ⟨before,after,ordered⟩ := List.append_of_mem mem
      have stopped : ReachedRefusal keys scope site.job (.proof circuit index error) :=
        ⟨before,after,ordered,fun job mem => positive job (ordered.symm ▸ List.mem_append_left _ mem),
          .legacy rfl original bad⟩
      cases checked.symm.trans stopped.checkLocal
  · exact .inr ⟨job,circuit,index,error,site,original,reached⟩

end Zcash.Validation.Historical.SaplingGroth16
