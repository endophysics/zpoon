module

public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.LocalOriginalFailuresSapling
public import Zcash.Runtime.Historical.LocalOriginalDecision
public import Zcash.Runtime.Historical.LocalSaplingPointReadback
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Validation.Historical.SaplingGroth16.Local
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.SaplingGroth16.SourceFailure
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Rows)

attribute [local simp] bind Except.bind pure Except.pure throw throwThe MonadExceptOf.throw

private theorem modernSpend_of_error {site : SaplingAuthorization.Occurrence} {plan : SaplingAuthorization.Plan}
    {index} (failed : RedJubjub.checkSpends site.transaction.bytes plan.message 0 plan.spends
      site.component.spendAuthSigs = .error (some index)) : ModernSpendRefusal site plan index := by
  let valid := fun (i : Zcash.Pools.Sapling.Statement.SpendInputs) (span : Zcash.Encoding.Fields.Span) =>
    Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid RedJubjub.group RedJubjub.crypto
      i.rk plan.message (span.extract site.transaction.bytes)
  have walk xs ys start (h : RedJubjub.checkSpends site.transaction.bytes plan.message start xs ys = .error (some index)) :
      ∃ offset, index = start + offset ∧ BadPair valid xs ys offset := by
    induction xs generalizing ys start with
    | nil => cases ys <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
        by_cases yes : Primitives.RedJubjub.verifyPoint RedJubjub.group.spendBase x.rk plan.message.val
            (y.extract site.transaction.bytes) = true
        · cases rest : RedJubjub.checkSpends site.transaction.bytes plan.message (start + 1) xs ys with
          | ok out => simp [RedJubjub.checkSpends, yes, rest] at h
          | error e =>
            have eq : e = some index := by simpa [RedJubjub.checkSpends, yes, rest] using h
            obtain ⟨i,atI,before,prior,a,b,after,trailing,left,right,rfl,good,bad⟩ := ih ys (start+1) (eq ▸ rest)
            exact ⟨before.length+1,by omega,x::before,y::prior,a,b,after,trailing,
              by simp [left],by simp [right],rfl,.cons ((Primitives.RedJubjub.tx_iff _ _ _ _).mp yes) good,bad⟩
        · have atI : start = index := by simpa [RedJubjub.checkSpends, yes] using h
          exact ⟨0,by omega,[],[],x,y,xs,ys,rfl,rfl,rfl,.nil,
            fun good => yes ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr good)⟩
  obtain ⟨offset,same,bad⟩ := walk _ _ 0 failed
  simpa [ModernSpendRefusal, same, valid] using bad

private theorem legacySpend_of_error {site : SaplingV4.Occurrence} {plan : SaplingAuthorization.Plan}
    {index job} (failed : checkSpendSignatures site plan.message 0 site.transaction.spends plan.spends =
      .error (.invalid job (some index))) : job = site.job ∧ LegacySpendRefusal site plan index := by
  have walk xs ys start (h : checkSpendSignatures site plan.message start xs ys = .error (.invalid job (some index))) :
      ∃ offset, job = site.job ∧ index = start + offset ∧ BadPair (V4SpendSignature site plan.message) xs ys offset := by
    induction xs generalizing ys start with
    | nil => cases ys <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
        by_cases yes : SaplingV4.verifyPoint site.policy RedJubjub.group.spendBase y.rk plan.message
            (x.spendAuthSigSpan.extract site.transaction.bytes) = true
        · cases rest : checkSpendSignatures site plan.message (start + 1) xs ys with
          | ok out => simp [checkSpendSignatures, yes, rest] at h
          | error e =>
            have eq : e = .invalid job (some index) := by simpa [checkSpendSignatures, yes, rest] using h
            obtain ⟨i,same,atI,before,prior,a,b,after,trailing,left,right,rfl,good,bad⟩ := ih ys (start+1) (eq ▸ rest)
            exact ⟨before.length+1,same,by omega,x::before,y::prior,a,b,after,trailing,
              by simp [left],by simp [right],rfl,.cons ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp yes) good,bad⟩
        · obtain ⟨same,atI⟩ : site.job = job ∧ start = index := by simpa [checkSpendSignatures, yes] using h
          exact ⟨0,same.symm,by omega,[],[],x,y,xs,ys,rfl,rfl,rfl,.nil,
            fun good => yes ((SaplingV4.verifyPoint_iff _ _ _ _ _).mpr good)⟩
  obtain ⟨offset,atJob,same,bad⟩ := walk _ _ 0 failed
  exact ⟨atJob,by simpa [LegacySpendRefusal, same] using bad⟩

private theorem checkRows_error_form {valid : ProofValidity} {ε} (verify : Verify valid ε) kind raw xs spans start e
    (failed : checkRows verify raw kind start xs spans = .error e) :
    (∃ i, e = .shape kind i) ∨ ∃ i cause, e = .proof kind i cause := by
  induction xs generalizing spans start with
  | nil =>
    cases spans with
    | nil => cases failed
    | cons => exact .inl ⟨_,(Except.error.inj failed).symm⟩
  | cons x xs ih =>
    cases spans with
    | nil => exact .inl ⟨_,(Except.error.inj failed).symm⟩
    | cons span spans =>
      cases head : verify kind x (span.extract raw) with
      | error err => exact .inr ⟨_,err,(by simpa [checkRows, head, Except.mapError] using failed.symm)⟩
      | ok proof =>
        cases tail : checkRows verify raw kind (start+1) xs spans with
        | ok rows => simp [checkRows, head, tail, Except.mapError] at failed
        | error reason =>
          have same : reason = e := by simpa [checkRows, head, tail, Except.mapError] using failed
          exact ih spans (start+1) (same ▸ tail)

private theorem checkRows_no_signature {valid : ProofValidity} {ε} {verify : Verify valid ε}
    {raw kind start xs spans e} (failed : checkRows verify raw kind start xs spans = .error (.signature e)) : False := by
  rcases checkRows_error_form verify kind raw xs spans start _ failed with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

private theorem checkRows_proof_kind {valid : ProofValidity} {ε} {verify : Verify valid ε}
    {raw kind start xs spans c i e} (failed : checkRows verify raw kind start xs spans = .error (.proof c i e)) :
    c = kind := by
  rcases checkRows_error_form verify kind raw xs spans start _ failed with ⟨_, h⟩ | ⟨_, _, h⟩
  · cases h
  · cases h
    rfl

private theorem checkSpendSignatures_no_binding {site digest start xs ys j}
    (failed : checkSpendSignatures site digest start xs ys = .error (.invalid j none)) : False := by
  induction xs generalizing ys start with
  | nil => cases ys <;> cases failed
  | cons x xs ih =>
    cases ys with
    | nil => cases failed
    | cons y ys =>
      by_cases good : SaplingV4.verifyPoint site.policy RedJubjub.group.spendBase y.rk digest
          (x.spendAuthSigSpan.extract site.transaction.bytes) = true
      · cases tail : checkSpendSignatures site digest (start+1) xs ys with
        | ok rows => simp [checkSpendSignatures, good, tail] at failed
        | error e =>
          have eq : e = .invalid j none := by simpa [checkSpendSignatures, good, tail] using failed
          exact ih (eq ▸ tail)
      · simp [checkSpendSignatures, good] at failed

private inductive AuthorizationFault : InventoryError Groth16.CheckError → Prop where
  | signature {j i} : AuthorizationFault (.signature (.invalid j i))
  | proof {c i e} : AuthorizationFault (.proof c i e)

private theorem modern_of_error {keys site e} (fault : AuthorizationFault e)
    (failed : checkOriginal keys site = .error e) : ModernRefusal keys site e := by
  have failed := failed
  unfold checkOriginal checkInventory at failed
  cases signatures : RedJubjub.checkOriginal site with
  | error reason =>
    have same : InventoryError.signature reason = e := by simpa [signatures, Except.mapError] using failed
    subst e
    cases fault with
    | @signature j i =>
      unfold RedJubjub.checkOriginal at signatures
      cases fields : RedJubjub.build site with
      | error reason => simp [fields, Except.mapError] at signatures
      | ok plan =>
        cases spends : RedJubjub.checkSpends site.transaction.bytes plan.val.message 0 plan.val.spends
            site.component.spendAuthSigs with
        | error reason =>
          cases reason with
          | none => simp [fields, spends, Except.mapError] at signatures
          | some n =>
            have ⟨rfl,rfl⟩ : site.job = j ∧ some n = i := by
              simpa [fields, spends, Except.mapError] using signatures
            exact .spend fields (modernSpend_of_error spends)
        | ok signed =>
          by_cases yes : Primitives.RedJubjub.verifyPoint RedJubjub.group.randomnessBase plan.val.bindingKey
              plan.val.message.val site.bindingSignature = true
          · simp [fields, spends, yes, Except.mapError] at signatures
          · have ⟨rfl,rfl⟩ : site.job = j ∧ none = i := by
              simpa [fields, spends, yes, Except.mapError] using signatures
            exact .binding fields spends (fun good => yes ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr good))
  | ok signed =>
    cases spent : checkRows keys.verify site.transaction.bytes .spend 0 signed.plan.spends site.component.spendProofs with
    | error err =>
      have same : err = e := by simpa [signatures, spent, Except.mapError] using failed
      subst err
      cases fault with
      | signature => exact (checkRows_no_signature spent).elim
      | @proof c i error =>
        have same : c = .spend := checkRows_proof_kind spent
        subst c
        exact .spendProof signatures (ProofRefusalAt.of_error 0 (by simpa only [Nat.zero_add] using spent))
    | ok spentRows =>
      cases outputs : checkRows keys.verify site.transaction.bytes .output 0 signed.plan.outputs site.component.outputProofs with
      | ok _ => simp [signatures, spent, outputs, Except.mapError] at failed
      | error err =>
        have same : err = e := by simpa [signatures, spent, outputs, Except.mapError] using failed
        subst err
        cases fault with
        | signature => exact (checkRows_no_signature outputs).elim
        | @proof c i error =>
          have same : c = .output := checkRows_proof_kind outputs
          subst c
          exact .outputProof signatures spent (ProofRefusalAt.of_error 0 (by simpa only [Nat.zero_add] using outputs))

private theorem legacy_of_error {keys site e} (fault : AuthorizationFault e)
    (failed : checkOriginalV4 keys site = .error e) : LegacyRefusal keys site e := by
  unfold checkOriginalV4 at failed
  cases fields : buildV4Fields site with
  | error reason =>
    have same : InventoryError.signature (.fields site.job reason) = e := by simpa [fields, Except.mapError] using failed
    subst e
    cases fault
  | ok plan =>
    simp only [fields, Except.mapError] at failed
    split at failed
    · rename_i reason digest
      have same : InventoryError.signature (.fields site.job reason) = e := by simpa using failed
      subst e
      cases fault
    · rename_i digest message
      cases signed : checkSpendSignatures site digest 0 site.transaction.spends plan.val.spends with
      | error reason =>
        have same : InventoryError.signature reason = e := by simpa [signed, Except.mapError] using failed
        subst e
        cases fault with
        | @signature job i =>
          cases i with
          | none => exact (checkSpendSignatures_no_binding signed).elim
          | some index =>
            obtain ⟨rfl,bad⟩ := legacySpend_of_error (plan := ⟨plan.val,digest⟩) signed
            exact .spend fields message bad
      | ok spendSigs =>
        by_cases yes : SaplingV4.verifyPoint site.policy RedJubjub.group.randomnessBase plan.val.bindingKey digest
            site.bindingSignature = true
        · cases spendProofs : checkRows keys.verify site.transaction.bytes .spend 0 plan.val.spends
              (site.transaction.spends.map (·.proofSpan)) with
          | error reason =>
            have same : reason = e := by simpa [signed, yes, spendProofs, Except.mapError] using failed
            subst reason
            cases fault with
            | signature => exact (checkRows_no_signature spendProofs).elim
            | @proof c i error =>
              have same : c = .spend := checkRows_proof_kind spendProofs
              subst c
              exact .spendProof fields message spendSigs.down ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp yes)
                (ProofRefusalAt.of_error 0 (by simpa only [Nat.zero_add] using spendProofs))
          | ok proofRows =>
            cases outputProofs : checkRows keys.verify site.transaction.bytes .output 0 plan.val.outputs
                (site.transaction.saplingOutputs.map (·.proofSpan)) with
            | ok _ => simp [signed, yes, spendProofs, outputProofs] at failed
            | error reason =>
              have same : reason = e := by simpa [signed, yes, spendProofs, outputProofs, Except.mapError] using failed
              subst reason
              cases fault with
              | signature => exact (checkRows_no_signature outputProofs).elim
              | @proof c i error =>
                have same : c = .output := checkRows_proof_kind outputProofs
                subst c
                exact .outputProof fields message spendSigs.down ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp yes)
                  spendProofs (ProofRefusalAt.of_error 0 (by simpa only [Nat.zero_add] using outputProofs))
        · have same : InventoryError.signature (.invalid site.job none) = e := by
            simpa [signed, yes, Except.mapError] using failed
          subst e
          exact .binding fields message spendSigs.down (fun good => yes ((SaplingV4.verifyPoint_iff _ _ _ _ _).mpr good))

private theorem legacy_digest_error {site e} (failed : SaplingV4.message Blake2b256.hash site = .error e) :
    e = .message := by
  unfold SaplingV4.message Except.mapError at failed
  split at failed
  · exact (Except.error.inj failed).symm
  · cases failed

private theorem legacy_spend_no_fields {site digest xs ys start j e}
    (failed : checkSpendSignatures site digest start xs ys = .error (.fields j e)) : False := by
  induction xs generalizing ys start with
  | nil => cases ys <;> cases failed
  | cons x xs ih =>
    cases ys with
    | nil => cases failed
    | cons y ys =>
      by_cases good : SaplingV4.verifyPoint site.policy RedJubjub.group.spendBase y.rk digest
          (x.spendAuthSigSpan.extract site.transaction.bytes) = true
      · cases tail : checkSpendSignatures site digest (start+1) xs ys with
        | ok rows => simp [checkSpendSignatures, good, tail] at failed
        | error reason =>
          have eq : reason = .fields j e := by simpa [checkSpendSignatures, good, tail] using failed
          exact ih (eq ▸ tail)
      · simp [checkSpendSignatures, good] at failed

private theorem legacy_point_of_error {keys site j role i issue}
    (failed : checkOriginalV4 keys site = .error (.signature (.fields j (.pointAt role i issue)))) :
    LegacyPointAt site role i issue := by
  unfold checkOriginalV4 at failed
  cases fields : buildV4Fields site with
  | error bad =>
    have eq : site.job = j ∧ bad = .pointAt role i issue := by simpa [fields, Except.mapError] using failed
    exact LegacyPointAt.of_error (eq.2 ▸ fields)
  | ok plan =>
    simp only [fields, Except.mapError] at failed
    split at failed
    · rename_i e message
      have eq : site.job = j ∧ e = .pointAt role i issue := by simpa using failed
      rw [legacy_digest_error message] at eq
      cases eq.2
    · rename_i digest message
      cases signed : checkSpendSignatures site digest 0 site.transaction.spends plan.val.spends with
      | error reason =>
        have same : reason = .fields j (.pointAt role i issue) := by
          simpa [signed, Except.mapError] using failed
        exact (legacy_spend_no_fields (same ▸ signed)).elim
      | ok _ =>
        by_cases yes : SaplingV4.verifyPoint site.policy RedJubjub.group.randomnessBase plan.val.bindingKey digest
            site.bindingSignature = true
        · cases spendProofs : checkRows keys.verify site.transaction.bytes .spend 0 plan.val.spends
              (site.transaction.spends.map (·.proofSpan)) with
          | error reason =>
            have same : reason = .signature (.fields j (.pointAt role i issue)) := by
              simpa [signed, yes, spendProofs, Except.mapError] using failed
            exact (checkRows_no_signature (same ▸ spendProofs)).elim
          | ok proofRows =>
            cases outputProofs : checkRows keys.verify site.transaction.bytes .output 0 plan.val.outputs
                (site.transaction.saplingOutputs.map (·.proofSpan)) with
            | ok _ => simp [signed, yes, spendProofs, outputProofs] at failed
            | error reason =>
              have same : reason = .signature (.fields j (.pointAt role i issue)) := by
                simpa [signed, yes, spendProofs, outputProofs, Except.mapError] using failed
              exact (checkRows_no_signature (same ▸ outputProofs)).elim
        · simp [signed, yes] at failed

private theorem modern_point_of_error {keys site j role i issue}
    (failed : checkOriginal keys site = .error (.signature (.fields j (.pointAt role i issue)))) :
    ModernPointAt site role i issue := by
  unfold checkOriginal checkInventory at failed
  cases signed : RedJubjub.checkOriginal site with
  | error e =>
    have eq : e = .fields j (.pointAt role i issue) := by simpa [signed, Except.mapError] using failed
    rw [eq] at signed
    unfold RedJubjub.checkOriginal at signed
    cases fields : RedJubjub.build site with
    | error bad =>
      have eq : site.job = j ∧ bad = .pointAt role i issue := by simpa [fields, Except.mapError] using signed
      exact ModernPointAt.of_error (eq.2 ▸ fields)
    | ok plan =>
      cases spends : RedJubjub.checkSpends site.transaction.bytes plan.val.message 0 plan.val.spends
          site.component.spendAuthSigs with
      | error e => cases e <;> simp [fields, spends, Except.mapError] at signed
      | ok _ =>
        by_cases yes : Primitives.RedJubjub.verifyPoint RedJubjub.group.randomnessBase plan.val.bindingKey
            plan.val.message.val site.bindingSignature = true <;>
          simp [fields, spends, yes, Except.mapError] at signed
  | ok signatures =>
    cases spent : checkRows keys.verify site.transaction.bytes .spend 0 signatures.plan.spends
        site.component.spendProofs with
    | error err =>
      have same : err = .signature (.fields j (.pointAt role i issue)) := by
        simpa [signed, spent, Except.mapError] using failed
      exact (checkRows_no_signature (same ▸ spent)).elim
    | ok _ =>
      cases outputs : checkRows keys.verify site.transaction.bytes .output 0 signatures.plan.outputs
          site.component.outputProofs with
      | ok _ => simp [signed, spent, outputs, Except.mapError] at failed
      | error err =>
        have same : err = .signature (.fields j (.pointAt role i issue)) := by
          simpa [signed, spent, outputs, Except.mapError] using failed
        exact (checkRows_no_signature (same ▸ outputs)).elim

open Zcash.Chain.Historical.Branch (Failure localSaplingFailure)
open Zcash.Chain.Historical.Selection (classify)
open Zcash.Runtime.Historical.BranchProbe

/-- The selected original legacy or modern Sapling job, with a precise
signature/proof refusal or the original point word at its field ordinal. -/
inductive IndexedObligation (keys : Keys) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (job : Job) : InventoryError Groth16.CheckError → Prop where
  | legacy {site : SaplingV4.Occurrence} {error} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw → LegacyRefusal keys site error →
      IndexedObligation keys scope raw job error
  | modern {site : SaplingAuthorization.Occurrence} {error} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw → ModernRefusal keys site error →
      IndexedObligation keys scope raw job error
  | legacyPoint {site : SaplingV4.Occurrence} {j role i issue} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw → LegacyPointAt site role i issue →
      IndexedObligation keys scope raw job (.signature (.fields j (.pointAt role i issue)))
  | modernPoint {site : SaplingAuthorization.Occurrence} {j role i issue} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw → ModernPointAt site role i issue →
      IndexedObligation keys scope raw job (.signature (.fields j (.pointAt role i issue)))

private theorem legacy_obligation {keys scope raw job site e}
    (same : site.job = job) (original : site.Original scope.prepared scope.commitments.projection raw)
    (semantic : classify (localSaplingFailure (.authorization (.authorization job e))) = .rejected)
    (failed : checkOriginalV4 keys site = .error e) : IndexedObligation keys scope raw job e := by
  cases e with
  | proof => exact .legacy same original (legacy_of_error .proof failed)
  | shape => cases semantic
  | signature e =>
    cases e with
    | invalid => exact .legacy same original (legacy_of_error .signature failed)
    | fields j e =>
      cases e with
      | pointAt => exact .legacyPoint same original (legacy_point_of_error failed)
      | _ => cases semantic
    | _ => cases semantic

private theorem modern_obligation {keys scope raw job site e}
    (same : site.job = job) (original : site.Original scope.prepared scope.commitments.projection raw)
    (semantic : classify (localSaplingFailure (.authorization (.authorization job e))) = .rejected)
    (failed : checkOriginal keys site = .error e) : IndexedObligation keys scope raw job e := by
  cases e with
  | proof => exact .modern same original (modern_of_error .proof failed)
  | shape => cases semantic
  | signature e =>
    cases e with
    | invalid => exact .modern same original (modern_of_error .signature failed)
    | fields j e =>
      cases e with
      | pointAt => exact .modernPoint same original (modern_point_of_error failed)
      | _ => cases semantic
    | _ => cases semantic

private theorem checkJobs_authorization {keys scope jobs job error}
    (failed : checkJobs keys scope jobs = .error (.authorization job error)) :
    ∃ index : Nat, jobs[index]? = some job ∧ checkSite keys scope job = .error (.authorization job error) := by
  induction jobs with
  | nil => cases failed
  | cons j js ih =>
    cases first : checkSite keys scope j with
    | error e =>
      have same : e = .authorization job error := by simpa [checkJobs, first] using failed
      rw [same] at first
      have atJob : j = job := by
        unfold checkSite at first
        split at first
        · rename_i site _
          cases checked : checkOriginalV4 keys site <;> simp_all [Except.mapError]
        · split at first
          · cases first
          · rename_i site _
            cases checked : checkOriginal keys site <;> simp_all [Except.mapError]
      subst j
      exact ⟨0,rfl,first⟩
    | ok site =>
      cases tail : checkJobs keys scope js with
      | ok _ => simp [checkJobs, first, tail] at failed
      | error e =>
        have same : e = .authorization job error := by simpa [checkJobs, first, tail] using failed
        obtain ⟨index,atJob,bad⟩ := ih (same ▸ tail)
        exact ⟨index+1,atJob,bad⟩

/-- No validity hypotheses for the other Sapling jobs or the unrelated
components are needed to recover the indexed original failed obligation. -/
theorem indexedObligation_of_checkLocal {parent input scope keys e}
    (prep : LocalSource.Preparation parent input scope)
    (failed : checkLocal keys scope = .error e)
    (semantic : classify (localSaplingFailure (.authorization e)) = .rejected) :
    ∃ (index : Nat) (job : Job) (error : InventoryError Groth16.CheckError), e = .authorization job error ∧
      (scope.prepared.jobs.filter fun j => j.kind == .sapling)[index]? = some job ∧
      IndexedObligation keys scope input.raw job error := by
  cases e with
  | association => cases semantic
  | authorization job error =>
    unfold checkLocal at failed
    cases run : checkJobs keys scope (scope.prepared.jobs.filter fun j => j.kind == .sapling) with
    | ok _ => simp [run] at failed
    | error reason =>
      have same : reason = .authorization job error := by simpa [run] using failed
      obtain ⟨index,atJob,bad⟩ := checkJobs_authorization (same ▸ run)
      obtain ⟨member,kind⟩ := List.mem_filter.mp (List.mem_of_getElem? atJob)
      have sapling : job.kind = .sapling := by cases h : job.kind <;> first | rfl | rw [h] at kind; cases kind
      refine ⟨index,job,error,rfl,atJob,?_⟩
      rcases LocalOriginalGates.SaplingOriginal.original prep.original prep.fold prep.transactions member sapling with
        ⟨site,siteJob,original⟩ | ⟨site,siteJob,original,absent⟩
      · have picked := SaplingV4.select_iff.mpr ⟨siteJob,original.toSelected⟩
        unfold checkSite at bad
        split at bad
        · rename_i actual found
          cases Option.some.inj (found.symm.trans picked)
          cases checked : checkOriginalV4 keys site with
          | ok _ => simp [checked, Except.mapError] at bad
          | error e =>
            have same : e = error := by simpa [checked, Except.mapError] using bad
            exact legacy_obligation siteJob original semantic (same ▸ checked)
        · rename_i missing
          rw [picked] at missing
          cases missing
      · have picked : SaplingAuthorization.select scope.commitments.projection job = some site :=
          siteJob ▸ original.selected
        have miss : SaplingV4.select scope.prepared scope.commitments.projection job = none := by
          simp [SaplingV4.select, absent, bind, Option.bind]
        unfold checkSite at bad
        split at bad
        · rename_i actual found
          rw [miss] at found
          cases found
        · split at bad
          · rename_i missing
            rw [picked] at missing
            cases missing
          · rename_i actual found
            cases Option.some.inj (found.symm.trans picked)
            cases checked : checkOriginal keys site with
            | ok _ => simp [checked, Except.mapError] at bad
            | error e =>
              have same : e = error := by simpa [checked, Except.mapError] using bad
              exact modern_obligation siteJob original semantic (same ▸ checked)

end Zcash.Validation.Historical.SaplingGroth16

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Primitives

theorem saplingError_of_decision {p scope calls job ready token e keys}
    (full : p.actionMode = .fullLocal) (chosen : p.localSapling = some keys)
    (failed : originalDecisionFinish p scope token calls job ready = .error (.sapling e)) :
    SaplingGroth16.checkLocal keys scope = .error e := by
  have actionOk {m : Ironwood.ProofMode} (tk : Ironwood.Preauthorized p.checkAction m scope)
      (isFull : m = .fullLocal) : ∃ a, tk.action = .ok a := by
    subst m
    cases tk with
    | full => exact ⟨_,rfl⟩
    | deferred impossible => exact (impossible rfl).elim
  obtain ⟨action, actionAt⟩ := actionOk token full
  unfold originalDecisionFinish Ironwood.finishPreauthorizedM Ironwood.finishWithActionM Ironwood.checkSapling at failed
  rw [chosen] at failed
  cases checked : SaplingGroth16.checkLocal keys scope with
  | error bad =>
    have same : bad = e := by
      simp only [checked, Except.mapError, Except.map] at failed
      exact Ironwood.FinishError.sapling.inj (Except.error.inj failed)
    exact congrArg Except.error same
  | ok checked =>
    simp only [actionAt, checked, Except.mapError, Except.map] at failed
    cases guardAt : Ironwood.sproutGuard (p.actionMode.receiptMode (some keys).isSome)
        scope calls.receipts (some ready) with
    | error bad =>
      have same : bad = .sapling e := by
        simp only [guardAt] at failed
        exact Except.error.inj failed
      rw [same] at guardAt
      simp only [Ironwood.sproutGuard, Option.isSome_some, ite_true, Except.mapError] at guardAt
      split at guardAt <;> cases guardAt
    | ok u =>
      cases u
      simp only [guardAt] at failed
      let bounded := MixedBlockValidation.finishBoundM (m := Id) (p.actionMode.receiptMode (some keys).isSome)
          (Blake2b256.Batch.ideal Blake2b256.hash) (BranchStagedIO.historyExchange Blake2b256.hash)
          (NoteTreeStaged.idealExchange Sinsemilla.tree) (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree)
          job calls.noteJob scope calls.receipts (some ready)
      change Ironwood.complete p.actionMode (some ⟨keys,_⟩) action bounded = .error (.sapling e) at failed
      cases h : bounded <;>
        simp [h, full, Ironwood.complete, bind, Except.bind, pure, Except.pure, Except.mapError] at failed

end Zcash.Runtime.Historical.BranchProbe.LocalSource
