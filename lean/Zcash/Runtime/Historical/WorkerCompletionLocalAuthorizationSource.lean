module

import all Zcash.Validation.Historical.SaplingGroth16.Local
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.SaplingGroth16.Inventory
import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingConstructionProofs
public import Zcash.Validation.Historical.SaplingGroth16.Local
public import Zcash.Validation.Historical.SaplingAuthorizationProofs
public import Zcash.Validation.Historical.SaplingV4Proofs
public import Zcash.Primitives.Groth16.Verifier


import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.RedPallas.PlanCheck
public import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Validation.Historical.ActionAuthorizationProofs
public import Zcash.Validation.Historical.Pallas.Realization

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (Span)
open SaplingAuthorization (Fields Plan Rows)

abbrev EquationRows (keys : Keys) (raw : ByteArray) (kind : SaplingCircuitKind)
    (inputs : List kind.Inputs) (proofs : List Span) :=
  ProofRows (fun kind inputs bytes => Groth16.SaplingProofEquation (keys.get kind) inputs bytes) raw kind inputs proofs

private theorem proofRows {keys raw kind inputs spans} (source : EquationRows keys raw kind inputs spans) (i : Nat) :
    ∃ checked, checkRows keys.verify raw kind i inputs spans = .ok checked := by
  induction source generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons first _ ih =>
    obtain ⟨tail, passed⟩ := ih (i + 1)
    unfold checkRows
    unfold Keys.verify
    split
    · rename_i e fail
      rw [Groth16.checkSaplingProof_iff.mpr first] at fail
      cases fail
    · unfold Keys.verify at passed
      simp only [Except.mapError, bind, Except.bind, passed, pure, Except.pure]
      exact ⟨⟨.cons (Groth16.checkSaplingProof_iff.mpr first) tail.down⟩, trivial⟩

private theorem point_exact {raw p} (source : SaplingAuthorization.Represented RedJubjub.group raw p) :
    RedJubjub.point raw = .ok ⟨p, source⟩ := by
  have encoded : p.representation = raw := source.encoding
  have read := Jubjub.decodeWord_complete ⟨p, source.valid⟩
  rw [encoded] at read
  unfold RedJubjub.point
  split
  · rename_i miss; rw [miss] at read; cases read
  · rename_i found hit
    rw [hit] at read
    have same := congrArg Subtype.val (Option.some.inj read)
    change found.val.val = p at same
    have present : RedJubjub.group.nonSmall found.val.val = true := same ▸ source.external
    simp only [dite_eq_left present, Except.ok.injEq]
    exact Subtype.ext same

private theorem collectExact {R : α → β → Prop} {read : Nat → (x : α) → Except ε {y : β // R x y}}
    (each : ∀ i x y (h : R x y), read i x = .ok ⟨y,h⟩)
    {xs ys} (rows : Rows R xs ys) (start : Nat := 0) : RedJubjub.collect read start xs = .ok ⟨ys,rows⟩ := by
  induction rows generalizing start with
  | nil => rfl
  | cons first _ ih => simp [RedJubjub.collect, each _ _ _ first, ih, bind, Except.bind, pure, Except.pure]

private theorem modernBuild {site : SaplingAuthorization.Occurrence} {fields : Fields}
    (source : SaplingAuthorization.SourceFields RedJubjub.group site fields) {tree}
    (message : SaplingAuthorization.signingTree site = .ok tree) :
    ∃ built, RedJubjub.build site = .ok built ∧ built.val = ⟨fields, tree.eval Blake2b256.hash⟩ := by
  have spends := collectExact (read := fun i row => RedJubjub.spend (site.component.anchor.map Prod.fst) row (some i)) (by
    intro i x y h
    unfold RedJubjub.spend
    rw [point_exact h.cv, point_exact h.rk]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i miss; rw [h.shared] at miss; cases miss
    · rename_i a picked
      have eq := Option.some.inj (picked.symm.trans h.shared)
      have n := h.nullifier
      cases y; simp_all [pure, Except.pure]) source.spends
  have outputs := collectExact (read := fun i row => RedJubjub.output row (some i)) (by
    intro i x y h
    unfold RedJubjub.output
    rw [point_exact h.cv, point_exact h.ephemeral]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i miss; rw [h.cmu] at miss; cases miss
    · rename_i a picked
      have eq := Option.some.inj (picked.symm.trans h.cmu)
      cases y; simp_all [pure, Except.pure]) source.outputs
  unfold RedJubjub.build
  simp only [spends, outputs, bind, Except.bind]
  split
  · rename_i e failed; rw [message] at failed; cases failed
  · rename_i selected passed
    have eq := Except.ok.inj (passed.symm.trans message)
    subst selected
    refine ⟨_, rfl, ?_⟩
    have binding := source.binding
    cases fields
    simpa [GroupOps.bindingKey] using binding.symm

private theorem legacyBuild {site : SaplingV4.Occurrence} {fields : Fields}
    (source : SaplingV4.SourceFields RedJubjub.group site fields) :
    buildV4Fields site = .ok ⟨fields,source⟩ := by
  have spends := collectExact (read := readSpend) (by
    intro i x y h
    unfold readSpend
    rw [point_exact h.cv, point_exact h.rk]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i miss; rw [h.anchor] at miss; cases miss
    · rename_i a picked
      have eq := Option.some.inj (picked.symm.trans h.anchor)
      have n := h.nullifier
      cases y; simp_all [pure, Except.pure]) source.spends
  have outputs := collectExact (read := readOutput) (by
    intro i x y h
    unfold readOutput
    rw [point_exact h.cv, point_exact h.ephemeral]
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i miss; rw [h.cmu] at miss; cases miss
    · rename_i a picked
      have eq := Option.some.inj (picked.symm.trans h.cmu)
      cases y; simp_all [pure, Except.pure]) source.outputs
  have binding := source.binding
  cases fields
  simpa [buildV4Fields, spends, outputs, bind, Except.bind, pure, Except.pure, GroupOps.bindingKey] using binding.symm

private theorem spendsModern {raw digest inputs spans}
    (source : Rows (fun i (span : Span) => Statement.RedJubjub.SpendValid RedJubjub.group RedJubjub.crypto i.rk digest
      (span.extract raw)) inputs spans) (i : Nat) : ∃ checked,
    RedJubjub.checkSpends raw digest i inputs spans = .ok checked := by
  induction source generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons first _ ih =>
    obtain ⟨rest, tail⟩ := ih (i+1)
    have h := (Primitives.RedJubjub.tx_iff _ _ _ _).mpr first
    exact ⟨⟨.cons first rest.down⟩, by simp only [RedJubjub.checkSpends, h, dite_true, tail,
      bind, Except.bind, pure, Except.pure]⟩

private theorem spendsLegacy {site digest inputs rows} (source : Rows (V4SpendSignature site digest) rows inputs)
    (i : Nat) : ∃ checked, checkSpendSignatures site digest i rows inputs = .ok checked := by
  induction source generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons first _ ih =>
    obtain ⟨rest, tail⟩ := ih (i+1)
    have h := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr first
    exact ⟨⟨.cons first rest.down⟩, by simp only [checkSpendSignatures, h, dite_true, tail,
      bind, Except.bind, pure, Except.pure]⟩

/-- The locally owned authorizations use original field encodings, distinct
Spend/Output proof equations, and the original signature equations. -/
def ModernSource (keys : Keys) (site : SaplingAuthorization.Occurrence) : Prop :=
  site.transaction.Wire ∧ site.transaction.DigestDomain site.job.previousOutputs ∧
  ∃ fields, SaplingAuthorization.SourceFields RedJubjub.group site fields ∧
    ∀ digest, site.transaction.CommonMessage Blake2b256.hash site.job.previousOutputs digest →
      RedJubjub.Spends site ⟨fields, digest⟩ ∧ RedJubjub.Binding site ⟨fields, digest⟩ ∧
      EquationRows keys site.transaction.bytes .spend fields.spends site.component.spendProofs ∧
      EquationRows keys site.transaction.bytes .output fields.outputs site.component.outputProofs

def LegacySource (keys : Keys) (site : SaplingV4.Occurrence) : Prop :=
  ∃ plan : Plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan ∧
    Rows (V4SpendSignature site plan.message) site.transaction.spends plan.spends ∧
    SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto plan.bindingKey plan.message site.bindingSignature ∧
    EquationRows keys site.transaction.bytes .spend plan.spends (site.transaction.spends.map (·.proofSpan)) ∧
    EquationRows keys site.transaction.bytes .output plan.outputs (site.transaction.saplingOutputs.map (·.proofSpan))

private theorem ModernSource.complete {keys site} (source : ModernSource keys site) :
    ∃ inventory, checkOriginal keys site = .ok inventory := by
  obtain ⟨wire, context, fields, derived, covers⟩ := source
  obtain ⟨tree, message⟩ := SaplingAuthorization.signingTree_complete context
  obtain ⟨built, planned, same⟩ := modernBuild derived message
  obtain ⟨spends, binding, provedSpends, provedOutputs⟩ := covers _ (SaplingAuthorization.signingTree_sound wire message)
  have spentSource : RedJubjub.Spends site built.val := same ▸ spends
  obtain ⟨sig, signed⟩ := spendsModern spentSource 0
  obtain ⟨spent, spendOk⟩ := proofRows provedSpends 0
  obtain ⟨outputs, outOk⟩ := proofRows provedOutputs 0
  have bindSource : RedJubjub.Binding site built.val := same ▸ binding
  have bound := (Primitives.RedJubjub.tx_iff _ _ _ _).mpr bindSource
  have auth : ∃ signed, RedJubjub.checkOriginal site = .ok signed ∧ signed.plan = built.val := by
    unfold RedJubjub.checkOriginal
    simp only [planned, signed, Except.mapError, bind, Except.bind, dite_eq_left bound, pure, Except.pure]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨signed, authOk, signedPlan⟩ := auth
  have exactPlan := signedPlan.trans same
  obtain ⟨actual, fieldsOk, messageOk, sigs, bindingOk⟩ := signed
  dsimp only at exactPlan
  subst actual
  unfold checkOriginal checkInventory
  simp only [authOk, Except.mapError, bind, Except.bind, spendOk, outOk, pure, Except.pure]
  exact ⟨_, rfl⟩

private theorem LegacySource.complete {keys} {scope : MixedBlockValidation.Prepared} {raw site}
    (original : site.Original scope.prepared scope.commitments.projection raw) (source : LegacySource keys site) :
    ∃ inventory, checkOriginalV4 keys site = .ok inventory := by
  obtain ⟨plan, derived, sig, binding, spends, outputs⟩ := source
  have message := (SaplingV4.message_iff original.wire).mpr derived.message
  obtain ⟨sigOut, signed⟩ := spendsLegacy sig 0
  obtain ⟨spent, spendOk⟩ := proofRows spends 0
  obtain ⟨out, outputOk⟩ := proofRows outputs 0
  have bound := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr binding
  unfold checkOriginalV4
  simp only [legacyBuild derived.toSourceFields, Except.mapError, bind, Except.bind]
  split
  · rename_i e failed; rw [message] at failed; cases failed
  · rename_i digest computed
    have eq := Except.ok.inj (computed.symm.trans message)
    subst digest
    simp only [signed, bound, dite_true, spendOk, outputOk, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Scope-indexed original sources for every selected local Sapling job. -/
def Source (keys : Keys) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ job ∈ scope.prepared.jobs, job.kind = .sapling →
    (∃ (site : SaplingV4.Occurrence) (raw : ByteArray), site.job = job ∧
      site.Original scope.prepared scope.commitments.projection raw ∧ LegacySource keys site) ∨
    (∃ (site : SaplingAuthorization.Occurrence) (raw : ByteArray), site.job = job ∧
      site.Original scope.prepared scope.commitments.projection raw ∧
      SaplingV4.candidate scope.commitments.projection job = none ∧ ModernSource keys site)

theorem Source.complete {keys scope} (source : Source keys scope) :
    ∃ inventory, checkLocal keys scope = .ok inventory := by
  have site (job) (mem : job ∈ scope.prepared.jobs) (kind : job.kind = .sapling) :
      ∃ site, checkSite keys scope job = .ok site := by
    rcases source job mem kind with ⟨site, raw, rfl, original, valid⟩ | ⟨site, raw, rfl, original, notV4, valid⟩
    · have selected := original.toSelected.selected
      obtain ⟨_, checked⟩ := valid.complete original
      unfold checkSite
      split
      · rename_i seen picked
        have eq := Option.some.inj (picked.symm.trans selected)
        subst seen
        simp [checked, Except.mapError, bind, Except.bind, pure, Except.pure]
      · rename_i absent; rw [selected] at absent; cases absent
    · have absent : SaplingV4.select scope.prepared scope.commitments.projection site.job = none := by
        simp [SaplingV4.select, notV4, bind, Option.bind]
      have selected := original.selected
      obtain ⟨_, checked⟩ := valid.complete
      unfold checkSite
      split
      · rename_i picked hit; rw [absent] at hit; cases hit
      · split
        · rename_i miss; rw [selected] at miss; cases miss
        · rename_i seen hit
          have eq := Option.some.inj (hit.symm.trans selected)
          subst seen
          simp [checked, Except.mapError, bind, Except.bind, pure, Except.pure]
  have all (jobs : List Job) (covered : ∀ job ∈ jobs, job ∈ scope.prepared.jobs ∧ job.kind = .sapling) :
      ∃ inventory, checkJobs keys scope jobs = .ok inventory := by
    induction jobs with
    | nil => exact ⟨_, rfl⟩
    | cons j js ih =>
      obtain ⟨mem, kind⟩ := covered j (by simp)
      obtain ⟨_, first⟩ := site j mem kind
      obtain ⟨_, tail⟩ := ih (fun job mem => covered job (by simp [mem]))
      simp only [checkJobs, first, tail, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  obtain ⟨sites, built⟩ := all (scope.prepared.jobs.filter (·.kind == .sapling)) (by
    intro j mem
    obtain ⟨inside, hit⟩ := List.mem_filter.mp mem
    exact ⟨inside, by cases h : j.kind <;> first | rfl | rw [h] at hit; cases hit⟩)
  exact ⟨⟨sites.val, sites.property⟩, by simp [checkLocal, built, bind, Except.bind, pure, Except.pure]⟩

end Zcash.Validation.Historical.SaplingGroth16

namespace Zcash.Validation.Historical.Ironwood.LocalAuthorization

open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Primitives.Historical
open ActionAuthorization

/-- The selected proof primitive and independent RedPallas equation at each
original signature site. The full route needs all signatures, not merely the
aggregate proof verdict; proof-only and compare retain their residual roles. -/
structure SiteSource (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared)
    (job : Job) : Prop where
  original : ∃ (source : Occurrence) (raw : ByteArray), source.job = job ∧
    source.Original scope.prepared scope.commitments.projection raw ∧ PlanDomain source ∧
    ∀ plan, SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash source plan →
      check (input source plan) = .accepted ∧
      (full = true →
        (∀ a ∈ plan.actions, Primitives.RedPallas.verify .spendAuth a.inputs.rk.representation.toWireBytes
          plan.message.val (a.signature.extract source.transaction.bytes) = true) ∧
        Primitives.RedPallas.verify .binding plan.bindingKey.representation.toWireBytes
          plan.message.val source.bindingSignature = true)

def Source (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ job ∈ jobs scope full, SiteSource check full scope job

private theorem spendSignatures {plan : Plan} {source : Occurrence} {rows : List ActionUse} (i : Nat)
    (meaning : ∀ a ∈ rows, Primitives.RedPallas.verify .spendAuth a.inputs.rk.representation.toWireBytes
      plan.message.val (a.signature.extract source.transaction.bytes) = true) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract source.transaction.bytes) i rows = .ok () := by
  induction rows generalizing i with
  | nil => rfl
  | cons a rest ih =>
    simpa [RedPallas.verifySpends, meaning a (by simp)] using ih (i + 1) (fun a mem => meaning a (by simp [mem]))

set_option backward.isDefEq.respectTransparency false in
private theorem SiteSource.complete {check full scope job} (source : SiteSource check full scope job)
    (scheduled : job ∈ scope.prepared.jobs) :
    ∃ checked, checkSite check full scope job scheduled = .ok checked := by
  obtain ⟨site, raw, rfl, original, domain, meaning⟩ := source.original
  obtain ⟨plan, built, planSource⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
    original.wire domain Zcash.Validation.Historical.Pallas.faithful
  obtain ⟨proof, signatures⟩ := meaning plan.val planSource
  have signed : full = true → RedPallas.verifyResolvedPlan site.bundle plan.val = .ok () := by
    intro enabled
    obtain ⟨spends, binding⟩ := signatures enabled
    have bindOk := binding
    change Primitives.RedPallas.verify .binding _ _ (site.bundle.bindingSignature) = true at bindOk
    have spent := spendSignatures (plan := plan.val) (source := site) 0 spends
    change RedPallas.verifySpends (fun _ => plan.val.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.bundle.transaction.bytes) 0 plan.val.actions = .ok () at spent
    simp only [RedPallas.verifyResolvedPlan, RedPallas.verifyBinding, spent, bindOk, bind, Except.bind, ↓reduceIte]
  have exactProof : check (resolvedInput site.bundle plan.val) = .accepted := proof
  have resolve : ∃ checked, checkResolved check (if full then .full else .proofOnly) site.bundle plan.val
      (resolvedInput site.bundle plan.val) rfl = .ok checked := by
    cases full
    case false =>
      change ∃ checked, checkResolved check .proofOnly site.bundle plan.val
        (resolvedInput site.bundle plan.val) rfl = .ok checked
      unfold checkResolved
      split
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · exact ⟨_, rfl⟩
    case true =>
      change ∃ checked, checkResolved check .full site.bundle plan.val
        (resolvedInput site.bundle plan.val) rfl = .ok checked
      unfold checkResolved
      split
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · change ∃ checked,
          (match verified : RedPallas.verifyResolvedPlan site.bundle plan.val with
          | .error failure => Except.error (ResolvedError.signature failure)
          | .ok () => Except.ok (⟨⟨exactProof, fun _ => verified,
              fun _ => (RedPallas.verifyResolvedPlan_ok verified).2⟩⟩ :
                PLift (ResolvedCheck check .full site.bundle plan.val))) = .ok checked
        split
        · rename_i e rejected; rw [signed rfl] at rejected; cases rejected
        · exact ⟨_, rfl⟩
  have passed : ∃ checked, checkOccurrence check full site = .ok checked := by
    unfold checkOccurrence
    split
    · rename_i e returned
      rw [built] at returned
      cases returned
    · rename_i actual returned
      have eq := Except.ok.inj (returned.symm.trans built)
      subst actual
      obtain ⟨answer, done⟩ := resolve
      change checkResolved check (if full then .full else .proofOnly) site.bundle plan.val
        (input site plan.val) rfl = .ok answer at done
      rw [done]
      exact ⟨_, rfl⟩
  obtain ⟨out, ran⟩ := passed
  obtain ⟨j, pool, revision, tx, component, tail⟩ := site
  have select := original.selected
  have kind : j.kind = pool.jobKind := select.kind
  have poolAt : jobPool j = some ⟨pool, kind⟩ := by
    cases j
    cases pool
    all_goals
      dsimp only at kind
      subst_vars
      rfl
  cases pool <;> cases tx
  all_goals
    unfold checkSite
    have region := select.region
    have tailAt := select.tail
    have policy := select.revision
    have found := original.original
    simp only [TxView.supported] at found
    simp only [poolAt, bind, Except.bind]
    split
    · rename_i absent
      rw [found] at absent
      cases absent
    · rename_i view seen
      have eq := Option.some.inj (seen.symm.trans found)
      subst view
      simp only [modern]
      split
      · rename_i absent
        rw [region] at absent
        cases absent
      · rename_i reg foundReg
        have eq := Option.some.inj (foundReg.symm.trans region)
        subst reg
        split
        · rename_i absent
          rw [tailAt] at absent
          cases absent
        · rename_i auth foundAuth
          have eq := Option.some.inj (foundAuth.symm.trans tailAt)
          subst auth
          split
          · rename_i absent
            rw [policy] at absent
            cases absent
          · rename_i rev foundRev
            have eq := Option.some.inj (foundRev.symm.trans policy)
            subst rev
            simp only [ran, pure, Except.pure]
            exact ⟨_, rfl⟩

/-- The local Action gate lowers the exact source occurrence of each selected
job, in preparation order. No successful inventory is supplied. -/
theorem Source.complete {check full scope} (source : Source check full scope) :
    ∃ inventory, runFor full check scope = .ok inventory := by
  have go (jobs : List Job) (scheduled : ∀ job ∈ jobs, job ∈ scope.prepared.jobs)
      (occurrences : ∀ job ∈ jobs, SiteSource check full scope job) :
      ∃ output, collect check full scope jobs scheduled = .ok output := by
    induction jobs with
    | nil => exact ⟨_, rfl⟩
    | cons j js ih =>
      obtain ⟨first, consumed⟩ := (occurrences j (by simp)).complete (scheduled j (by simp))
      obtain ⟨rest, tail⟩ := ih (fun job mem => scheduled job (by simp [mem])) (fun job mem => occurrences job (by simp [mem]))
      simp only [collect, consumed, tail, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  obtain ⟨out, built⟩ := go (jobs scope full) (fun _ mem => (List.mem_filter.mp mem).1) source
  exact ⟨⟨out.val, full, out.property.1⟩, by simp [runFor, built, Except.map]⟩

end Zcash.Validation.Historical.Ironwood.LocalAuthorization
