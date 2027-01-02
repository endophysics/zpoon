import Zcash.Runtime.Historical.LocalOriginalGatesAction
import Zcash.Runtime.Historical.LocalOriginalActionFields
import Zcash.Validation.Historical.SproutSourceProofs

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open ActionAuthorization LocalAuthorization

private theorem point_eq {raw} {a b : Zcash.Pools.Orchard.Statement.Point}
    (x : Zcash.Pools.Orchard.Statement.Point.Decodes raw a)
    (y : Zcash.Pools.Orchard.Statement.Point.Decodes raw b) : a = b :=
  Option.some.inj (((Primitives.Pallas.decode_iff raw a).mpr x).symm.trans
    ((Primitives.Pallas.decode_iff raw b).mpr y))

private theorem action_eq {anchor flags restriction action sig a b}
    (x : SourceAction anchor flags restriction action sig a)
    (y : SourceAction anchor flags restriction action sig b) : a = b := by
  obtain ⟨av, as, ⟨aa, ac, an, ar, am, asp, ao, ax⟩, ae⟩ := a
  obtain ⟨bv, bs, ⟨ba, bc, bn, br, bm, bsp, bo, bx⟩, be⟩ := b
  have cv := point_eq x.cv y.cv
  have rk := point_eq x.rk y.rk
  have ephemeral := point_eq x.ephemeral y.ephemeral
  have n := Option.some.inj (x.nullifier.symm.trans y.nullifier)
  have cmx := Option.some.inj (x.cmx.symm.trans y.cmx)
  simp only [ActionUse.mk.injEq,
    Zcash.Pools.Orchard.Statement.PublicInputs.mk.injEq]
  exact ⟨x.actionAt.trans y.actionAt.symm, x.signatureAt.trans y.signatureAt.symm,
    ⟨x.anchor.trans y.anchor.symm,cv,n,rk,cmx,x.spend.trans y.spend.symm,
      x.output.trans y.output.symm,x.crossAddress.trans y.crossAddress.symm⟩,ephemeral⟩

private theorem rows_eq {anchor flags restriction actions signatures a b}
    (x : SourceRows anchor flags restriction actions signatures a)
    (y : SourceRows anchor flags restriction actions signatures b) : a = b := by
  induction actions generalizing signatures a b with
  | nil => cases signatures <;> cases a <;> cases b <;> simp_all [SourceRows]
  | cons hd rest ih =>
    cases signatures <;> cases a <;> cases b <;> simp only [SourceRows] at x y
    rw [action_eq x.1 y.1, ih x.2 y.2]

private theorem message_eq {tx : TxView} {previous a b} (wire : tx.Wire)
    (x : tx.CommonMessage Blake2b256.hash previous a)
    (y : tx.CommonMessage Blake2b256.hash previous b) : a = b := by
  cases tx with
  | v5 view =>
    have same := Except.ok.inj (((Zcash.Transaction.SignatureDigest.V5.digest_independent_iff _ _ wire _).mpr x).symm.trans
      ((Zcash.Transaction.SignatureDigest.V5.digest_independent_iff _ _ wire _).mpr y))
    exact congrArg (·.raw) same
  | v6 view =>
    have same := Except.ok.inj (((Zcash.Transaction.SignatureDigest.V6.digest_independent_iff _ _ wire _).mpr x).symm.trans
      ((Zcash.Transaction.SignatureDigest.V6.digest_independent_iff _ _ wire _).mpr y))
    exact congrArg (·.raw) same

private theorem plan_eq {site : Occurrence} {a b : Plan} (wire : site.transaction.Wire)
    (x : SourcePlan Primitives.Pallas.group Blake2b256.hash site a)
    (y : SourcePlan Primitives.Pallas.group Blake2b256.hash site b) : a = b := by
  have anchor := Option.some.inj (x.anchor.symm.trans y.anchor)
  have rows := rows_eq (anchor ▸ x.rows) y.rows
  have message := message_eq wire x.message y.message
  have key := x.bindingKey.trans ((congrArg (fun actions =>
    Primitives.Pallas.group.bindingKey (actions.map (·.inputs.cv)) site.tail.balance) rows).trans y.bindingKey.symm)
  cases a
  cases b
  simp only [Plan.mk.injEq]
  exact ⟨anchor,rows,message,key⟩

/-- The selected plan's exact message, original signature bytes and represented key. -/
def Spend (site : Occurrence) (plan : Plan) (use : ActionUse) : Prop :=
  Primitives.RedPallas.Valid .spendAuth use.inputs.rk.representation.toWireBytes
    plan.message.val (use.signature.extract site.transaction.bytes)

def Binding (site : Occurrence) (plan : Plan) : Prop :=
  Primitives.RedPallas.Valid .binding plan.bindingKey.representation.toWireBytes
    plan.message.val site.bindingSignature

/-- `Selected.Accepted` is the canonical reader (including the selected revision's
remainder policy) and deployed equation on the original instance columns. -/
inductive AtPlan (site : Occurrence) (plan : Plan) : LocalAuthorization.Error → Prop where
  | proof : ¬ Selected.Accepted (input site plan) → AtPlan site plan (.invalid site.job)
  | spend {before after use} : Selected.Accepted (input site plan) →
      plan.actions = before ++ use :: after → (∀ a ∈ before, Spend site plan a) → ¬ Spend site plan use →
      AtPlan site plan (.invalidSignature site.job (.spend before.length))
  | binding : Selected.Accepted (input site plan) → (∀ a ∈ plan.actions, Spend site plan a) →
      ¬ Binding site plan → AtPlan site plan (.invalidSignature site.job .binding)

/-- The scheduled original occurrence stops either during field readback or
at a verification equation on its uniquely normalized plan. -/
def AtSite (scope : MixedBlockValidation.Prepared) (job : Job) (error : LocalAuthorization.Error) : Prop :=
  ∃ (site : Occurrence) (raw : ByteArray), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧
    ((∃ cause, error = .plan site.job cause ∧ FieldFailure site cause) ∨
      PlanDomain site ∧ ∀ plan, SourcePlan Primitives.Pallas.group Blake2b256.hash site plan → AtPlan site plan error)

/-- The full-local preauthorization schedule, before any state/receipt work. -/
def Failure (scope : MixedBlockValidation.Prepared) (error : LocalAuthorization.Error) : Prop :=
  ∃ job, SourceFailureOrder.Reached (SiteSource LocalDecision.check true scope) (AtSite scope)
    (jobs scope true) job error

/-- Only representations at original occurrences. In particular neither
point admissibility, the selected proof equation nor a RedPallas equation
is assumed. -/
def Domain (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : Prop :=
  ∀ site : Occurrence, site.Original scope.prepared scope.commitments.projection raw → PlanEncoding site

theorem Domain.ofPlans {scope : MixedBlockValidation.Prepared} {raw : ByteArray}
    (plans : ∀ site : Occurrence, site.Original scope.prepared scope.commitments.projection raw → PlanDomain site) :
    Domain scope raw :=
  fun site original => .ofDomain (plans site original)

private theorem spends_ok {site : Occurrence} {plan : Plan} {rows : List ActionUse} (i : Nat)
    (valid : ∀ a ∈ rows, Spend site plan a) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) i rows = .ok () := by
  induction rows generalizing i with
  | nil => rfl
  | cons a rest ih =>
    have yes := (Primitives.RedPallas.verify_iff _ _ _ _).mpr (valid a List.mem_cons_self)
    simpa [RedPallas.verifySpends, yes] using ih (i + 1) (fun x mem => valid x (List.mem_cons_of_mem _ mem))

private theorem spends_error {site : Occurrence} {plan : Plan} {use : ActionUse} {after : List ActionUse}
    (before : List ActionUse) (valid : ∀ a ∈ before, Spend site plan a) (bad : ¬ Spend site plan use) (i : Nat) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) i (before ++ use :: after) =
        .error (.spend (i + before.length)) := by
  induction before generalizing i with
  | nil =>
    have no := Bool.eq_false_iff.mpr (fun ok => bad ((Primitives.RedPallas.verify_iff _ _ _ _).mp ok))
    simp [RedPallas.verifySpends, no]
  | cons a rest ih =>
    have yes := (Primitives.RedPallas.verify_iff _ _ _ _).mpr (valid a List.mem_cons_self)
    have same : i + (a :: rest).length = i + 1 + rest.length := by simp; omega
    simpa only [List.cons_append, RedPallas.verifySpends, yes, ↓reduceIte, same] using
      ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)) (i + 1)

private theorem spends_refused {site : Occurrence} {plan : Plan} {rows : List ActionUse} {start failure}
    (ran : RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) start rows = .error failure) :
    ∃ before use after, rows = before ++ use :: after ∧ failure = .spend (start + before.length) ∧
      (∀ a ∈ before, Spend site plan a) ∧ ¬ Spend site plan use := by
  induction rows generalizing start with
  | nil => cases ran
  | cons a rest ih =>
    unfold RedPallas.verifySpends at ran
    split at ran
    · rename_i passed
      obtain ⟨before, use, after, ordered, ordinal, earlier, bad⟩ := ih ran
      exact ⟨a :: before, use, after, congrArg (a :: ·) ordered, by
        rw [ordinal, List.length_cons]; congr 1; omega, fun x mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq ▸ (Primitives.RedPallas.verify_iff _ _ _ _).mp passed) (earlier x), bad⟩
    · rename_i no
      cases ran
      exact ⟨[], a, rest, rfl, by simp, by simp,
        fun yes => no ((Primitives.RedPallas.verify_iff _ _ _ _).mpr yes)⟩

/-- A reported signature refusal at the original represented plan is an
independent failed signature, with the exact SpendAuth prefix or Binding. -/
theorem AtPlan.of_signatures {site : Occurrence} {plan : Plan} {failure}
    (proof : Selected.Accepted (input site plan))
    (ran : RedPallas.verifyResolvedPlan site.bundle plan = .error failure) :
    AtPlan site plan (.invalidSignature site.job failure) := by
  unfold RedPallas.verifyResolvedPlan at ran
  change (RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) 0 plan.actions >>= fun _ =>
    RedPallas.verifyBinding plan.bindingKey.representation plan.message.val site.bindingSignature) = .error failure at ran
  cases spends : RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) 0 plan.actions with
  | error stop =>
    have same : stop = failure := by simpa [spends, bind, Except.bind] using ran
    subst stop
    obtain ⟨before, use, after, ordered, ordinal, earlier, bad⟩ := spends_refused spends
    rw [ordinal, Nat.zero_add]
    exact .spend proof ordered earlier bad
  | ok u =>
    cases u
    simp only [spends, bind, Except.bind, RedPallas.verifyBinding] at ran
    split at ran
    · contradiction
    · rename_i no
      cases ran
      exact .binding proof (fun a mem => (Primitives.RedPallas.verify_iff _ _ _ _).mp (RedPallas.verifySpends_ok spends a mem))
        (fun yes => no ((Primitives.RedPallas.verify_iff _ _ _ _).mpr yes))

private theorem signed_spend {site : Occurrence} {plan : Plan} {before after use}
    (split : plan.actions = before ++ use :: after) (valid : ∀ a ∈ before, Spend site plan a)
    (bad : ¬ Spend site plan use) :
    RedPallas.verifyResolvedPlan site.bundle plan = .error (.spend before.length) := by
  unfold RedPallas.verifyResolvedPlan
  simp only [split, show site.bundle.transaction = site.transaction from rfl, spends_error before valid bad 0,
    Nat.zero_add, bind, Except.bind]

private theorem signed_binding {site : Occurrence} {plan : Plan}
    (valid : ∀ a ∈ plan.actions, Spend site plan a) (bad : ¬ Binding site plan) :
    RedPallas.verifyResolvedPlan site.bundle plan = .error .binding := by
  have no := Bool.eq_false_iff.mpr (fun ok => bad ((Primitives.RedPallas.verify_iff _ _ _ _).mp ok))
  unfold RedPallas.verifyResolvedPlan RedPallas.verifyBinding
  simp only [show site.bundle.transaction = site.transaction from rfl, spends_ok (site := site) (plan := plan) 0 valid,
    show site.bundle.bindingSignature = site.bindingSignature from rfl, no, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]

set_option backward.isDefEq.respectTransparency false in
private theorem occurrence_error {site : Occurrence} {plan : Plan} {failure}
    (source : AtPlan site plan failure)
    (support : Selected.Supported (input site plan))
    (built : ∃ checked, buildPlan Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
      Blake2b256.hash site = .ok checked ∧ checked.val = plan) :
    checkOccurrence LocalDecision.check true site = .error failure := by
  obtain ⟨builtPlan, built, rfl⟩ := built
  have rejectProof (no : ¬ Selected.Accepted (input site builtPlan.val)) :
      LocalDecision.check (input site builtPlan.val) = .invalid :=
    LocalDecision.check_invalid_iff.mpr ⟨support.domain, fun yes => no yes.2⟩
  unfold checkOccurrence
  split
  · rename_i err contradictory; rw [built] at contradictory; cases contradictory
  · rename_i actual found
    have same := Except.ok.inj (found.symm.trans built)
    subst actual
    have rejectSignatures (yes : Selected.Accepted (input site builtPlan.val)) {e}
        (signatures : RedPallas.verifyResolvedPlan site.bundle builtPlan.val = .error e) :
        checkResolved LocalDecision.check .full site.bundle builtPlan.val (input site builtPlan.val) rfl =
          .error (.signature e) := by
      have proof := LocalDecision.check_iff.mpr ⟨support, yes⟩
      unfold checkResolved
      split
      · rename_i incompatible; rw [proof] at incompatible; cases incompatible
      · rename_i incompatible; rw [proof] at incompatible; cases incompatible
      · change (match signed : RedPallas.verifyResolvedPlan site.bundle builtPlan.val with
          | .error failure => Except.error (ResolvedError.signature failure)
          | .ok () => Except.ok (⟨⟨proof, fun _ => signed,
              fun _ => (RedPallas.verifyResolvedPlan_ok signed).2⟩⟩ :
                PLift (ResolvedCheck LocalDecision.check .full site.bundle builtPlan.val))) =
          .error (.signature e)
        split
        · rename_i other rejected
          cases Except.error.inj (rejected.symm.trans signatures)
          rfl
        · rename_i passed; rw [signatures] at passed; cases passed
    cases source with
    | proof no =>
      have failed : checkResolved LocalDecision.check .full site.bundle builtPlan.val (input site builtPlan.val) rfl =
          .error .invalid := by
        unfold checkResolved
        split
        · rename_i incompatible; rw [rejectProof no] at incompatible; cases incompatible
        · rfl
        · rename_i incompatible; rw [rejectProof no] at incompatible; cases incompatible
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error .invalid := failed
      rw [exactFailure]
    | spend yes split valid bad =>
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error (.signature _) :=
        rejectSignatures yes (signed_spend split valid bad)
      rw [exactFailure]
    | binding yes valid bad =>
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error (.signature .binding) :=
        rejectSignatures yes (signed_binding valid bad)
      rw [exactFailure]

set_option backward.isDefEq.respectTransparency false in
private theorem site_error {scope job error} (source : AtSite scope job error)
    (scheduled : job ∈ scope.prepared.jobs) :
    checkSite LocalDecision.check true scope job scheduled = .error error := by
  obtain ⟨site, raw, rfl, original, failed⟩ := source
  rcases failed with ⟨_, rfl, field⟩ | ⟨domain, meaning⟩
  · exact field.run original scheduled
  · obtain ⟨plan, built, normalized⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
      original.wire domain Zcash.Validation.Historical.Pallas.faithful
    exact checkSite_occurrence_error original scheduled (occurrence_error (meaning plan.val normalized)
      (LocalOriginalGates.proofDomain original normalized) ⟨plan, built, rfl⟩)

theorem Failure.cause {scope error} (source : Failure scope error) :
    (∃ job, error = .invalid job) ∨ (∃ job signature, error = .invalidSignature job signature) ∨
      ∃ job cause, error = .plan job cause ∧ cause.invalidField = true := by
  obtain ⟨_, _, _, _, _, site⟩ := source
  obtain ⟨occurrence, _, _, original, failed⟩ := site
  rcases failed with ⟨_, rfl, field⟩ | ⟨domain, meaning⟩
  · exact .inr (.inr ⟨_, _, rfl, field.invalidField⟩)
  · obtain ⟨plan, _, normalized⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
      original.wire domain Zcash.Validation.Historical.Pallas.faithful
    cases meaning plan.val normalized with
    | proof => exact .inl ⟨_, rfl⟩
    | spend => exact .inr (.inl ⟨_, _, rfl⟩)
    | binding => exact .inr (.inl ⟨_, _, rfl⟩)

/-- Derive the actual gate refusal from the ordered original occurrences. -/
theorem Failure.runFor {scope error} (source : Failure scope error) :
    LocalAuthorization.runFor true LocalDecision.check scope = .error error :=
  runFor_error site_error source

private theorem decidePlan {scope job raw} {site : Occurrence} (eq : site.job = job)
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (domain : PlanDomain site) :
    SiteSource LocalDecision.check true scope job ∨ ∃ e, AtSite scope job e := by
  classical
  obtain ⟨plan, _, normalized⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
    original.wire domain Zcash.Validation.Historical.Pallas.faithful
  by_cases proof : Selected.Accepted (input site plan.val)
  · cases signed : RedPallas.verifyResolvedPlan site.bundle plan.val with
    | error e =>
      exact .inr ⟨_,site,raw,eq,original,.inr ⟨domain,fun alt fields =>
        (plan_eq original.wire normalized fields) ▸ AtPlan.of_signatures proof signed⟩⟩
    | ok u =>
      cases u
      obtain ⟨spends,binding⟩ := RedPallas.verifyResolvedPlan_ok signed
      refine .inl ⟨site,raw,eq,original,domain,?_⟩
      intro alt fields
      cases plan_eq original.wire normalized fields
      exact ⟨LocalDecision.check_iff.mpr ⟨LocalOriginalGates.proofDomain original normalized,proof⟩,
        fun _ => ⟨spends, binding⟩⟩
  · exact .inr ⟨_,site,raw,eq,original,.inr ⟨domain,fun alt fields =>
      (plan_eq original.wire normalized fields) ▸ AtPlan.proof proof⟩⟩

private theorem decideSite {scope job raw} {site : Occurrence} (eq : site.job = job)
    (original : site.Original scope.prepared scope.commitments.projection raw)
    (encoding : PlanEncoding site) :
    SiteSource LocalDecision.check true scope job ∨ ∃ e, AtSite scope job e := by
  rcases encoding.cases with valid | ⟨_,field⟩
  · exact decidePlan eq original valid
  · exact .inr ⟨_,site,raw,eq,original,.inl ⟨_,rfl,field⟩⟩

private theorem firstFailure {α ε : Type} {positive : α → Prop} {negative : α → ε → Prop}
    (schedule : List α) (decideSite : ∀ site ∈ schedule, positive site ∨ ∃ e, negative site e) :
    (∀ site ∈ schedule, positive site) ∨ ∃ site e, SourceFailureOrder.Reached positive negative schedule site e := by
  induction schedule with
  | nil => exact .inl (by simp)
  | cons x rest ih =>
    rcases decideSite x List.mem_cons_self with passed | ⟨e,failed⟩
    · rcases ih (fun site mem => decideSite site (List.mem_cons_of_mem _ mem)) with earlier | ⟨site,e,before,after,ordered,earlier,failed⟩
      · exact .inl (fun site mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ passed) (earlier site))
      · exact .inr ⟨site,e,x :: before,after,congrArg (x :: ·) ordered,
          fun site mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ passed) (earlier site),failed⟩
    · exact .inr ⟨x,e,[],rest,rfl,by simp,failed⟩

/-- An actual full-local error gives the first failed original field,
aggregate proof, SpendAuth signature or binding signature. -/
theorem Failure.of_runFor {sha blake parent raw time scope error}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : LocalOriginalGates.TransactionAdmission parent scope)
    (domain : Domain scope raw)
    (actual : LocalAuthorization.runFor true LocalDecision.check scope = .error error) :
    Failure scope error := by
  have decideJob (job : Job) (selected : job ∈ jobs scope true) :
      SiteSource LocalDecision.check true scope job ∨ ∃ e, AtSite scope job e := by
    obtain ⟨member, covered⟩ := List.mem_filter.mp selected
    change MixedBlockValidation.coveredActionJob scope.prepared.era job = true at covered
    have kind : ∃ pool : Pool, job.kind = pool.jobKind := by
      cases k : job.kind <;> simp [MixedBlockValidation.coveredActionJob, k] at covered
      · exact ⟨.orchard, rfl⟩
      · exact ⟨.ironwood, rfl⟩
    obtain ⟨pool, kind⟩ := kind
    obtain ⟨site, eq, original⟩ := LocalOriginalGates.actionOriginal prep fold transactions member kind
    exact decideSite eq original (domain site original)
  rcases firstFailure (jobs scope true) decideJob with passed | ⟨job,e,source⟩
  · obtain ⟨_,checked⟩ := Source.complete passed
    rw [actual] at checked
    cases checked
  · have same := Except.error.inj ((Failure.runFor ⟨job,source⟩).symm.trans actual)
    exact ⟨job,same ▸ source⟩

/-- The scheduled original occurrence has an indexed field failure or a
negative equation on its represented plan, message and original bytes. -/
def OriginalOccurrence (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (error : LocalAuthorization.Error) : Prop :=
  ∃ site : Occurrence, site.job ∈ jobs scope true ∧
    site.Original scope.prepared scope.commitments.projection raw ∧
    ((∃ cause, error = .plan site.job cause ∧ FieldFailure site cause) ∨
      ∃ plan, SourcePlan Primitives.Pallas.group Blake2b256.hash site plan ∧ AtPlan site plan error)

theorem Failure.originalOccurrence {sha blake cursor scope error}
    (projection : MixedBlockProjection.Source sha blake cursor scope.commitments.projection)
    (source : Failure scope error) : OriginalOccurrence scope cursor.bytes error := by
  obtain ⟨job,before,after,ordered,_,site,raw,jobAt,original,failed⟩ := source
  have boundBytes := ((SproutSource.mixed_wire projection).transaction_at original.original).2.1
  have sameBytes : site.transaction.bytes = cursor.bytes := by
    cases tx : site.transaction <;>
      simpa [tx,TxView.supported,TxView.bytes,Zcash.Transaction.Supported.View.cursor,
        Zcash.Transaction.V5.View.bytes,Zcash.Transaction.V6.View.bytes] using boundBytes
  have sameRaw := original.bytes.symm.trans sameBytes
  refine ⟨site,by rw [jobAt,ordered]; simp, sameRaw ▸ original,?_⟩
  rcases failed with field | ⟨domain,meaning⟩
  · exact .inl field
  · obtain ⟨plan,_,fields⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
      original.wire domain Zcash.Validation.Historical.Pallas.faithful
    exact .inr ⟨plan.val,fields,meaning _ fields⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction
