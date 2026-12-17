module

public import Zcash.Block.Supported.LocalityProofs
public import Zcash.Transaction.AuthorizationCommitment.V5.Proofs
public import Zcash.Transaction.Identity.PreV5.Proofs
public import Zcash.Transaction.Digest.V6.Properties
public import Zcash.Transaction.Identity.V5.Properties
public import Zcash.Validation.Historical.MixedBlockProjectionExec
public import Zcash.Validation.Historical.MixedBlockProjectionRepresentationProofs
public import Zcash.Validation.Historical.V5ComputedProjectionProofs
public import Zcash.Validation.Historical.V6ComputedProjectionProofs
public import Zcash.Validation.Historical.SupportedBlockProjectionProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Types (Hash32)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

@[simp] theorem headerIdentity_eq_identify (sha : Zcash.Primitives.Sha256.Interpretation)
    (bytes : ByteArray) : headerIdentity sha bytes =
      Zcash.Transaction.Identity.PreV5.identify sha bytes := rfl

@[simp] theorem PlannedTransaction.view_preV5 (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    (.preV5 view domain bounded : PlannedTransaction).view = view := rfl

@[simp] theorem PlannedTransaction.view_v5 (view : Zcash.Transaction.V5.View)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields view)) :
    (.v5 view admission : PlannedTransaction).view = .v5 view := rfl

@[simp] theorem PlannedTransaction.view_v6 (view : Zcash.Transaction.V6.View)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view)) :
    (.v6 view admission : PlannedTransaction).view = .v6 view := rfl

theorem planTransaction_view {index : Nat} {view : Zcash.Transaction.Supported.View}
    {planned : PlannedTransaction} (accepted : planTransaction index view = .ok planned) :
    planned.view = view := by
  cases view with
  | legacy body =>
      by_cases bounded : (Zcash.Transaction.Supported.View.legacy body).outputs.length ≤ UInt32.size
      · have equal : PlannedTransaction.preV5 (.legacy body) True.intro bounded = planned := by
          simpa [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] using accepted
        rw [← equal]
        rfl
      · simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] at accepted
  | v3 body =>
      by_cases bounded : (Zcash.Transaction.Supported.View.v3 body).outputs.length ≤ UInt32.size
      · have equal : PlannedTransaction.preV5 (.v3 body) True.intro bounded = planned := by
          simpa [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] using accepted
        rw [← equal]
        rfl
      · simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] at accepted
  | v4 body =>
      by_cases bounded : (Zcash.Transaction.Supported.View.v4 body).outputs.length ≤ UInt32.size
      · have equal : PlannedTransaction.preV5 (.v4 body) True.intro bounded = planned := by
          simpa [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] using accepted
        rw [← equal]
        rfl
      · simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded] at accepted
  | v5 body =>
      cases checked : Zcash.Validation.Historical.V5ComputedProjection.checkAdmission
          (Zcash.Validation.Historical.V5Projection.fields body) with
      | error error => simp [planTransaction, checked] at accepted
      | ok admission =>
          have equal : PlannedTransaction.v5 body admission.down = planned := by
            simpa [planTransaction, checked] using accepted
          rw [← equal]
          rfl
  | v6 body =>
      cases checked : Zcash.Validation.Historical.V6Projection.checkAdmission
          (Zcash.Validation.Historical.V6Projection.fields body) with
      | error error => simp [planTransaction, checked] at accepted
      | ok admission =>
          have equal : PlannedTransaction.v6 body admission.down = planned := by
            simpa [planTransaction, checked] using accepted
          rw [← equal]
          rfl


/-- V6 planning succeeds exactly when the original V6 occurrence has the
intrinsic DTO-admission witness retained by its planned occurrence. -/
theorem planTransaction_v6_success_iff (index : Nat) (view : Zcash.Transaction.V6.View) :
    (∃ planned, planTransaction index (.v6 view) = .ok planned) ↔
      Zcash.Validation.Historical.V6Projection.DTOAdmission
        (Zcash.Validation.Historical.V6Projection.fields view) := by
  constructor
  · rintro ⟨planned, accepted⟩
    cases checked : Zcash.Validation.Historical.V6Projection.checkAdmission
        (Zcash.Validation.Historical.V6Projection.fields view) with
    | error error => simp [planTransaction, checked] at accepted
    | ok admission => exact admission.down
  · intro admission
    obtain ⟨checked, accepted⟩ :=
      (Zcash.Validation.Historical.V6Projection.checkAdmission_success_iff
        (Zcash.Validation.Historical.V6Projection.fields view)).mpr admission
    exact ⟨.v6 view checked.down, by simp [planTransaction, accepted]⟩

theorem planTransaction_v6_complete (index : Nat) (view : Zcash.Transaction.V6.View)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view)) :
    planTransaction index (.v6 view) = .ok (.v6 view admission) := by
  obtain ⟨checked, accepted⟩ :=
    (Zcash.Validation.Historical.V6Projection.checkAdmission_success_iff
      (Zcash.Validation.Historical.V6Projection.fields view)).mpr admission
  simp [planTransaction, accepted]

/-- A failed V6 field guard remains a genuine occurrence-indexed refusal,
rather than the former blanket V6 capability refusal. -/
theorem planTransaction_v6_admission_refusal (index : Nat) (view : Zcash.Transaction.V6.View)
    (error : Zcash.Validation.Historical.V6Projection.GuardError)
    (refused : Zcash.Validation.Historical.V6Projection.checkAdmission
      (Zcash.Validation.Historical.V6Projection.fields view) = .error error) :
    planTransaction index (.v6 view) = .error (.v6Admission index error) := by
  simp [planTransaction, refused, throw, throwThe, MonadExceptOf.throw]

theorem planTransactions_v6_admission_refusal_after (index : Nat)
    (preceding : List Zcash.Transaction.Supported.View)
    (planned : List PlannedTransaction)
    (accepted : planTransactions index preceding = .ok planned)
    (view : Zcash.Transaction.V6.View) (remaining : List Zcash.Transaction.Supported.View)
    (error : Zcash.Validation.Historical.V6Projection.GuardError)
    (refused : Zcash.Validation.Historical.V6Projection.checkAdmission
      (Zcash.Validation.Historical.V6Projection.fields view) = .error error) :
    planTransactions index (preceding ++ .v6 view :: remaining) =
      .error (.v6Admission (index + preceding.length) error) := by
  induction preceding generalizing index planned with
  | nil => simp [planTransactions, planTransaction, refused, throw, throwThe, MonadExceptOf.throw]
  | cons head preceding induction =>
      unfold planTransactions at accepted ⊢
      cases headPlan : planTransaction index head with
      | error error => simp [headPlan] at accepted
      | ok head =>
          cases tailPlan : planTransactions (index + 1) preceding with
          | error error => simp [headPlan, tailPlan] at accepted
          | ok tail =>
              have rejected := induction (index + 1) tail tailPlan
              have ordinal : index + 1 + preceding.length = index + (preceding.length + 1) := by
                rw [Nat.add_assoc, Nat.add_comm 1 preceding.length]
              rw [ordinal] at rejected
              simp [headPlan, rejected]

/-- A complete block parse reports the exact late V6 DTO-admission guard after
all earlier occurrences have already planned successfully. -/
theorem planExact_v6_admission_refusal_after {cursor : Cursor} {block : Zcash.Block.Supported.View}
    {preceding remaining : List Zcash.Transaction.Supported.View} {planned : List PlannedTransaction}
    {view : Zcash.Transaction.V6.View} {error : Zcash.Validation.Historical.V6Projection.GuardError}
    (decoded : Zcash.Block.Supported.decodeExact cursor = .ok block)
    (occurrence : block.transactions = preceding ++ .v6 view :: remaining)
    (prior : planTransactions 0 preceding = .ok planned)
    (refused : Zcash.Validation.Historical.V6Projection.checkAdmission
      (Zcash.Validation.Historical.V6Projection.fields view) = .error error) :
    planExact cursor = .error (.v6Admission preceding.length error) := by
  have rejected := planTransactions_v6_admission_refusal_after 0 preceding planned prior
    view remaining error refused
  simp [planExact, decoded, planFromView, occurrence, rejected]
theorem planTransactions_framed (index : Nat) (views : List Zcash.Transaction.Supported.View)
    {planned : List PlannedTransaction}
    (accepted : planTransactions index views = .ok planned) :
    planned.map PlannedTransaction.view = views := by
  induction views generalizing index planned with
  | nil => simpa [planTransactions] using accepted
  | cons view views induction =>
      unfold planTransactions at accepted
      cases head : planTransaction index view with
      | error error => simp [head] at accepted
      | ok current =>
          cases tail : planTransactions (index + 1) views with
          | error error => simp [head, tail] at accepted
          | ok rest =>
              have equal : current :: rest = planned := by
                simpa [head, tail] using accepted
              subst planned
              have currentView : current.view = view := planTransaction_view head
              have restFramed : rest.map PlannedTransaction.view = views :=
                induction (index + 1) tail
              simp [currentView, restFramed]

theorem planFromView_framed {view : Zcash.Block.Supported.View} {plan : Plan}
    (accepted : planFromView view = .ok plan) : plan.Framed := by
  unfold planFromView at accepted
  cases planned : planTransactions 0 view.transactions with
  | error error => simp [planned] at accepted
  | ok transactions =>
      have equal : { view, transactions } = plan := by simpa [planned] using accepted
      subst plan
      exact planTransactions_framed 0 view.transactions planned


theorem planFromView_view {view : Zcash.Block.Supported.View} {plan : Plan}
    (accepted : planFromView view = .ok plan) : plan.view = view := by
  unfold planFromView at accepted
  cases planned : planTransactions 0 view.transactions with
  | error error => simp [planned] at accepted
  | ok transactions =>
      have equal : { view, transactions } = plan := by simpa [planned] using accepted
      rw [← equal]
theorem planExact_sound {cursor : Cursor} {plan : Plan}
    (accepted : planExact cursor = .ok plan) :
    Zcash.Block.Supported.ViewWireSpec cursor plan.view
      { cursor with position := cursor.limit } ∧ plan.Framed := by
  unfold planExact at accepted
  cases decoded : Zcash.Block.Supported.decodeExact cursor with
  | error error => simp [decoded] at accepted
  | ok view =>
      cases planned : planFromView view with
      | error error => simp [decoded, planned] at accepted
      | ok actual =>
          have equal : actual = plan := by simpa [decoded, planned] using accepted
          subst plan
          have actualView := planFromView_view planned
          refine ⟨?_, planFromView_framed planned⟩
          simpa [actualView] using
            (Zcash.Block.Supported.decodeExact_view_iff cursor view).mp decoded

theorem TransactionSource.length {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionSource sha blake index plans transactions) :
    plans.length = transactions.length := by
  induction source with
  | nil => rfl
  | preV5 identity fields tail induction => simpa using induction
  | v5 identity authorization fields tail induction => simpa using induction
  | v6 record tail induction => simpa using induction

theorem TransactionSource.lookup {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionSource sha blake index plans transactions)
    {ordinal : Nat} {planned : PlannedTransaction}
    (selected : plans[ordinal]? = some planned) :
    ∃ transaction, transactions[ordinal]? = some transaction := by
  induction source generalizing ordinal with
  | nil => simp at selected
  | @preV5 index view domain bounded transaction plans transactions identity fields tail induction =>
      cases ordinal with
      | zero => exact ⟨transaction, rfl⟩
      | succ ordinal => exact induction (by simpa using selected)
  | @v5 index view admission transactionId authorization transaction plans transactions identity authorizationSource fields tail induction =>
      cases ordinal with
      | zero => exact ⟨transaction, rfl⟩
      | succ ordinal => exact induction (by simpa using selected)
  | @v6 index view admission transaction plans transactions record tail induction =>
      cases ordinal with
      | zero => exact ⟨transaction, rfl⟩
      | succ ordinal => exact induction (by simpa using selected)

/-- Restrict a complete source relation to one ordinal without losing the
format-specific transaction and authorization digest roles. -/
theorem TransactionSource.role_at {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionSource sha blake index plans transactions)
    {ordinal : Nat} {planned : PlannedTransaction}
    (selected : plans[ordinal]? = some planned) :
    ∃ transaction, transactions[ordinal]? = some transaction ∧
      TransactionSource sha blake (index + ordinal) [planned] [transaction] := by
  induction source generalizing ordinal with
  | nil => simp at selected
  | @preV5 index view domain bounded transaction plans transactions identity fields tail induction =>
      cases ordinal with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
          subst planned
          exact ⟨transaction, rfl, .preV5 identity fields .nil⟩
      | succ ordinal =>
          obtain ⟨transaction, transactionAt, role⟩ := induction (by simpa using selected)
          refine ⟨transaction, by simpa using transactionAt, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using role
  | @v5 index view admission transactionId authorization transaction plans transactions identity
      authorizationSource fields tail induction =>
      cases ordinal with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
          subst planned
          exact ⟨transaction, rfl, .v5 identity authorizationSource fields .nil⟩
      | succ ordinal =>
          obtain ⟨transaction, transactionAt, role⟩ := induction (by simpa using selected)
          refine ⟨transaction, by simpa using transactionAt, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using role
  | @v6 index view admission transaction plans transactions record tail induction =>
      cases ordinal with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
          subst planned
          exact ⟨transaction, rfl, .v6 record .nil⟩
      | succ ordinal =>
          obtain ⟨transaction, transactionAt, role⟩ := induction (by simpa using selected)
          refine ⟨transaction, by simpa using transactionAt, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using role

private theorem checkAdmission_complete
    (body : Zcash.Validation.Historical.V5Projection.Body)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission body) :
    ∃ accepted, Zcash.Validation.Historical.V5ComputedProjection.checkAdmission body = .ok accepted := by
  have noAnchor := admission.saplingNoAnchorEmpty
  have flags := admission.orchardFlags
  have outputBound := admission.outputsBounded
  unfold Zcash.Validation.Historical.V5ComputedProjection.checkAdmission
  all_goals repeat' split
  all_goals first | exact ⟨_, rfl⟩ | simp_all [noAnchor, flags] | omega

theorem planTransaction_complete (index : Nat) (view : Zcash.Transaction.Supported.View)
    (planned : PlannedTransaction) (alignment : planned.view = view) :
    planTransaction index view = .ok planned := by
  cases planned with
  | preV5 plannedView domain bounded =>
      subst view
      cases plannedView with
      | legacy body => simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded]
      | v3 body => simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded]
      | v4 body => simp [planTransaction, Zcash.Transaction.Identity.PreV5.IdentityDomain, bounded]
      | v5 body => simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain
      | v6 body => simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain
  | v5 plannedView admission =>
      cases alignment
      obtain ⟨accepted, checked⟩ := checkAdmission_complete
        (Zcash.Validation.Historical.V5Projection.fields plannedView) admission
      simp [planTransaction, checked]
  | v6 plannedView admission =>
      cases alignment
      exact planTransaction_v6_complete index plannedView admission

theorem planTransactions_complete (index : Nat) (views : List Zcash.Transaction.Supported.View)
    (planned : List PlannedTransaction)
    (framed : planned.map PlannedTransaction.view = views) :
    planTransactions index views = .ok planned := by
  induction views generalizing index planned with
  | nil =>
      cases planned with
      | nil => rfl
      | cons planned rest => simp at framed
  | cons view views induction =>
      cases planned with
      | nil => simp at framed
      | cons planned rest =>
          have headView : planned.view = view := by simpa using congrArg List.head? framed
          have restFrame : rest.map PlannedTransaction.view = views := by
            simpa using congrArg List.tail framed
          have head := planTransaction_complete index view planned headView
          have tail := induction (index + 1) rest restFrame
          simp [planTransactions, head, tail]

theorem planFromView_complete (plan : Plan) (framed : plan.Framed) :
    planFromView plan.view = .ok plan := by
  cases plan with
  | mk view transactions =>
      unfold planFromView
      rw [planTransactions_complete 0 view.transactions transactions framed]
      rfl

theorem planExact_complete {cursor : Cursor} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor plan.view
      { cursor with position := cursor.limit }) (framed : plan.Framed) :
    planExact cursor = .ok plan := by
  have decoded : Zcash.Block.Supported.decodeExact cursor = .ok plan.view :=
    (Zcash.Block.Supported.decodeExact_view_iff cursor plan.view).mpr wire
  have planned := planFromView_complete plan framed
  simpa [planExact, decoded] using planned

private theorem v6_record_computed {blake : Zcash.Primitives.Blake2b256.Interpretation}
    {view : Zcash.Transaction.V6.View} {transaction : Zcash.Validation.Historical.Transaction}
    (record : Zcash.Validation.Historical.V6ComputedProjection.Record blake view.bytes view transaction) :
    transaction = Zcash.Validation.Historical.V6ComputedProjection.computed blake view record.admission := by
  rcases transaction with ⟨hash, version, overwintered, group, expiry, size, lock, inputs, outputs,
    bounded, joins, balance, spends, commitments, branch, auth, orchard, ironwood⟩
  obtain ⟨admission, identity, authorization, versionEq, overwinteredEq, groupEq, branchEq, lockEq,
    expiryEq, sizeEq, inputsEq, outputsEq, joinsEq, balanceEq, spendsEq, commitmentsEq, orchardEq,
    ironwoodEq⟩ := record
  obtain ⟨transactionId, transactionIdSource, hashEq⟩ := identity
  obtain ⟨authorizationDigest, authorizationSource, authEq⟩ := authorization
  change hash = Zcash.Validation.Historical.V6ComputedProjection.hash32 transactionId.raw at hashEq
  change version = Int.ofNat view.version.raw at versionEq
  change overwintered = view.version.overwintered at overwinteredEq
  change group = view.groupId.toNat at groupEq
  change branch = some view.branchId.toNat at branchEq
  change lock = view.lockTime.toNat at lockEq
  change expiry = view.expiryHeight.toNat at expiryEq
  change size = view.span.length at sizeEq
  change inputs = Zcash.Validation.Historical.V6Projection.sourceTransparentInputs view.bytes view at inputsEq
  change outputs = Zcash.Validation.Historical.V6Projection.sourceTransparentOutputs view.bytes view at outputsEq
  change joins = [] at joinsEq
  change balance = Zcash.Validation.Historical.V6Projection.sourceSaplingBalance view at balanceEq
  change spends = Zcash.Validation.Historical.V6Projection.sourceSaplingSpends view at spendsEq
  change commitments = Zcash.Validation.Historical.V6Projection.sourceSaplingCommitments view at commitmentsEq
  change orchard = Zcash.Validation.Historical.V6Projection.sourceComponentBundle view.orchard at orchardEq
  change ironwood = Zcash.Validation.Historical.V6Projection.sourceComponentBundle view.ironwood at ironwoodEq
  change auth = some (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorizationDigest.raw) at authEq
  subst hash
  subst version
  subst overwintered
  subst group
  subst expiry
  subst size
  subst lock
  subst inputs
  subst outputs
  subst joins
  subst balance
  subst spends
  subst commitments
  subst branch
  subst auth
  subst orchard
  subst ironwood
  cases anchor : view.sapling.anchor <;>
    simp [Zcash.Validation.Historical.V6ComputedProjection.computed,
      Zcash.Validation.Historical.V6Projection.assembleDigests,
      Zcash.Validation.Historical.V6Projection.fields,
      Zcash.Validation.Historical.V6Projection.Body.bytes,
      Zcash.Validation.Historical.V6Projection.Body.version,
      Zcash.Validation.Historical.V6Projection.Body.groupId,
      Zcash.Validation.Historical.V6Projection.Body.expiryHeight,
      Zcash.Validation.Historical.V6Projection.Body.size,
      Zcash.Validation.Historical.V6Projection.Body.lockTime,
      Zcash.Validation.Historical.V6Projection.Body.inputs,
      Zcash.Validation.Historical.V6Projection.Body.outputs,
      Zcash.Validation.Historical.V6Projection.Body.sapling,
      Zcash.Validation.Historical.V6Projection.Body.transparentInputs,
      Zcash.Validation.Historical.V6Projection.Body.transparentOutputs,
      Zcash.Validation.Historical.V6Projection.Body.saplingBalance,
      Zcash.Validation.Historical.V6Projection.Body.saplingSpends,
      Zcash.Validation.Historical.V6Projection.Body.saplingCommitments,
      Zcash.Validation.Historical.V6Projection.Body.orchard,
      Zcash.Validation.Historical.V6Projection.Body.ironwood,
      Zcash.Validation.Historical.V6Projection.Body.orchardBundle,
      Zcash.Validation.Historical.V6Projection.Body.ironwoodBundle,
      Zcash.Validation.Historical.V6Projection.sourceTransparentInputs,
      Zcash.Validation.Historical.V6Projection.sourceTransparentOutputs,
      Zcash.Validation.Historical.V6Projection.sourceSaplingSpends,
      Zcash.Validation.Historical.V6Projection.Body.span,
      Zcash.Validation.Historical.V6Projection.Body.branchId,
      Zcash.Validation.Historical.V6Projection.Body.componentBundle,
      Zcash.Validation.Historical.V6Projection.sourceSaplingBalance,
      Zcash.Validation.Historical.V6Projection.sourceSaplingCommitments,
      Zcash.Validation.Historical.V6Projection.sourceComponentBundle,
      transactionIdSource.canonical, authorizationSource.canonical, anchor]
theorem TransactionSource.projected {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionSource sha blake index plans transactions) :
    projectTransactions sha blake index plans = transactions := by
  induction source with
  | nil => rfl
  | @preV5 index view domain bounded transaction plans transactions identity fields tail induction =>
      simp [projectTransactions, projectTransaction, fields, induction]
  | @v5 index view admission transactionId authorization transaction plans transactions identity
      authorizationSource fields tail induction =>
      have transactionIdEq := identity.canonical
      have authorizationEq :=
        Zcash.Transaction.AuthorizationCommitment.V5.spec_refines blake authorizationSource.1 authorizationSource
      subst transactionId
      subst authorization
      simp [projectTransactions, projectTransaction,
        Zcash.Validation.Historical.V5ComputedProjection.computed, fields, induction]
  | @v6 index view admission transaction plans transactions record tail induction =>
      simp [projectTransactions, projectTransaction, v6_record_computed record, induction]


private theorem transactionSource_of_members (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor block
      { cursor with position := cursor.limit }) (index : Nat) (plans : List PlannedTransaction)
    (member : ∀ planned ∈ plans, planned.view ∈ block.transactions) :
    TransactionSource sha blake index plans (projectTransactions sha blake index plans) := by
  induction plans generalizing index with
  | nil => exact .nil
  | cons planned plans induction =>
      cases planned with
      | preV5 view domain bounded =>
          have present : (.preV5 view domain bounded : PlannedTransaction).view ∈ block.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : block.transactions[ordinal]? = some view :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          have field : Zcash.Validation.Historical.SupportedBlockProjection.TransactionField
              { rawSha256 := fun _ => Hash32.zero
                headerId := fun _ => Hash32.zero
                transactionId := Zcash.Transaction.Identity.PreV5.identify sha }
              view
              (Zcash.Validation.Historical.SupportedProjection.fields
                (Zcash.Transaction.Identity.PreV5.identify sha)
                (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
                view domain bounded) :=
            ⟨Zcash.Validation.Historical.SupportedBlockProjection.restrictedView_wire_of_block
              wire selected, ⟨domain, bounded, rfl⟩⟩
          have hashBinding :=
            (Zcash.Validation.Historical.SupportedBlockProjection.transaction_binding field).2.1
          refine TransactionSource.preV5 ?_ rfl ?_
          · apply (Zcash.Transaction.Identity.PreV5.identify_iff sha
              (Zcash.Transaction.Identity.PreV5.originalBytes
                (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)) _).mp
            simpa [Zcash.Transaction.Identity.PreV5.originalBytes,
              Zcash.Validation.Historical.LegacyProjection.originalBytes, projectTransaction] using
              hashBinding.symm
          · exact induction (index := index + 1)
              (fun planned present => member planned (by simp [present]))
      | v5 view admission =>
          have present : (.v5 view admission : PlannedTransaction).view ∈ block.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : block.transactions[ordinal]? = some (.v5 view) :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          have viewWire := wire.v5_transaction_at selected
          refine TransactionSource.v5
            (transactionId := Zcash.Transaction.Identity.V5.digest blake view)
            (authorization := Zcash.Transaction.AuthorizationCommitment.V5.digest blake view) ?_ ?_ ?_ ?_
          · exact Zcash.Transaction.Identity.V5.digest_refines_exact_source viewWire.1
          · exact Zcash.Transaction.AuthorizationCommitment.V5.digest_refines blake viewWire.1
          · rfl
          · exact induction (index := index + 1)
              (fun planned present => member planned (by simp [present]))
      | v6 view admission =>
          have present : (.v6 view admission : PlannedTransaction).view ∈ block.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : block.transactions[ordinal]? = some (.v6 view) :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          have viewWire := wire.v6_transaction_at selected
          obtain ⟨checked, accepted⟩ :=
            (Zcash.Validation.Historical.V6Projection.checkAdmission_success_iff
              (Zcash.Validation.Historical.V6Projection.fields view)).mpr admission
          have projected : Zcash.Validation.Historical.V6ComputedProjection.fromView blake view =
              .ok (Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission) := by
            simp [Zcash.Validation.Historical.V6ComputedProjection.fromView, accepted]
          refine TransactionSource.v6 ?_ ?_
          · exact Zcash.Validation.Historical.V6ComputedProjection.fromView_success
              viewWire.1 rfl projected
          · exact induction (index := index + 1)
              (fun planned present => member planned (by simp [present]))

theorem transactionSource_of_plan (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) {cursor : Cursor} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor plan.view
      { cursor with position := cursor.limit }) (framed : plan.Framed) :
    TransactionSource sha blake 0 plan.transactions
      (projectTransactions sha blake 0 plan.transactions) := by
  apply transactionSource_of_members sha blake wire 0 plan.transactions
  intro planned present
  rw [← framed]
  exact List.mem_map.mpr ⟨planned, present, rfl⟩

theorem planExact_project_source (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) {cursor : Cursor} {plan : Plan}
    (accepted : planExact cursor = .ok plan) :
    Source sha blake cursor (plan.project sha blake) := by
  obtain ⟨wire, framed⟩ := planExact_sound accepted
  refine ⟨plan, projectTransactions sha blake 0 plan.transactions, wire, framed,
    transactionSource_of_plan sha blake wire framed, ?_⟩
  rfl

theorem decodeExact_sound (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) {cursor : Cursor} {projection : Projection}
    (accepted : decodeExact sha blake cursor = .ok projection) : Source sha blake cursor projection := by
  unfold decodeExact at accepted
  cases planned : planExact cursor with
  | error error =>
      simp only [planned, Except.map] at accepted
      cases accepted
  | ok plan =>
      have equal : plan.project sha blake = projection :=
        Except.ok.inj (by simpa only [planned, Except.map] using accepted)
      subst projection
      exact planExact_project_source sha blake planned

theorem decodeExact_of_source (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) :
    decodeExact sha blake cursor = .ok projection := by
  obtain ⟨plan, transactions, wire, framed, sourceTransactions, assembled⟩ := source
  have planned := planExact_complete wire framed
  have projected := sourceTransactions.projected
  have projectEqual : plan.project sha blake = projection := by
    unfold Plan.project
    rw [projected]
    exact assembled.symm
  unfold decodeExact
  rw [planned]
  exact congrArg Except.ok projectEqual

theorem decodeExact_iff (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor) (projection : Projection) :
    decodeExact sha blake cursor = .ok projection ↔ Source sha blake cursor projection :=
  ⟨decodeExact_sound sha blake, decodeExact_of_source sha blake⟩

/-- Reanchoring an exact supported-block source preserves the complete
consumed block preimage; it does not identify the two backing views. -/
private theorem originalBlockBytes_replace_source {cursor next replacement : Cursor}
    {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Validation.Historical.BlockProjection.originalBlockBytes
        (Zcash.Block.Supported.View.replaceSource view replacement) =
      Zcash.Validation.Historical.BlockProjection.originalBlockBytes view := by
  have advance := wire.advances
  have valid : (⟨cursor.position, next.position⟩ : Zcash.Encoding.Fields.Span).ValidFor
      cursor.bytes :=
    ⟨advance.position_le, Nat.le_trans advance.2.2.2.2 advance.1.2⟩
  have extracted := frame.extract_eq valid (Nat.le_refl _) (Nat.le_refl _)
  have moved := wire.replace_source frame
  calc
    Zcash.Validation.Historical.BlockProjection.originalBlockBytes
        (Zcash.Block.Supported.View.replaceSource view replacement) =
        replacement.bytes.extract replacement.position next.position :=
      Zcash.Validation.Historical.BlockProjection.originalBlockBytes_eq
        (next := { replacement with position := next.position }) moved.1
    _ = replacement.bytes.extract cursor.position next.position := by rw [frame.start_eq]
    _ = cursor.bytes.extract cursor.position next.position := extracted
    _ = Zcash.Validation.Historical.BlockProjection.originalBlockBytes view :=
      (Zcash.Validation.Historical.BlockProjection.originalBlockBytes_eq wire).symm

/-- Reanchoring preserves the header preimage over the exact header interval,
independently of the surrounding backing bytes. -/
private theorem originalHeaderBytes_replace_source {cursor next replacement : Cursor}
    {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
        (Zcash.Block.Supported.View.replaceSource view replacement).header =
      Zcash.Validation.Historical.BlockProjection.originalHeaderBytes view.header := by
  obtain ⟨afterHeader, header, counted, _⟩ := wire.2.2.2
  obtain ⟨headerFrame, _⟩ := frame.split header.advances
    (counted.advances Zcash.Transaction.Supported.elementMinimum).position_le
  have valid : view.header.span.ValidFor cursor.bytes := by
    simpa [Zcash.Header.Wire.View.bytes, header.cursor_eq] using header.span_valid
  have lower : cursor.position ≤ view.header.span.start :=
    by simpa only [header.start_eq] using Nat.le_refl cursor.position
  have upper : view.header.span.stop ≤ afterHeader.position :=
    by simpa only [header.stop_eq] using Nat.le_refl afterHeader.position
  have extracted := headerFrame.extract_eq valid lower upper
  change view.header.span.extract replacement.bytes =
    view.header.span.extract view.header.cursor.bytes
  rw [header.cursor_eq]
  exact extracted

/-- An agreeing bounded replacement preserves the source-observable block
materialization and the two header-level block DTO roles, while intentionally
leaving the retained backing view distinct. -/
theorem Source.backing_header_locality
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor replacement : Cursor}
    {projection : Projection} (source : Source sha blake cursor projection)
    (frame : cursor.Replacement { cursor with position := cursor.limit } replacement) :
    (Zcash.Block.Supported.View.replaceSource projection.view replacement).materialize =
      projection.view.materialize ∧
    fingerprintValue (sha (Zcash.Validation.Historical.BlockProjection.originalBlockBytes
      (Zcash.Block.Supported.View.replaceSource projection.view replacement))) =
        projection.block.rawSha256 ∧
    headerIdentity sha (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
      (Zcash.Block.Supported.View.replaceSource projection.view replacement).header) =
        projection.block.hash := by
  obtain ⟨plan, transactions, wire, framed, transactionSource, assembled⟩ := source
  subst projection
  have moved := wire.replace_source frame
  have blockBytes := originalBlockBytes_replace_source wire frame
  have headerBytes := originalHeaderBytes_replace_source wire frame
  refine ⟨moved.2, ?_, ?_⟩
  · change fingerprintValue (sha (Zcash.Validation.Historical.BlockProjection.originalBlockBytes
        (Zcash.Block.Supported.View.replaceSource plan.view replacement))) =
      fingerprintValue (sha (Zcash.Validation.Historical.BlockProjection.originalBlockBytes plan.view))
    rw [blockBytes]
  · change headerIdentity sha (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
        (Zcash.Block.Supported.View.replaceSource plan.view replacement).header) =
      headerIdentity sha (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes plan.view.header)
    rw [headerBytes]

/-- Exact V6 reanchoring preserves the selected effect payload and both digest
roles. This names no equality between the old and replacement source views. -/
theorem v6_role_payload_locality
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Transaction.Digest.V6.Fields.effectPayload
        (view.replaceSource replacement) =
      Zcash.Transaction.Digest.V6.Fields.effectPayload view ∧
    Zcash.Transaction.Identity.V6.digest blake (view.replaceSource replacement) =
      Zcash.Transaction.Identity.V6.digest blake view ∧
    Zcash.Transaction.AuthorizationCommitment.V6.digest blake (view.replaceSource replacement) =
      Zcash.Transaction.AuthorizationCommitment.V6.digest blake view :=
  ⟨(Zcash.Transaction.Digest.V6.Fields.payloads_replace_source wire frame).1,
    Zcash.Transaction.Digest.V6.Fields.txid_locality blake wire frame,
    Zcash.Transaction.Digest.V6.Fields.authorization_locality blake wire frame⟩

/-- Reanchoring changes neither V5 DTO-admission guard: the guard observes
only retained structural fields, not the backing cursor. -/
theorem v5_admission_replace_source (view : Zcash.Transaction.V5.View)
    (replacement : Cursor)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields view)) :
    Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields
        (view.replaceSource ({ view.cursor with bytes := replacement.bytes, limit := replacement.limit }))) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Zcash.Validation.Historical.V5Projection.fields,
      Zcash.Transaction.V5.View.replaceSource] using admission.outputsBounded
  · intro tail present
    apply admission.orchardFlags tail
    simpa only [Zcash.Validation.Historical.V5Projection.fields,
      Zcash.Transaction.V5.View.replaceSource] using present
  · intro absent
    apply admission.saplingNoAnchorEmpty
    simpa only [Zcash.Validation.Historical.V5Projection.fields,
      Zcash.Transaction.V5.View.replaceSource] using absent

/-- V6 field guards are cursor-independent, including the independent
Orchard and Ironwood component checks. -/
theorem v6_admission_replace_source (view : Zcash.Transaction.V6.View)
    (replacement : Cursor)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view)) :
    Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields
        (view.replaceSource ({ view.cursor with bytes := replacement.bytes, limit := replacement.limit }))) := by
  rcases view with ⟨common, ironwood, stop⟩
  cases common
  exact admission

/-- Materialized transparent fields give the historical script projections at
the same source coordinates. -/
private theorem transparent_projection_eq
    (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView)
    {left right : ByteArray}
    (sameInputs : inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize left) =
      inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize right))
    (sameOutputs : outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize left) =
      outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize right)) :
    inputs.map (fun input => Zcash.Validation.Historical.TxInput.mk input.previousOutput
      input.sequence.toNat (input.scriptSig.extract left)) =
      inputs.map (fun input => Zcash.Validation.Historical.TxInput.mk input.previousOutput
        input.sequence.toNat (input.scriptSig.extract right)) ∧
    outputs.map (fun output => Zcash.Validation.Historical.Output.mk output.value
      (output.scriptPubKey.extract left)) =
      outputs.map (fun output => Zcash.Validation.Historical.Output.mk output.value
        (output.scriptPubKey.extract right)) := by
  constructor
  · have projected := congrArg (List.map fun input : Zcash.Transaction.Transparent.Wire.Input =>
      Zcash.Validation.Historical.TxInput.mk input.previousOutput input.sequence.toNat input.scriptSig)
      sameInputs
    simpa [Zcash.Transaction.Transparent.Wire.InputView.materialize, List.map_map,
      Function.comp_def] using projected
  · have projected := congrArg (List.map fun output : Zcash.Transaction.Transparent.Wire.Output =>
      Zcash.Validation.Historical.Output.mk output.value output.scriptPubKey) sameOutputs
    simpa [Zcash.Transaction.Transparent.Wire.OutputView.materialize, List.map_map,
      Function.comp_def] using projected

private theorem v5_transparent_locality {cursor next replacement : Cursor}
    {view : Zcash.Transaction.V5.View} (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Validation.Historical.V5Projection.Body.transparentInputs
      (Zcash.Validation.Historical.V5Projection.fields (view.replaceSource replacement)) =
        Zcash.Validation.Historical.V5Projection.Body.transparentInputs
          (Zcash.Validation.Historical.V5Projection.fields view) ∧
    Zcash.Validation.Historical.V5Projection.Body.transparentOutputs
      (Zcash.Validation.Historical.V5Projection.fields (view.replaceSource replacement)) =
        Zcash.Validation.Historical.V5Projection.Body.transparentOutputs
          (Zcash.Validation.Historical.V5Projection.fields view) := by
  have materialized := wire.materialize_replace_source frame
  have inputs : view.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize replacement.bytes) =
      view.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize view.bytes) := by
    simpa [Zcash.Transaction.V5.View.materialize, Zcash.Transaction.V5.View.replaceSource,
      Zcash.Transaction.V5.View.bytes] using
      congrArg Zcash.Transaction.V5.Value.inputs materialized
  have outputs : view.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize replacement.bytes) =
      view.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize view.bytes) := by
    simpa [Zcash.Transaction.V5.View.materialize, Zcash.Transaction.V5.View.replaceSource,
      Zcash.Transaction.V5.View.bytes] using
      congrArg Zcash.Transaction.V5.Value.outputs materialized
  simpa [Zcash.Validation.Historical.V5Projection.Body.transparentInputs,
    Zcash.Validation.Historical.V5Projection.Body.transparentOutputs,
    Zcash.Validation.Historical.V5Projection.fields, Zcash.Transaction.V5.View.replaceSource,
    Zcash.Transaction.V5.View.bytes] using
      transparent_projection_eq view.inputs view.outputs inputs outputs

private theorem v6_transparent_locality {cursor next replacement : Cursor}
    {view : Zcash.Transaction.V6.View} (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    Zcash.Validation.Historical.V6Projection.Body.transparentInputs
      (Zcash.Validation.Historical.V6Projection.fields (view.replaceSource replacement)) =
        Zcash.Validation.Historical.V6Projection.Body.transparentInputs
          (Zcash.Validation.Historical.V6Projection.fields view) ∧
    Zcash.Validation.Historical.V6Projection.Body.transparentOutputs
      (Zcash.Validation.Historical.V6Projection.fields (view.replaceSource replacement)) =
        Zcash.Validation.Historical.V6Projection.Body.transparentOutputs
          (Zcash.Validation.Historical.V6Projection.fields view) := by
  have materialized := wire.materialize_replace_source frame
  have inputs : view.common.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize replacement.bytes) =
      view.common.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize view.common.bytes) := by
    simpa [Zcash.Transaction.V6.View.materialize, Zcash.Transaction.V6.View.replaceSource,
      Zcash.Transaction.V5.View.replaceSource, Zcash.Transaction.V5.View.materialize,
      Zcash.Transaction.V5.View.bytes, Zcash.Transaction.V6.View.bytes] using
      congrArg (fun value : Zcash.Transaction.V6.Value => value.common.inputs) materialized
  have outputs : view.common.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize replacement.bytes) =
      view.common.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize view.common.bytes) := by
    simpa [Zcash.Transaction.V6.View.materialize, Zcash.Transaction.V6.View.replaceSource,
      Zcash.Transaction.V5.View.replaceSource, Zcash.Transaction.V5.View.materialize,
      Zcash.Transaction.V5.View.bytes, Zcash.Transaction.V6.View.bytes] using
      congrArg (fun value : Zcash.Transaction.V6.Value => value.common.outputs) materialized
  simpa [Zcash.Validation.Historical.V6Projection.Body.transparentInputs,
    Zcash.Validation.Historical.V6Projection.Body.transparentOutputs,
    Zcash.Validation.Historical.V6Projection.fields,
    Zcash.Validation.Historical.V6Projection.Body.inputs,
    Zcash.Validation.Historical.V6Projection.Body.outputs,
    Zcash.Validation.Historical.V6Projection.Body.bytes,
    Zcash.Transaction.V6.View.replaceSource, Zcash.Transaction.V5.View.replaceSource,
    Zcash.Transaction.V5.View.bytes, Zcash.Transaction.V6.View.bytes,
    Zcash.Transaction.V6.View.cursor, Zcash.Transaction.V6.View.inputs,
    Zcash.Transaction.V6.View.outputs] using
      transparent_projection_eq view.common.inputs view.common.outputs inputs outputs

private def v5EffectPayloadValue (value : Zcash.Transaction.V5.Value) :
    Zcash.Transaction.Digest.V5.Fields.EffectPayload where
  version := value.version
  groupId := value.groupId
  branchId := value.branchId
  lockTime := value.lockTime
  expiryHeight := value.expiryHeight
  inputs := value.inputs.map fun input => ⟨input.previousOutput, input.sequence⟩
  outputs := value.outputs
  sapling := ⟨value.sapling.spends, value.sapling.outputs, value.sapling.balance, value.sapling.anchor⟩
  orchard := ⟨value.orchard.actions,
    value.orchard.tail.map fun tail => ⟨tail.flags, tail.balance, tail.anchor⟩⟩

private def v5AuthorizationPayloadValue (value : Zcash.Transaction.V5.Value) :
    Zcash.Transaction.Digest.V5.Fields.AuthorizationPayload where
  transparent := ⟨value.inputs.map (·.scriptSig)⟩
  sapling := ⟨value.sapling.spendProofs, value.sapling.spendAuthSigs,
    value.sapling.outputProofs, value.sapling.bindingSig⟩
  orchard := value.orchard.tail.map fun tail => ⟨tail.proof, tail.actionSigs, tail.bindingSig⟩

private theorem v5_effectPayload_materialize (view : Zcash.Transaction.V5.View) :
    Zcash.Transaction.Digest.V5.Fields.effectPayload view = v5EffectPayloadValue view.materialize := by
  simp [v5EffectPayloadValue, Zcash.Transaction.Digest.V5.Fields.effectPayload,
    Zcash.Transaction.V5.View.materialize, Zcash.Transaction.Transparent.Wire.InputView.materialize,
    Zcash.Pools.Sapling.WireV5.View.materialize, Zcash.Pools.Orchard.WireV5.View.materialize,
    Zcash.Pools.Orchard.WireV5.Tail.View.materialize, List.map_map, Function.comp_def]

private theorem v5_authorizationPayload_materialize (view : Zcash.Transaction.V5.View) :
    Zcash.Transaction.Digest.V5.Fields.authorizationPayload view =
      v5AuthorizationPayloadValue view.materialize := by
  simp [v5AuthorizationPayloadValue, Zcash.Transaction.Digest.V5.Fields.authorizationPayload,
    Zcash.Transaction.V5.View.materialize, Zcash.Transaction.Transparent.Wire.InputView.materialize,
    Zcash.Pools.Sapling.WireV5.View.materialize, Zcash.Pools.Orchard.WireV5.View.materialize,
    Zcash.Pools.Orchard.WireV5.Tail.View.materialize, List.map_map, Function.comp_def]

private theorem v5_payloads_eq_of_materialize_eq {left right : Zcash.Transaction.V5.View}
    (same : left.materialize = right.materialize) :
    Zcash.Transaction.Digest.V5.Fields.effectPayload left =
      Zcash.Transaction.Digest.V5.Fields.effectPayload right ∧
    Zcash.Transaction.Digest.V5.Fields.authorizationPayload left =
      Zcash.Transaction.Digest.V5.Fields.authorizationPayload right := by
  constructor
  · rw [v5_effectPayload_materialize, v5_effectPayload_materialize, same]
  · rw [v5_authorizationPayload_materialize, v5_authorizationPayload_materialize, same]

/-- Exact V5 reanchoring preserves every field of the computed historical DTO,
including both digest-installed leaves. -/
theorem v5_projected_dto_locality (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (index : Nat) {cursor next replacement : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields view)) :
    Zcash.Validation.Historical.V5ComputedProjection.computed blake index
      (view.replaceSource replacement) (v5_admission_replace_source view replacement admission) =
      Zcash.Validation.Historical.V5ComputedProjection.computed blake index view admission := by
  have payloads := v5_payloads_eq_of_materialize_eq (wire.materialize_replace_source frame)
  have moved := wire.replace_source frame
  have transactionId := Zcash.Transaction.Identity.V5.digest_eq_of_effectPayload blake moved wire payloads.1
  have branch : (view.replaceSource replacement).branchId = view.branchId := by
    cases view
    rfl
  have authorization := Zcash.Transaction.AuthorizationCommitment.V5.digest_eq_of_authorizationPayload
    blake branch payloads.2
  simp only [Zcash.Validation.Historical.V5ComputedProjection.computed]
  rw [transactionId, authorization]
  obtain ⟨inputs, outputs⟩ := v5_transparent_locality wire frame
  cases view
  simp_all [Zcash.Validation.Historical.V5ComputedProjection.assemble,
    Zcash.Validation.Historical.V5Projection.fields,
    Zcash.Validation.Historical.V5Projection.Body.transparentInputs,
    Zcash.Validation.Historical.V5Projection.Body.transparentOutputs,
    Zcash.Validation.Historical.V5Projection.Body.saplingBalance,
    Zcash.Validation.Historical.V5Projection.Body.saplingSpends,
    Zcash.Validation.Historical.V5Projection.Body.saplingCommitments,
    Zcash.Validation.Historical.V5Projection.Body.orchardBundle,
    Zcash.Transaction.V5.View.replaceSource]

/-- Exact V6 reanchoring preserves every field of the computed historical DTO,
including the separate Orchard and Ironwood components and both digest leaves. -/
theorem v6_projected_dto_locality (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor next replacement : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view)) :
    Zcash.Validation.Historical.V6ComputedProjection.computed blake
      (view.replaceSource replacement) (v6_admission_replace_source view replacement admission) =
      Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission := by
  obtain ⟨_, transactionId, authorization⟩ := v6_role_payload_locality blake wire frame
  simp only [Zcash.Validation.Historical.V6ComputedProjection.computed]
  rw [transactionId, authorization]
  obtain ⟨inputs, outputs⟩ := v6_transparent_locality wire frame
  rcases view with ⟨common, ironwood, stop⟩
  cases common
  simp_all [Zcash.Validation.Historical.V6Projection.assembleDigests,
    Zcash.Validation.Historical.V6Projection.fields,
    Zcash.Validation.Historical.V6Projection.Body.bytes,
    Zcash.Validation.Historical.V6Projection.Body.version,
    Zcash.Validation.Historical.V6Projection.Body.groupId,
    Zcash.Validation.Historical.V6Projection.Body.branchId,
    Zcash.Validation.Historical.V6Projection.Body.lockTime,
    Zcash.Validation.Historical.V6Projection.Body.expiryHeight,
    Zcash.Validation.Historical.V6Projection.Body.span,
    Zcash.Validation.Historical.V6Projection.Body.size,
    Zcash.Validation.Historical.V6Projection.Body.inputs,
    Zcash.Validation.Historical.V6Projection.Body.outputs,
    Zcash.Validation.Historical.V6Projection.Body.sapling,
    Zcash.Validation.Historical.V6Projection.Body.orchard,
    Zcash.Validation.Historical.V6Projection.Body.ironwood,
    Zcash.Validation.Historical.V6Projection.Body.transparentInputs,
    Zcash.Validation.Historical.V6Projection.Body.transparentOutputs,
    Zcash.Validation.Historical.V6Projection.Body.saplingBalance,
    Zcash.Validation.Historical.V6Projection.Body.saplingSpends,
    Zcash.Validation.Historical.V6Projection.Body.saplingCommitments,
    Zcash.Validation.Historical.V6Projection.Body.orchardBundle,
    Zcash.Validation.Historical.V6Projection.Body.ironwoodBundle,
    Zcash.Validation.Historical.V6Projection.Body.componentBundle,
    Zcash.Transaction.V6.View.replaceSource, Zcash.Transaction.V5.View.replaceSource,
    Zcash.Transaction.V6.View.version, Zcash.Transaction.V6.View.groupId,
    Zcash.Transaction.V6.View.branchId, Zcash.Transaction.V6.View.lockTime,
    Zcash.Transaction.V6.View.expiryHeight, Zcash.Transaction.V6.View.span,
    Zcash.Transaction.V6.View.inputs, Zcash.Transaction.V6.View.outputs,
    Zcash.Transaction.V6.View.sapling, Zcash.Transaction.V6.View.orchard,
    Zcash.Transaction.V6.View.ironwood, Zcash.Transaction.V6.View.bytes]


private theorem preV5_domain_replace_source (view : Zcash.Transaction.Supported.View)
    (replacement : Cursor) (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view) :
    Zcash.Transaction.Identity.PreV5.IdentityDomain
      (view.replaceSource replacement.bytes replacement.limit) := by
  simpa only [Zcash.Transaction.Supported.View.replaceSource] using
    (Zcash.Transaction.Identity.PreV5.identityDomain_withCursor view
      { view.cursor with bytes := replacement.bytes, limit := replacement.limit }).mpr domain

private theorem preV5_bound_replace_source (view : Zcash.Transaction.Supported.View)
    (replacement : Cursor) (bounded : view.outputs.length ≤ UInt32.size) :
    (view.replaceSource replacement.bytes replacement.limit).outputs.length ≤ UInt32.size := by
  cases view with
  | legacy body => cases body <;> exact bounded
  | v3 body => cases body; exact bounded
  | v4 body => cases body; exact bounded
  | v5 body => cases body; exact bounded
  | v6 body => rcases body with ⟨common, ironwood, stop⟩; cases common; exact bounded

private theorem preV5_fields_of_observations
    (digest : Zcash.Validation.Historical.SupportedProjection.Digest)
    (left right : Cursor) (view : Zcash.Transaction.Supported.View)
    (leftDomain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (rightDomain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size)
    (samePosition : left.position = right.position) (sameLimit : left.limit = right.limit)
    (sameDigest : digest (Zcash.Validation.Historical.LegacyProjection.originalBytes left) =
      digest (Zcash.Validation.Historical.LegacyProjection.originalBytes right))
    (sameInputs : view.inputs.map (fun input => input.scriptSig.extract left.bytes) =
      view.inputs.map (fun input => input.scriptSig.extract right.bytes))
    (sameOutputs : view.outputs.map (fun output => output.scriptPubKey.extract left.bytes) =
      view.outputs.map (fun output => output.scriptPubKey.extract right.bytes)) :
    Zcash.Validation.Historical.SupportedProjection.fields digest left view leftDomain bounded =
      Zcash.Validation.Historical.SupportedProjection.fields digest right view rightDomain bounded := by
  cases view <;> simp only [Zcash.Validation.Historical.SupportedProjection.fields,
    Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits]
  · rename_i legacy
    cases legacy <;> simp_all [Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents]
    all_goals exact ⟨by simpa [Zcash.Transaction.Supported.View.inputs] using sameInputs,
      by simpa [Zcash.Transaction.Supported.View.outputs] using sameOutputs⟩
  · simp_all [Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents]
    exact ⟨by simpa [Zcash.Transaction.Supported.View.inputs] using sameInputs,
      by simpa [Zcash.Transaction.Supported.View.outputs] using sameOutputs⟩
  · simp_all [Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents]
    exact ⟨by simpa [Zcash.Transaction.Supported.View.inputs] using sameInputs,
      by simpa [Zcash.Transaction.Supported.View.outputs] using sameOutputs⟩

private theorem preV5_fields_ignore_view_cursor
    (digest : Zcash.Validation.Historical.SupportedProjection.Digest)
    (cursor source : Cursor) (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    Zcash.Validation.Historical.SupportedProjection.fields digest cursor
      (view.replaceSource source.bytes source.limit)
      (preV5_domain_replace_source view source domain)
      (preV5_bound_replace_source view source bounded) =
    Zcash.Validation.Historical.SupportedProjection.fields digest cursor view domain bounded := by
  cases view <;> simp only [Zcash.Validation.Historical.SupportedProjection.fields,
    Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits,
    Zcash.Transaction.Supported.View.replaceSource,
    Zcash.Transaction.Supported.View.withCursor]
  · rename_i legacy
    cases legacy <;> rfl
  · rfl
  · rfl

private def transparentMaterialized : Zcash.Transaction.Supported.Value →
    List Zcash.Transaction.Transparent.Wire.Input × List Zcash.Transaction.Transparent.Wire.Output
  | .legacy (.v1 body) => (body.inputs, body.outputs)
  | .legacy (.effectiveV2 body) => (body.inputs, body.outputs)
  | .v3 body => (body.inputs, body.outputs)
  | .v4 body => (body.inputs, body.outputs)
  | .v5 body => (body.inputs, body.outputs)
  | .v6 body => (body.common.inputs, body.common.outputs)

private theorem transparent_source_locality {cursor next replacement : Cursor}
    {view : Zcash.Transaction.Supported.View}
    (wire : Zcash.Transaction.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    view.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize replacement.bytes) =
      view.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize view.cursor.bytes) ∧
    view.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize replacement.bytes) =
      view.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize view.cursor.bytes) := by
  have materialized := congrArg transparentMaterialized (wire.materialize_replace_source frame)
  have layout (body : Zcash.Transaction.Supported.View) :
      transparentMaterialized (body.withCursor replacement).materialize =
        (body.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize replacement.bytes),
         body.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize replacement.bytes)) ∧
      transparentMaterialized body.materialize =
        (body.inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize body.cursor.bytes),
         body.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize body.cursor.bytes)) := by
    cases body
    case' legacy legacy => cases legacy
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨moved, original⟩ := layout view
  rw [moved, original] at materialized
  exact Prod.mk.inj materialized

private theorem preV5_projected_dto_locality
    (sha : Zcash.Primitives.Sha256.Interpretation) {cursor next replacement : Cursor}
    {view : Zcash.Transaction.Supported.View}
    (wire : Zcash.Transaction.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    let moved := view.replaceSource replacement.bytes replacement.limit
    Zcash.Validation.Historical.SupportedProjection.fields
      (Zcash.Transaction.Identity.PreV5.identify sha)
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor moved) moved
      (preV5_domain_replace_source view replacement domain)
      (preV5_bound_replace_source view replacement bounded) =
    Zcash.Validation.Historical.SupportedProjection.fields
      (Zcash.Transaction.Identity.PreV5.identify sha)
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view) view domain bounded := by
  dsimp
  let left : Cursor := { replacement with limit := next.position }
  let right : Cursor := { cursor with limit := next.position }
  have stop : view.span.stop = next.position := by
    simpa [Zcash.Transaction.Supported.View.next] using congrArg Cursor.position wire.next_eq
  have leftCursor : Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor
      (view.replaceSource replacement.bytes replacement.limit) = left := by
    simp [left, Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor,
      Zcash.Transaction.Supported.View.replaceSource, wire.cursor_eq, frame.start_eq, stop]
  have rightCursor : Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view = right := by
    simp only [Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor]
    rw [wire.cursor_eq]
    simp [right, stop]
  have transparent := transparent_source_locality wire frame
  rw [wire.cursor_eq] at transparent
  have advance := wire.advances
  have valid : (⟨cursor.position, next.position⟩ : Zcash.Encoding.Fields.Span).ValidFor cursor.bytes :=
    ⟨advance.position_le, Nat.le_trans advance.2.2.2.2 advance.1.2⟩
  have extracted := frame.extract_eq valid (Nat.le_refl _) (Nat.le_refl _)
  have raw : Zcash.Validation.Historical.LegacyProjection.originalBytes left =
      Zcash.Validation.Historical.LegacyProjection.originalBytes right := by
    change replacement.bytes.extract replacement.position next.position =
      cursor.bytes.extract cursor.position next.position
    rw [frame.start_eq]
    exact extracted
  have inputs : view.inputs.map (fun input => input.scriptSig.extract left.bytes) =
      view.inputs.map (fun input => input.scriptSig.extract right.bytes) := by
    simpa [left, right, List.map_map, Function.comp_def,
      Zcash.Transaction.Transparent.Wire.InputView.materialize] using
      congrArg (List.map Zcash.Transaction.Transparent.Wire.Input.scriptSig) transparent.1
  have outputs : view.outputs.map (fun output => output.scriptPubKey.extract left.bytes) =
      view.outputs.map (fun output => output.scriptPubKey.extract right.bytes) := by
    simpa [left, right, List.map_map, Function.comp_def,
      Zcash.Transaction.Transparent.Wire.OutputView.materialize] using
      congrArg (List.map Zcash.Transaction.Transparent.Wire.Output.scriptPubKey) transparent.2
  have fields := preV5_fields_of_observations
    (Zcash.Transaction.Identity.PreV5.identify sha) left right view domain domain bounded
    (by simp [left, right, frame.start_eq]) (by simp [left, right])
    (congrArg (Zcash.Transaction.Identity.PreV5.identify sha) raw) inputs outputs
  rw [leftCursor, rightCursor]
  exact (preV5_fields_ignore_view_cursor _ _ replacement view domain bounded).trans fields

private theorem transaction_frame_of_block
    {cursor next replacement : Cursor} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement)
    {index : Nat} {transaction : Zcash.Transaction.Supported.View}
    (selected : view.transactions[index]? = some transaction) :
    ∃ source : Zcash.Transaction.Supported.ViewWireSpec transaction.cursor transaction transaction.next,
      transaction.cursor.Replacement transaction.next
        { transaction.cursor with bytes := replacement.bytes, limit := replacement.limit } := by
  obtain ⟨source, bytes, limit, within⟩ := wire.transaction_at selected
  refine ⟨source, ?_⟩
  have lower : cursor.position ≤ transaction.cursor.position := by
    simpa only [wire.2.1, source.start_eq] using within.1
  have upper : transaction.next.position ≤ next.position := by
    simpa only [source.stop_eq, wire.2.2.1] using within.2
  have transactionFits : transaction.cursor.position ≤ replacement.limit :=
    Nat.le_trans source.advances.position_le (Nat.le_trans upper frame.fits)
  refine ⟨⟨transactionFits, frame.valid.2⟩, ?_,
    Nat.le_trans upper frame.fits, ?_⟩
  · rfl
  · intro offset inside before
    rw [bytes]
    exact frame.agrees offset (Nat.le_trans lower inside) (Nat.lt_of_lt_of_le before upper)

private def reanchorPlanned (planned : PlannedTransaction) (replacement : Cursor) : PlannedTransaction :=
  match planned with
  | .preV5 view domain bounded =>
      .preV5 (view.replaceSource replacement.bytes replacement.limit)
        (preV5_domain_replace_source view replacement domain)
        (preV5_bound_replace_source view replacement bounded)
  | .v5 view admission =>
      .v5 (view.replaceSource ({ view.cursor with bytes := replacement.bytes, limit := replacement.limit }))
        (v5_admission_replace_source view
          { view.cursor with bytes := replacement.bytes, limit := replacement.limit } admission)
  | .v6 view admission =>
      .v6 (view.replaceSource ({ view.cursor with bytes := replacement.bytes, limit := replacement.limit }))
        (v6_admission_replace_source view
          { view.cursor with bytes := replacement.bytes, limit := replacement.limit } admission)

private theorem reanchorPlanned_view (planned : PlannedTransaction) (replacement : Cursor) :
    (reanchorPlanned planned replacement).view =
      planned.view.replaceSource replacement.bytes replacement.limit := by
  cases planned with
  | preV5 view domain bounded => rfl
  | v5 view admission => rfl
  | v6 view admission => rfl

private theorem projectTransactions_reanchor
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor next replacement : Cursor} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) (index : Nat)
    (plans : List PlannedTransaction)
    (member : ∀ planned ∈ plans, planned.view ∈ view.transactions) :
    projectTransactions sha blake index (plans.map fun planned => reanchorPlanned planned replacement) =
      projectTransactions sha blake index plans := by
  induction plans generalizing index with
  | nil => rfl
  | cons planned plans induction =>
      have tailMember : ∀ other ∈ plans, other.view ∈ view.transactions :=
        fun other present => member other (by simp [present])
      cases planned with
      | preV5 transaction domain bounded =>
          have present : (.preV5 transaction domain bounded : PlannedTransaction).view ∈ view.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : view.transactions[ordinal]? = some transaction :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          obtain ⟨source, transactionFrame⟩ := transaction_frame_of_block wire frame selected
          have fields := preV5_projected_dto_locality sha source transactionFrame domain bounded
          simp only [List.map_cons, projectTransactions, reanchorPlanned, projectTransaction]
          rw [fields]
          exact congrArg (List.cons
            (projectTransaction sha blake index (.preV5 transaction domain bounded)))
            (induction (index + 1) tailMember)
      | v5 transaction admission =>
          have present : (.v5 transaction admission : PlannedTransaction).view ∈ view.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : view.transactions[ordinal]? = some (.v5 transaction) :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          obtain ⟨source, transactionFrame⟩ := transaction_frame_of_block wire frame selected
          have v5Frame : transaction.cursor.Replacement transaction.next
              { transaction.cursor with bytes := replacement.bytes, limit := replacement.limit } :=
            transactionFrame
          have fields := v5_projected_dto_locality blake index
            (show Zcash.Transaction.V5.ViewWireSpec transaction.cursor transaction transaction.next from source)
            v5Frame admission
          simp only [List.map_cons, projectTransactions, reanchorPlanned, projectTransaction]
          rw [fields]
          exact congrArg (List.cons
            (projectTransaction sha blake index (.v5 transaction admission)))
            (induction (index + 1) tailMember)
      | v6 transaction admission =>
          have present : (.v6 transaction admission : PlannedTransaction).view ∈ view.transactions :=
            member _ (by simp)
          obtain ⟨ordinal, inside, equal⟩ := List.mem_iff_getElem.mp present
          have selected : view.transactions[ordinal]? = some (.v6 transaction) :=
            List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩
          obtain ⟨source, transactionFrame⟩ := transaction_frame_of_block wire frame selected
          have v6Frame : transaction.cursor.Replacement transaction.next
              { transaction.cursor with bytes := replacement.bytes, limit := replacement.limit } :=
            transactionFrame
          have fields := v6_projected_dto_locality blake
            (show Zcash.Transaction.V6.ViewWireSpec transaction.cursor transaction transaction.next from source)
            v6Frame admission
          simp only [List.map_cons, projectTransactions, reanchorPlanned, projectTransaction]
          rw [fields]
          exact congrArg (List.cons
            (projectTransaction sha blake index (.v6 transaction admission)))
            (induction (index + 1) tailMember)

private def reanchorPlan (plan : Plan) (replacement : Cursor) : Plan :=
  { view := Zcash.Block.Supported.View.replaceSource plan.view replacement
    transactions := plan.transactions.map fun planned => reanchorPlanned planned replacement }

private theorem reanchorPlan_framed (plan : Plan) (replacement : Cursor)
    (framed : plan.Framed) : (reanchorPlan plan replacement).Framed := by
  unfold reanchorPlan Plan.Framed
  simp only [List.map_map]
  simpa [Zcash.Block.Supported.View.replaceSource, Zcash.Block.Framing.View.replaceSource,
    Function.comp_def, reanchorPlanned_view] using congrArg
      (List.map fun transaction =>
        transaction.replaceSource replacement.bytes replacement.limit) framed

private theorem block_fields_replace_source {replacement : Cursor}
    {view : Zcash.Block.Supported.View}
    (raw : Zcash.Validation.Historical.BlockProjection.originalBlockBytes
        (Zcash.Block.Supported.View.replaceSource view replacement) =
      Zcash.Validation.Historical.BlockProjection.originalBlockBytes view)
    (header : Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
        (Zcash.Block.Supported.View.replaceSource view replacement).header =
      Zcash.Validation.Historical.BlockProjection.originalHeaderBytes view.header)
    (digests : Zcash.Validation.Historical.BlockProjection.Digests)
    (transactions : List Zcash.Validation.Historical.Transaction) :
    Zcash.Validation.Historical.BlockProjection.fields digests
      (Zcash.Block.Supported.View.replaceSource view replacement) transactions =
      Zcash.Validation.Historical.BlockProjection.fields digests view transactions := by
  unfold Zcash.Validation.Historical.BlockProjection.fields
  rw [raw, header]
  simp only [Zcash.Block.Supported.View.replaceSource,
    Zcash.Block.Framing.View.replaceSource]

private theorem reanchorPlan_block_locality
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor next replacement : Cursor} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor plan.view next)
    (frame : cursor.Replacement next replacement) (framed : plan.Framed) :
    ((reanchorPlan plan replacement).project sha blake).block =
      (plan.project sha blake).block := by
  have transactions := projectTransactions_reanchor sha blake wire frame 0 plan.transactions
    (fun planned present => by
      rw [← framed]
      exact List.mem_map.mpr ⟨planned, present, rfl⟩)
  have blockBytes := originalBlockBytes_replace_source wire frame
  have headerBytes := originalHeaderBytes_replace_source wire frame
  unfold Plan.project Plan.assemble
  simp only [reanchorPlan]
  rw [transactions, blockBytes, headerBytes]
  exact block_fields_replace_source blockBytes headerBytes _ _

private theorem exact_block_frame {cursor replacement : Cursor}
    {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view
      { cursor with position := cursor.limit })
    (frame : cursor.Replacement { cursor with position := cursor.limit } replacement) :
    cursor.Replacement { cursor with position := cursor.limit }
      { replacement with limit := cursor.limit } := by
  have ordered : cursor.position ≤ cursor.limit := by
    simpa using wire.advances.position_le
  refine ⟨⟨?_, Nat.le_trans frame.fits frame.valid.2⟩, frame.start_eq, Nat.le_refl _, frame.agrees⟩
  rw [frame.start_eq]
  exact ordered

private theorem authorizationLeavesOf_views_replace_source
    (views : List Zcash.Transaction.Supported.View) (replacement : Cursor)
    (transactions : List Zcash.Validation.Historical.Transaction) :
    Projection.authorizationLeavesOf
      (views.map fun view => view.replaceSource replacement.bytes replacement.limit)
      transactions =
    Projection.authorizationLeavesOf views transactions := by
  induction views generalizing transactions with
  | nil => rfl
  | cons view views induction =>
      cases transactions with
      | nil => rfl
      | cons transaction transactions =>
          have legacy := congrArg (List.cons Zcash.Commitments.AuthorizationMerkle.preV5Leaf)
            (induction transactions)
          have modern := congrArg (List.cons (transaction.authDigest.getD Hash32.zero))
            (induction transactions)
          cases view with
          | legacy _ => exact legacy
          | v3 _ => exact legacy
          | v4 _ => exact legacy
          | v5 _ => exact modern
          | v6 _ => exact modern

private theorem authorizationLeavesOf_reanchor (plans : List PlannedTransaction)
    (replacement : Cursor) (transactions : List Zcash.Validation.Historical.Transaction) :
    Projection.authorizationLeavesOf
      ((plans.map fun planned => reanchorPlanned planned replacement).map PlannedTransaction.view)
      transactions =
    Projection.authorizationLeavesOf (plans.map PlannedTransaction.view) transactions := by
  simpa [List.map_map, Function.comp_def, reanchorPlanned_view] using
    authorizationLeavesOf_views_replace_source (plans.map PlannedTransaction.view) replacement transactions

/-- An agreeing bounded replacement retains the complete determined DTO and both
ordered leaf lists. Exact decoding restricts the replacement to the same endpoint. -/
theorem Source.backing_locality
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor replacement : Cursor}
    {projection : Projection} (source : Source sha blake cursor projection)
    (frame : cursor.Replacement { cursor with position := cursor.limit } replacement) :
    ∃ relocated : Projection,
      decodeExact sha blake { replacement with limit := cursor.limit } = .ok relocated ∧
      relocated.view = Zcash.Block.Supported.View.replaceSource projection.view
        { replacement with limit := cursor.limit } ∧
      relocated.block = projection.block ∧
      relocated.transactionLeaves = projection.transactionLeaves ∧
      relocated.authorizationLeaves = projection.authorizationLeaves := by
  obtain ⟨plan, transactions, wire, framed, transactionSource, assembled⟩ := source
  have projected : projectTransactions sha blake 0 plan.transactions = transactions :=
    transactionSource.projected
  have original : plan.project sha blake = projection := by
    unfold Plan.project
    rw [projected]
    exact assembled.symm
  let exactReplacement : Cursor := { replacement with limit := cursor.limit }
  have exactFrame : cursor.Replacement { cursor with position := cursor.limit } exactReplacement :=
    exact_block_frame wire frame
  let relocatedPlan := reanchorPlan plan exactReplacement
  have relocatedWire : Zcash.Block.Supported.ViewWireSpec exactReplacement relocatedPlan.view
      { exactReplacement with position := exactReplacement.limit } := by
    simpa [relocatedPlan, reanchorPlan, exactReplacement] using (wire.replace_source exactFrame).1
  have relocatedFramed : relocatedPlan.Framed := reanchorPlan_framed plan exactReplacement framed
  have accepted : planExact exactReplacement = .ok relocatedPlan :=
    planExact_complete relocatedWire relocatedFramed
  let relocated : Projection := relocatedPlan.project sha blake
  have blocks : relocated.block = (plan.project sha blake).block := by
    exact reanchorPlan_block_locality sha blake wire exactFrame framed
  have transactionLeaves : relocated.transactionLeaves = (plan.project sha blake).transactionLeaves := by
    unfold Projection.transactionLeaves
    exact congrArg (fun block : Zcash.Primitives.Historical.Block =>
      block.transactions.map (·.hash)) blocks
  have relocatedViews : relocated.view.transactions =
      (plan.transactions.map fun planned => reanchorPlanned planned exactReplacement).map
        PlannedTransaction.view := by
    dsimp [relocated, Plan.project, Plan.assemble, relocatedPlan, reanchorPlan]
    change (plan.view.replaceSource exactReplacement).transactions =
      (plan.transactions.map fun planned => reanchorPlanned planned exactReplacement).map
        PlannedTransaction.view
    simp only [Zcash.Block.Supported.View.replaceSource,
      Zcash.Block.Framing.View.replaceSource]
    rw [← framed]
    simp [List.map_map, Function.comp_def, reanchorPlanned_view]
  have originalViews : (plan.project sha blake).view.transactions = plan.view.transactions := by
    unfold Plan.project Plan.assemble
    rfl
  have authorizationLeaves : relocated.authorizationLeaves =
      (plan.project sha blake).authorizationLeaves := by
    unfold Projection.authorizationLeaves
    rw [blocks, relocatedViews, originalViews, ← framed]
    exact authorizationLeavesOf_reanchor plan.transactions exactReplacement
      (plan.project sha blake).block.transactions
  refine ⟨relocated, ?_, ?_, blocks.trans (congrArg Projection.block original),
    transactionLeaves.trans (congrArg Projection.transactionLeaves original),
    authorizationLeaves.trans (congrArg Projection.authorizationLeaves original)⟩
  · unfold decodeExact
    rw [accepted]
    rfl
  · change relocatedPlan.view = Zcash.Block.Supported.View.replaceSource projection.view exactReplacement
    rw [← original]
    rfl

/-- Every source-bound projection carries the raw SHA fingerprint in its
declared wire and ordinary raw-display conventions. The header identity stays
separate: it retains the pre-V5 SHA256d `uint256` conversion. -/
theorem Source.fingerprint_representation
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : Projection} (source : Source sha blake cursor projection) :
    projection.block.rawSha256.toWireBytes =
      reversedDigestBytes (sha
        (Zcash.Validation.Historical.BlockProjection.originalBlockBytes projection.view)) ∧
      projection.block.rawSha256.displayHex = rawDigestHex (sha
        (Zcash.Validation.Historical.BlockProjection.originalBlockBytes projection.view)) := by
  obtain ⟨plan, transactions, wire, framed, transactionSource, assembled⟩ := source
  subst projection
  constructor
  · exact fingerprintValue_toWireBytes _
  · exact fingerprintValue_displayHex _

/-- The header role is deliberately not the fingerprint conversion: it keeps
the raw SHA256d bytes in the pre-V5 identity's `uint256` wire order. -/
theorem Source.headerIdentity_wire
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : Projection} (source : Source sha blake cursor projection) :
    projection.block.hash.toWireBytes =
      (sha (sha (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
        projection.view.header)).val).val := by
  obtain ⟨plan, transactions, wire, framed, transactionSource, assembled⟩ := source
  subst projection
  rw [headerIdentity_eq_identify]
  exact Zcash.Transaction.Identity.PreV5.identify_wire sha _

theorem Projection.authorizationLeavesOf_length
    (views : List Zcash.Transaction.Supported.View)
    (transactions : List Zcash.Validation.Historical.Transaction)
    (same : views.length = transactions.length) :
    (Projection.authorizationLeavesOf views transactions).length = views.length := by
  induction views generalizing transactions with
  | nil => simp [Projection.authorizationLeavesOf]
  | cons view views induction =>
      cases transactions with
      | nil => simp at same
      | cons transaction transactions =>
          cases view <;>
            simp [Projection.authorizationLeavesOf, induction transactions (Nat.succ.inj same)]

theorem Source.occurrence_lengths {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) :
    projection.view.transactions.length = projection.block.transactions.length := by
  obtain ⟨plan, transactions, wire, framed, sourceTransactions, assembled⟩ := source
  rw [assembled]
  change plan.view.transactions.length = transactions.length
  calc
    plan.view.transactions.length = plan.transactions.length := by
      simpa using (congrArg List.length framed).symm
    _ = transactions.length := sourceTransactions.length

theorem Source.transactionLeaves_length {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) :
    projection.transactionLeaves.length = projection.view.transactions.length := by
  unfold Projection.transactionLeaves
  simp only [List.length_map]
  exact source.occurrence_lengths.symm

/-- Every framed view occurrence has a projection transaction at the same
ordinal.  The underlying `TransactionSource` retains the corresponding
format-specific digest role. -/
theorem Source.transaction_at {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) {ordinal : Nat}
    {view : Zcash.Transaction.Supported.View}
    (selected : projection.view.transactions[ordinal]? = some view) :
    ∃ transaction, projection.block.transactions[ordinal]? = some transaction := by
  obtain ⟨plan, transactions, wire, framed, sourceTransactions, assembled⟩ := source
  have viewEq : projection.view = plan.view := by
    simpa [Plan.assemble, Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg Projection.view assembled
  have transactionEq : projection.block.transactions = transactions := by
    simpa [Plan.assemble, Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (·.block.transactions) assembled
  rw [viewEq] at selected
  have mapped : (plan.transactions.map PlannedTransaction.view)[ordinal]? = some view := by
    rw [framed]
    exact selected
  cases planned : plan.transactions[ordinal]? with
  | none =>
      simp only [List.getElem?_map, planned, Option.map_none] at mapped
      cases mapped
  | some planned =>
      obtain ⟨transaction, transactionAt⟩ := sourceTransactions.lookup planned
      rw [transactionEq]
      exact ⟨transaction, transactionAt⟩

/-- The same-ordinal projection theorem with the singleton source witness
that exposes both the selected transaction identity and authorization role. -/
theorem Source.transaction_at_role {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) {ordinal : Nat}
    {view : Zcash.Transaction.Supported.View}
    (selected : projection.view.transactions[ordinal]? = some view) :
    ∃ planned transaction, planned.view = view ∧
      projection.block.transactions[ordinal]? = some transaction ∧
      TransactionSource sha blake ordinal [planned] [transaction] := by
  obtain ⟨plan, transactions, wire, framed, sourceTransactions, assembled⟩ := source
  have viewEq : projection.view = plan.view := by
    simpa [Plan.assemble, Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg Projection.view assembled
  have transactionEq : projection.block.transactions = transactions := by
    simpa [Plan.assemble, Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (·.block.transactions) assembled
  rw [viewEq] at selected
  have mapped : (plan.transactions.map PlannedTransaction.view)[ordinal]? = some view := by
    rw [framed]
    exact selected
  cases planAt : plan.transactions[ordinal]? with
  | none =>
      simp only [List.getElem?_map, planAt, Option.map_none] at mapped
      cases mapped
  | some selectedPlan =>
      have plannedView : selectedPlan.view = view := by
        simpa only [List.getElem?_map, planAt, Option.map_some, Option.some.injEq] using mapped
      obtain ⟨transaction, transactionAt, role⟩ := sourceTransactions.role_at planAt
      rw [transactionEq]
      exact ⟨selectedPlan, transaction, plannedView, transactionAt, by simpa using role⟩

theorem Source.authorizationLeaves_length {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) :
    projection.authorizationLeaves.length = projection.view.transactions.length := by
  change (Projection.authorizationLeavesOf projection.view.transactions
    projection.block.transactions).length = projection.view.transactions.length
  exact Projection.authorizationLeavesOf_length _ _ source.occurrence_lengths

def authorizationLeafAt (view : Zcash.Transaction.Supported.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Hash32 :=
  match view with
  | .v5 _ => transaction.authDigest.getD Hash32.zero
  | .v6 _ => transaction.authDigest.getD Hash32.zero
  | _ => Zcash.Commitments.AuthorizationMerkle.preV5Leaf

private theorem authorizationLeavesOf_at
    (views : List Zcash.Transaction.Supported.View)
    (transactions : List Zcash.Validation.Historical.Transaction) (ordinal : Nat)
    {view : Zcash.Transaction.Supported.View} {transaction : Zcash.Validation.Historical.Transaction}
    (selected : views[ordinal]? = some view) (projected : transactions[ordinal]? = some transaction) :
    (Projection.authorizationLeavesOf views transactions)[ordinal]? =
      some (authorizationLeafAt view transaction) := by
  induction ordinal generalizing views transactions with
  | zero =>
      cases views with
      | nil => simp at selected
      | cons head views =>
        cases transactions with
        | nil => simp at projected
        | cons value transactions =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected projected
          subst head
          subst value
          cases view <;> rfl
  | succ ordinal ih =>
      cases views with
      | nil => simp at selected
      | cons head views =>
        cases transactions with
        | nil => simp at projected
        | cons value transactions =>
          have tail := ih views transactions (by simpa using selected) (by simpa using projected)
          cases head <;> simpa only [Projection.authorizationLeavesOf, List.getElem?_cons_succ] using tail

/-- Every present original occurrence yields its projected DTO and both tree
leaves at precisely its original ordinal. The singleton source witness fixes
the identity and authorization construction and excludes the V5/V6 fallback. -/
theorem Source.leaves_at {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) {ordinal : Nat}
    {view : Zcash.Transaction.Supported.View}
    (selected : projection.view.transactions[ordinal]? = some view) :
    ∃ planned transaction, planned.view = view ∧
      projection.block.transactions[ordinal]? = some transaction ∧
      projection.transactionLeaves[ordinal]? = some transaction.hash ∧
      projection.authorizationLeaves[ordinal]? = (match view with
        | .v5 _ => transaction.authDigest
        | .v6 _ => transaction.authDigest
        | _ => some Zcash.Commitments.AuthorizationMerkle.preV5Leaf) ∧
      TransactionSource sha blake ordinal [planned] [transaction] := by
  obtain ⟨planned, transaction, plannedView, projected, role⟩ := source.transaction_at_role selected
  have auth := authorizationLeavesOf_at _ _ ordinal selected projected
  refine ⟨planned, transaction, plannedView, projected, ?_, ?_, role⟩
  · simp [Projection.transactionLeaves, List.getElem?_map, projected]
  · change (Projection.authorizationLeavesOf _ _)[ordinal]? = _
    rw [auth]
    subst view
    cases role with
    | @preV5 index view domain bounded transaction plans transactions identity fields tail =>
        cases view with
        | legacy _ | v3 _ | v4 _ => rfl
        | v5 _ => exact False.elim domain
        | v6 _ => exact False.elim domain
    | @v5 index view admission transactionId authorization transaction plans transactions identity authSource fields tail =>
        simp [authorizationLeafAt, PlannedTransaction.view, fields,
          Zcash.Validation.Historical.V5ComputedProjection.assemble]
    | @v6 index view admission transaction plans transactions record tail =>
        obtain ⟨authorization, authorizationSource, authorizationDigest⟩ := record.authorization
        simp [authorizationLeafAt, PlannedTransaction.view, authorizationDigest]

/-- A selected V6 occurrence retains its original `.v6 view` position and both
independent digest specifications through the V6 record; its authorization
leaf is the computed V6 role, never a legacy placeholder. -/
theorem Source.v6_leaves_at {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (source : Source sha blake cursor projection) {ordinal : Nat} {view : Zcash.Transaction.V6.View}
    (selected : projection.view.transactions[ordinal]? = some (.v6 view)) :
    ∃ admission transaction transactionId authorization,
      projection.block.transactions[ordinal]? = some transaction ∧
      projection.transactionLeaves[ordinal]? = some transaction.hash ∧
      projection.authorizationLeaves[ordinal]? =
        some (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization.raw) ∧
      Zcash.Validation.Historical.V6ComputedProjection.Record blake view.bytes view transaction ∧
      Zcash.Transaction.Identity.V6.DigestSpec blake view transactionId ∧
      Zcash.Transaction.AuthorizationCommitment.V6.DigestSpec blake view authorization ∧
      transaction.hash = Zcash.Validation.Historical.V6ComputedProjection.hash32 transactionId.raw ∧
      transaction = Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission := by
  obtain ⟨planned, transaction, plannedView, projected, transactionLeaf, authorizationLeaf, role⟩ :=
    source.leaves_at selected
  cases role with
  | @preV5 index original domain bounded transaction plans transactions identity fields tail =>
      cases original with
      | legacy _ => simp [PlannedTransaction.view] at plannedView
      | v3 _ => simp [PlannedTransaction.view] at plannedView
      | v4 _ => simp [PlannedTransaction.view] at plannedView
      | v5 _ => simp [PlannedTransaction.view] at plannedView
      | v6 _ => exact False.elim domain
  | @v5 index original admission transactionId authorization transaction plans transactions identity
      authorizationSource fields tail =>
      simp [PlannedTransaction.view] at plannedView
  | @v6 index original admission transaction plans transactions record tail =>
      injection plannedView with originalEq
      subst original
      obtain ⟨transactionId, transactionIdSource, transactionIdHash⟩ := record.identity
      obtain ⟨authorization, authorizationSource, authorizationDigest⟩ := record.authorization
      exact ⟨admission, transaction, transactionId, authorization, projected, transactionLeaf,
        authorizationLeaf.trans authorizationDigest, record, transactionIdSource, authorizationSource,
        transactionIdHash, by simpa using v6_record_computed record⟩
/-- A V6 leaf selected from a mixed source retains its original record and
both digest specifications while an exact local reanchoring preserves the
payload and digest roles. -/
theorem Source.v6_role_payload_locality_at
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : Projection} (source : Source sha blake cursor projection)
    {ordinal : Nat} {view : Zcash.Transaction.V6.View}
    (selected : projection.view.transactions[ordinal]? = some (.v6 view))
    {replacement : Cursor}
    (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next)
    (frame : view.cursor.Replacement view.next replacement) :
    ∃ transaction transactionId authorization,
      projection.block.transactions[ordinal]? = some transaction ∧
      projection.transactionLeaves[ordinal]? = some transaction.hash ∧
      projection.authorizationLeaves[ordinal]? =
        some (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization.raw) ∧
      Zcash.Validation.Historical.V6ComputedProjection.Record blake view.bytes view transaction ∧
      Zcash.Transaction.Identity.V6.DigestSpec blake view transactionId ∧
      Zcash.Transaction.AuthorizationCommitment.V6.DigestSpec blake view authorization ∧
      Zcash.Transaction.Digest.V6.Fields.effectPayload
        (view.replaceSource replacement) =
          Zcash.Transaction.Digest.V6.Fields.effectPayload view ∧
      Zcash.Transaction.Identity.V6.digest blake (view.replaceSource replacement) =
        Zcash.Transaction.Identity.V6.digest blake view ∧
      Zcash.Transaction.AuthorizationCommitment.V6.digest blake (view.replaceSource replacement) =
        Zcash.Transaction.AuthorizationCommitment.V6.digest blake view := by
  obtain ⟨admission, transaction, transactionId, authorization, projected, transactionLeaf,
    authorizationLeaf, record, transactionIdSource, authorizationSource, _, _⟩ :=
      source.v6_leaves_at selected
  obtain ⟨payload, transactionIdLocal, authorizationLocal⟩ :=
    v6_role_payload_locality blake wire frame
  exact ⟨transaction, transactionId, authorization, projected, transactionLeaf,
    authorizationLeaf, record, transactionIdSource, authorizationSource, payload,
    transactionIdLocal, authorizationLocal⟩
theorem preV5_projection_preserved (sha : Zcash.Primitives.Sha256.Interpretation)
    (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    projectTransactions sha blake index [.preV5 view domain bounded] =
      [Zcash.Validation.Historical.SupportedProjection.fields
        (Zcash.Transaction.Identity.PreV5.identify sha)
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
        view domain bounded] := rfl

theorem preV5_projection_source (sha : Zcash.Primitives.Sha256.Interpretation)
    {view : Zcash.Transaction.Supported.View}
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size)
    (wire : Zcash.Transaction.Supported.ViewWireSpec
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedView view)
      { Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view with
        position := (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view).limit }) :
    Zcash.Validation.Historical.SupportedBlockProjection.TransactionField
      { rawSha256 := fun _ => Hash32.zero
        headerId := fun _ => Hash32.zero
        transactionId := Zcash.Transaction.Identity.PreV5.identify sha }
      view
      (Zcash.Validation.Historical.SupportedProjection.fields
        (Zcash.Transaction.Identity.PreV5.identify sha)
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
        view domain bounded) :=
  ⟨wire, ⟨domain, bounded, rfl⟩⟩

theorem v5_txid_eq_of_effectPayload (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (index : Nat) {left right : Zcash.Transaction.V5.View}
    (leftAdmission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields left))
    (rightAdmission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields right))
    (leftWire : Zcash.Transaction.V5.ViewWireSpec left.cursor left left.next)
    (rightWire : Zcash.Transaction.V5.ViewWireSpec right.cursor right right.next)
    (same : Zcash.Transaction.Digest.V5.Fields.effectPayload left =
      Zcash.Transaction.Digest.V5.Fields.effectPayload right) :
    (Zcash.Validation.Historical.V5ComputedProjection.computed blake index left leftAdmission).hash =
      (Zcash.Validation.Historical.V5ComputedProjection.computed blake index right rightAdmission).hash := by
  simp only [Zcash.Validation.Historical.V5ComputedProjection.computed,
    Zcash.Validation.Historical.V5ComputedProjection.assemble]
  rw [Zcash.Transaction.Identity.V5.digest_eq_of_effectPayload blake leftWire rightWire same]

theorem v6_txid_eq_of_effectPayload (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {left right : Zcash.Transaction.V6.View}
    (leftAdmission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields left))
    (rightAdmission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields right))
    (leftWire : Zcash.Transaction.V6.ViewWireSpec left.cursor left left.next)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec right.cursor right right.next)
    (same : Zcash.Transaction.Digest.V6.Fields.effectPayload left =
      Zcash.Transaction.Digest.V6.Fields.effectPayload right) :
    (Zcash.Validation.Historical.V6ComputedProjection.computed blake left leftAdmission).hash =
      (Zcash.Validation.Historical.V6ComputedProjection.computed blake right rightAdmission).hash := by
  simp only [Zcash.Validation.Historical.V6ComputedProjection.computed,
    Zcash.Validation.Historical.V6Projection.assembleDigests]
  rw [Zcash.Transaction.Digest.V6.Fields.txid_eq_of_effectPayload blake leftWire rightWire same]

end Zcash.Validation.Historical.MixedBlockProjection
