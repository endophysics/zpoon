import Zcash.Block.Supported.Proofs
import Zcash.Transaction.AuthorizationCommitment.V5.Proofs
import Zcash.Transaction.Identity.PreV5.Proofs
import Zcash.Transaction.Identity.V5.Properties
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Validation.Historical.MixedBlockProjectionRepresentationProofs
import Zcash.Validation.Historical.V5ComputedProjectionProofs
import Zcash.Validation.Historical.SupportedBlockProjectionProofs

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
      simp [planTransaction] at accepted


/-- The computed V1–V5 commitment path has no V6 digest role. The refusal is
made at the selected occurrence ordinal, before any digest work begins. -/
theorem planTransaction_rejects_v6 (index : Nat) (view : Zcash.Transaction.V6.View) :
    planTransaction index (.v6 view) = .error (.unsupportedV6 index) := rfl

theorem planTransactions_rejects_v6_after (index : Nat)
    (preceding : List Zcash.Transaction.Supported.View)
    (planned : List PlannedTransaction)
    (accepted : planTransactions index preceding = .ok planned)
    (view : Zcash.Transaction.V6.View) (remaining : List Zcash.Transaction.Supported.View) :
    planTransactions index (preceding ++ .v6 view :: remaining) =
      .error (.unsupportedV6 (index + preceding.length)) := by
  induction preceding generalizing index planned with
  | nil => simp [planTransactions, planTransaction, throw, throwThe, MonadExceptOf.throw]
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

/-- A complete block parse with a V6 occurrence is refused by the computed
V1–V5 plan at that actual occurrence after all earlier guards succeed. -/
theorem planExact_rejects_v6_after {cursor : Cursor} {block : Zcash.Block.Supported.View}
    {preceding remaining : List Zcash.Transaction.Supported.View} {planned : List PlannedTransaction}
    {view : Zcash.Transaction.V6.View}
    (decoded : Zcash.Block.Supported.decodeExact cursor = .ok block)
    (occurrence : block.transactions = preceding ++ .v6 view :: remaining)
    (prior : planTransactions 0 preceding = .ok planned) :
    planExact cursor = .error (.unsupportedV6 preceding.length) := by
  have rejected := planTransactions_rejects_v6_after 0 preceding planned prior view remaining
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

private def authorizationLeafAt (view : Zcash.Transaction.Supported.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Hash32 :=
  match view with
  | .v5 _ => transaction.authDigest.getD Hash32.zero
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
the identity and authorization construction and excludes the V5 fallback. -/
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

end Zcash.Validation.Historical.MixedBlockProjection
