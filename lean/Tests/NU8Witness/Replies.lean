module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
public import Tests.NU8Witness.Data

@[expose] public section
namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cbWire (b : Bool) : V5.ViewWireSpec (cb b).cursor (cb b) (cb b).next := by
  cases b <;> apply (V5.decodePrefix_view_iff _ _ _).mp <;> with_unfolding_all rfl

theorem spendWire : V5.ViewWireSpec spend.cursor spend spend.next := by
  apply (V5.decodePrefix_view_iff _ _ _).mp
  with_unfolding_all rfl

def cbExact (b : Bool) : V5.View := { cb b with cursor := { (cb b).cursor with limit := 1568 } }
def spendExact : V5.View := { spend with cursor := { spend.cursor with limit := 1644 } }

theorem cbExactWire (b : Bool) : OldWire (cbResolved b)
    ⟨.v5 (cbExact b), (Fees.LegacyBody.v5 (V5Projection.fields (cbExact b))).coinbase⟩ := by
  apply OldWire.v5
  · cases b <;> rfl
  · cases b <;> apply (V5.decodeExact_view_iff _ _).mp <;> with_unfolding_all rfl

theorem spendExactWire : OldWire spendResolved
    ⟨.v5 spendExact, (Fees.LegacyBody.v5 (V5Projection.fields spendExact)).coinbase⟩ := by
  apply OldWire.v5
  · rfl
  · apply (V5.decodeExact_view_iff _ _).mp
    with_unfolding_all rfl

theorem common (v : V5.View) (outputs : List Zcash.Validation.Historical.Output)
    (wire : V5.ViewWireSpec v.cursor v v.next)
    (valid : Zcash.Transaction.SignatureDigest.V5.ContextValid v
      (V5SignatureDigest.shieldedContext outputs)) :
    ∃ message, (ActionAuthorization.TxView.v5 v).CommonMessage
      Blake2b256.Model.hash outputs message := by
  obtain ⟨signature, result⟩ := Zcash.Transaction.SignatureDigest.V5.digest_complete Blake2b256.Model.hash valid
  exact ⟨signature.raw, (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff
    Blake2b256.Model.hash _ wire signature).mp result⟩

theorem baseOld (book : Book) :
    OldRowsSource ((retained book false).view (job book false)).request.parameters.epoch
      ((retained book false).view (job book false)).proposal.rows [] := by
  change OldRowsSource 0x42e13092 [cbResolved false] []
  exact .cons (.coinbase _ (cbExactWire false) rfl rfl rfl) .nil

def previousOutput : Zcash.Validation.Historical.Output := ⟨7, ByteArray.mk #[81]⟩

theorem cbCommon (b : Bool) : ∃ message,
    (ActionAuthorization.TxView.v5 (cb b)).CommonMessage Blake2b256.Model.hash [] message := by
  apply common _ _ (cbWire b)
  cases b <;> simp [Zcash.Transaction.SignatureDigest.V5.ContextValid,
    V5SignatureDigest.shieldedContext, V5SignatureDigest.signingContext,
    V5SignatureDigest.spentOutputs, Zcash.Transaction.SignatureDigest.V5.isCoinbase,
    cb, height, gen] <;> decide +kernel

theorem spendCommon : ∃ message,
    (ActionAuthorization.TxView.v5 spend).CommonMessage Blake2b256.Model.hash [previousOutput] message := by
  apply common _ _ spendWire
  simp [Zcash.Transaction.SignatureDigest.V5.ContextValid, V5SignatureDigest.shieldedContext,
    V5SignatureDigest.signingContext, V5SignatureDigest.spentOutputs, V5SignatureDigest.spentOutput,
    Zcash.Transaction.SignatureDigest.V5.isCoinbase, spend, previousOutput, donor,
    Zcash.Encoding.Fields.I64InRange, Zcash.Encoding.Fields.maxCompactSize64] <;> decide +kernel

theorem planned (book : Book) (b : Bool) :
    ∃ rows, ShieldedPreparation.PlannedRows ((retained book b).view (job book b)).request.parent.economics.cut 0
      ((retained book b).view (job book b)).block.view.transactions
      ((retained book b).view (job book b)).proposal.rows
      ((retained book b).view (job book b)).proposal.signatures rows ∧
      MixedShielded.jobs ⟨(retained book b).view (job book b), rows⟩ = [] := by
  obtain ⟨cm, hc⟩ := cbCommon b
  obtain ⟨sm, hs⟩ := spendCommon
  cases b
  · refine ⟨[.old ⟨0, cbResolved false, .v5 (cb false), [], cm, MixedShielded.pools (.v5 (cb false))⟩], ?_, ?_⟩
    · change ShieldedPreparation.PlannedRows _ 0 [.old (.v5 (cb false))] [cbResolved false] [none] _
      exact .cons (.old5 _ _ _ _ rfl rfl rfl .nil (cbWire false) hc) .nil
    · rfl
  · refine ⟨[.old ⟨0, cbResolved true, .v5 (cb true), [], cm, MixedShielded.pools (.v5 (cb true))⟩,
       .old ⟨1, spendResolved, .v5 spend, [previousOutput], sm, MixedShielded.pools (.v5 spend)⟩], ?_, ?_⟩
    · change ShieldedPreparation.PlannedRows _ 0 [.old (.v5 (cb true)), .old (.v5 spend)]
        [cbResolved true, spendResolved] [none, none] _
      exact .cons (.old5 _ _ _ _ rfl rfl rfl .nil (cbWire true) hc)
        (.cons (.old5 _ _ _ _ rfl rfl rfl (.cons rfl .nil) spendWire hs) .nil)
    · rfl

theorem quiet (book : Book) (b : Bool) {m : Meaning} {build : Authorization.PQ.Build}
    (refinement : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha) :
    SourceReplies.Quiet m (job book b) (retained book b) build := by
  constructor
  · exact planned book b
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · change ∀ pair ∈ (proposal b).rows.zip (proposal b).signatures, PQRowValid pair.1 pair.2
    cases b <;> simp [proposal, resolved, PQRowValid, cbResolved, spendResolved]
  · cases b <;> rfl
  · change ∀ item ∈ (((flight b).transactions.zip (proposal b).rows).zipIdx),
      ResourceRow (cursor b) item.2 item.1.1 item.1.2
    cases b
    · intro item member
      change item ∈ [((.old (.v5 (V5Projection.fields (cb false))), cbResolved false), 0)] at member
      simp only [List.mem_singleton] at member
      subst item
      constructor <;> try rfl
      all_goals try (decide +kernel)
      all_goals simp [cbResolved, RowFormat]
    · intro item member
      change item ∈ [((.old (.v5 (V5Projection.fields (cb true))), cbResolved true), 0),
        ((.old (.v5 (V5Projection.fields spend)), spendResolved), 1)] at member
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | impossible
      · constructor <;> try rfl
        all_goals try (decide +kernel)
        all_goals simp [cbResolved, RowFormat]
      · constructor <;> try rfl
        all_goals try (decide +kernel)
        all_goals try exact True.intro
        intro c member
        have h : c ∈ [donor] := List.mem_of_mem_take member
        simp only [List.mem_singleton] at h
        subst c
        exact ⟨_, rfl⟩
      · cases impossible
  · change (cursor b).Valid
    cases b <;> decide +kernel
  · change Policy.staticLegacy (flight b).transactions +
      ((proposal b).rows.map Policy.p2shRow).sum ≤ 20000
    cases b <;> decide +kernel
  · exact refinement

theorem base (book : Book) {m : Meaning} {build : Authorization.PQ.Build}
    (refinement : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha) :
    SourceReplies.Base m (job book false) (retained book false) build :=
  ⟨quiet book false refinement, baseOld book⟩

theorem active (book : Book) {m : Meaning} {build : Authorization.PQ.Build}
    (refinement : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha) :
    SourceReplies.Active m (job book true) (retained book true) build := by
  refine ⟨quiet book true refinement, ?_⟩
  change ∃ before after row d previous jobs,
    [cbResolved true, spendResolved] = before ++ row :: after ∧
    OldRowsSource 0x42e13092 before [] ∧ OldRowsSource 0x42e13092 after [] ∧
    OldWire row d ∧ d.tx.branch = 0x42e13092 ∧ d.coinbase = false ∧
    MixedShielded.LegacyPrevious row.spent previous ∧
    OldScript.Paired row.frame.request.ordinal d.tx previous 0 d.tx.supported.inputs row.spent previous jobs ∧
    jobs ≠ [] ∧ ∀ j ∈ jobs, j.wire.scriptSig.extract j.tx.bytes = ByteArray.empty ∧
      j.coin.scriptPubKey = ByteArray.mk #[81]
  refine ⟨[cbResolved true], [], spendResolved, _, [previousOutput],
    [⟨1, .v5 spendExact, [previousOutput], 0, ⟨donor.point, ⟨1626,1626⟩, 0xffffffff⟩, previousOutput⟩], rfl,
    .cons (.coinbase _ (cbExactWire true) rfl rfl rfl) .nil, .nil,
    spendExactWire, rfl, rfl, .cons rfl .nil, ?_, ?_, ?_⟩
  · exact SourceReplies.oldSinglePair rfl
  · simp
  · intro j member
    simp only [List.mem_singleton] at member
    subst j
    exact ⟨rfl, rfl⟩

end Tests.NU8Witness
