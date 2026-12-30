module

public import Zcash.Primitives.Ironwood.Input
public import Zcash.Chain.Historical.ActionCompositionProofs

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Bundle CircuitRevision)
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance
open Zcash.Accounting.PoolEffects

/-- The selected plan already owns the ordered canonical application inputs;
only the aggregate proof span is materialized. Neither signature is a circuit input. -/
def input (source : Occurrence) (plan : Plan) : Input :=
  ⟨source.revision, plan.actions.map ActionUse.inputs, source.proofBytes⟩

@[simp] theorem input_instances (source : Occurrence) (plan : Plan) :
    (input source plan).actions.map PublicInputs.instanceValues = plan.instances :=
  List.map_map ..

/-- An accepted V5/V6 use in the post-NU6.3 policy domain. The certificate is
indexed by the original occurrence and plan, not just by their proof arguments. -/
structure SelectedUse (group : GroupOps) (decoder : PointDecoder) (hash : Blake2b256.Interpretation)
    (algorithms : Algorithms) (source : Occurrence) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (raw : ByteArray) (receipts : List Receipt) (plan : Plan) : Prop where
  accepted : AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan
  policy : source.pool.revision prepared.era = some .postNu63

variable {group : GroupOps} {decoder : PointDecoder} {hash : Blake2b256.Interpretation}
  {algorithms : Algorithms} {source : Occurrence} {prepared : Prepared}
  {projection : MixedBlockProjection.Projection} {raw : ByteArray} {receipts : List Receipt} {plan : Plan}

namespace SelectedUse

variable (selected : SelectedUse group decoder hash algorithms source prepared projection raw receipts plan)
include selected

theorem revision : (input source plan).revision = .postNu63 :=
  Option.some.inj (selected.accepted.original.selected.revision.symm.trans selected.policy)

theorem count : (input source plan).actions.length = source.component.actions.length :=
  (List.length_map _).trans selected.accepted.inputs.actionCount

/-- The key revision follows the deployment policy, never the V5/V6 selector. -/
theorem policyEra : prepared.era = .nu6_3 ∨ prepared.era = .nu7 := by
  have policy := selected.policy
  cases pool : source.pool <;> cases era : prepared.era <;>
    simp_all [Pool.revision, Era.orchardCircuit, Era.hasIronwood]

end SelectedUse

private theorem frontOrchard {begin end_ : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.FrontWireSpec begin view end_) :
    ∃ start, Zcash.Pools.Orchard.WireV5.ViewWireSpec start view.orchard end_ ∧
      view.span.start ≤ start.position := by
  obtain ⟨_, start, _, afterEnvelope, envelope, body⟩ := wire
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  rw [start]
  exact ⟨afterSapling, orchard, calc
    begin.position ≤ afterEnvelope.position := envelope.advances.position_le
    _ ≤ afterBranch.position := (Zcash.Transaction.V5.wordConsumes branch).advances.position_le
    _ ≤ afterLock.position := (Zcash.Transaction.V5.wordConsumes lock).advances.position_le
    _ ≤ afterExpiry.position := (Zcash.Transaction.V5.wordConsumes expiry).advances.position_le
    _ ≤ afterInputs.position := (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).position_le
    _ ≤ afterOutputs.position := (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).position_le
    _ ≤ afterSapling.position := sapling.advances.position_le⟩

private theorem regionFrame {transaction : TxView} {pool : Pool}
    {component : Zcash.Pools.Orchard.WireV5.View} (wire : transaction.Wire)
    (region : transaction.region pool = some component) :
    ∃ begin end_, Zcash.Pools.Orchard.WireV5.ViewWireSpec begin component end_ ∧
      end_.bytes = transaction.bytes ∧ transaction.span.start ≤ begin.position ∧
      end_.position ≤ transaction.span.stop := by
  cases transaction with
  | v5 view =>
    cases pool with
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨cursor, start, stop, afterEnvelope, envelope, _, body⟩ := wire
      have front : Zcash.Transaction.V5.FrontWireSpec view.cursor view view.next :=
        ⟨cursor, start, stop, afterEnvelope, envelope, body⟩
      obtain ⟨_, orchard, lower⟩ := frontOrchard front
      exact ⟨_, _, orchard, rfl, lower, Nat.le_of_eq stop.symm⟩
    | ironwood => simp [TxView.region] at region
  | v6 view =>
    obtain ⟨_, start, middle, front, _, ironwood, stop⟩ := wire
    cases pool with
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨_, orchard, lower⟩ := frontOrchard front
      exact ⟨_, middle, orchard, front.advances.2.1, lower,
        Nat.le_trans ironwood.advances.position_le (Nat.le_of_eq stop.symm)⟩
    | ironwood =>
      change some view.ironwood = some component at region
      obtain rfl := Option.some.inj region
      exact ⟨middle, _, ironwood, rfl, start.symm ▸ front.advances.position_le, Nat.le_of_eq stop.symm⟩

private theorem originalTail (original : source.Original prepared projection raw) :
    ∃ begin end_, Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
      source.component.actions.length begin source.tail end_ ∧ begin.bytes = raw ∧
      source.transaction.span.start ≤ begin.position ∧ end_.position ≤ source.transaction.span.stop := by
  obtain ⟨_, end_, region, ending, lower, upper⟩ := regionFrame original.wire original.selected.region
  obtain ⟨_, _, begin, actionsWire, tail⟩ := region
  have beforeTail := (actionsWire.advances Zcash.Pools.Orchard.WireV5.Action.elementMinimum).position_le
  have present := original.selected.tail
  cases actions : source.component.actions with
  | nil => exact (Nat.not_lt_zero _ (actions ▸ original.selected.size.1)).elim
  | cons first rest =>
      have tailWire : Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
          (first :: rest).length begin source.tail end_ := by
        simpa [actions, present] using tail
      exact ⟨begin, end_, tailWire, tailWire.advances.2.1.symm.trans (ending.trans original.bytes),
        Nat.le_trans lower beforeTail, upper⟩

theorem proofInTransaction (original : source.Original prepared projection raw) :
    source.tail.proof.Within source.transaction.span := by
  obtain ⟨_, _, tail, _, lower, upper⟩ := originalTail original
  obtain ⟨proofStart, proofEnd⟩ := tail.proof_extent
  exact ⟨Nat.le_trans lower proofStart, Nat.le_trans proofEnd upper⟩

/-- The independent canonical CompactSize framing and opaque proof read both
refer to the original backing buffer. The read stops at the original payload
end, before any spend or binding signature. -/
theorem proofFrame (original : source.Original prepared projection raw) :
    ∃ countStart proofStart proofEnd,
      CompactSize64Spec countStart source.tail.proof.length proofStart ∧
      source.tail.proofLengthSpan.start = countStart.position ∧
      source.tail.proofLengthSpan.stop = proofStart.position ∧
      BytesSpec source.tail.proof.length proofStart source.tail.proof proofEnd ∧
      proofStart.bytes = raw := by
  obtain ⟨_, _, tail, bytes, _, _⟩ := originalTail original
  obtain ⟨_, _, _, _, countStart, proofStart, proofEnd, _, flags, _, _, balance, _, _, anchor, _, _,
    countWire, countAt, countStop, payload, _, _⟩ := tail
  obtain ⟨_, flagsWire, _⟩ := flags
  obtain ⟨_, anchorWire, _⟩ := anchor
  have beforeProof := Cursor.Consumes.trans (Cursor.Consumes.trans
    (Cursor.Consumes.trans flagsWire.1 balance.1) anchorWire.1) countWire.consumes
  exact ⟨countStart, proofStart, proofEnd, countWire, countAt, countStop, payload, beforeProof.bytes_eq.trans bytes⟩

theorem proofReadback (original : source.Original prepared projection raw) :
    (input source plan).proof = source.tail.proof.extract raw ∧
    source.tail.proof.ValidFor raw ∧ (input source plan).proof.size = source.tail.proof.length := by
  obtain ⟨_, _, _, _, _, _, payload, bytes⟩ := proofFrame original
  have exactBytes : (input source plan).proof = source.tail.proof.extract raw :=
    congrArg source.tail.proof.extract original.bytes
  have bounded := bytes ▸ bytesSpec_span_valid payload
  exact ⟨exactBytes, bounded, exactBytes.symm ▸ Span.extract_size bounded⟩

namespace SelectedUse

variable (selected : SelectedUse group decoder hash algorithms source prepared projection raw receipts plan)
include selected

theorem supported : Supported (input source plan) := by
  refine ⟨selected.revision, ?_, ?_, ?_⟩
  · rw [selected.count]
    exact selected.accepted.original.selected.size
  · rw [selected.count, (proofReadback (plan := plan) selected.accepted.original).2.2]
    exact selected.accepted.original.selected.proofSize (by rw [show source.revision = .postNu63 from selected.revision]; decide)
  · intro i member
    change i ∈ plan.actions.map ActionUse.inputs at member
    obtain ⟨use, atPlan, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, atUse⟩ := List.getElem?_of_mem atPlan
    obtain ⟨_, _, _, _, row, _⟩ := selected.accepted.inputs.actionAt atUse
    have restriction := row.crossAddress
    have sourceRevision : source.revision = .postNu63 := selected.revision
    rw [sourceRevision] at restriction
    cases pool : source.pool <;> simp [PublicInputs.CircuitDomain, restriction, pool, Pool.crossAddress]

/-- A plan occurrence reads back its physical Action and authorization at the
same ordinal. This theorem does not deduplicate equal ten-field columns. -/
theorem rowAt {index : Nat} {use : ActionUse} (atUse : plan.actions[index]? = some use) :
    ∃ action signature row,
      source.component.actions[index]? = some action ∧ source.tail.actionSigs[index]? = some signature ∧
      (input source plan).actions[index]? = some use.inputs ∧
      SourceAction plan.anchor source.tail.flags
        (source.pool.crossAddress .postNu63 source.tail.flags) action signature use ∧
      ((input source plan).actions.map PublicInputs.instanceValues)[index]? = some row ∧
      SourceInstance use.inputs row ∧ row.length = 10 ∧
      algorithms.spendSignature use.inputs.rk plan.message (signature.extract raw) := by
  obtain ⟨action, signature, row, atAction, atSignature, exactRow, atRow, instanceRow, arity⟩ :=
    selected.accepted.inputs.instanceAt atUse
  have sourceRevision : source.revision = .postNu63 := selected.revision
  have spend := selected.accepted.verifies.spends use (List.mem_of_getElem? atUse)
  refine ⟨action, signature, row, atAction, atSignature, ?_, ?_, ?_, instanceRow, ?_, ?_⟩
  · simp [input, atUse]
  · simpa only [sourceRevision] using exactRow
  · simpa only [input_instances] using atRow
  · simpa only [sourceRevision, instanceArity] using arity
  · simpa only [exactRow.signatureAt, selected.accepted.original.bytes] using spend

/-- Every original Action index also has a verifier row: there is no truncating
zip or independent caller-provided inventory. -/
theorem useAt {index : Nat} {action : ActionView}
    (atAction : source.component.actions[index]? = some action) :
    ∃ use, plan.actions[index]? = some use ∧ use.action = action := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atAction
  have atPlan : index < plan.actions.length := selected.accepted.inputs.actionCount.symm ▸ bound
  have atUse := List.getElem?_eq_getElem atPlan
  obtain ⟨action', _, atAction', _, row, _⟩ := selected.accepted.inputs.actionAt atUse
  exact ⟨_, atUse, row.actionAt.trans (Option.some.inj (atAction'.symm.trans atAction))⟩

/-- Both signature roles retain the common digest from the original previous
outputs; the binding key uses exactly this pool's signed fold. -/
theorem bindingSignature :
    source.transaction.CommonMessage hash source.job.previousOutputs plan.message ∧
    plan.bindingKey = group.bindingKey plan.commitments source.tail.balance ∧
    algorithms.bindingSignature plan.bindingKey plan.message (source.tail.bindingSig.extract raw) := by
  refine ⟨selected.accepted.inputs.message, selected.accepted.inputs.bindingKey, ?_⟩
  simpa only [Occurrence.bindingSignature, selected.accepted.original.bytes] using selected.accepted.verifies.binding

end SelectedUse

/-- Distinct transaction ordinals or pools are different native job owners,
even if their proof bytes and mathematical instance lists are equal. -/
theorem distinctOwners {other : Occurrence} {otherPrepared : Prepared}
    (first : source.Selected prepared) (second : other.Selected otherPrepared)
    (distinct : source.job.txIndex ≠ other.job.txIndex ∨ source.pool ≠ other.pool) :
    source.job ≠ other.job := by
  intro same
  rcases distinct with ordinal | pool
  · exact ordinal (congrArg Job.txIndex same)
  · have kind : source.pool.jobKind = other.pool.jobKind :=
      first.kind.symm.trans ((congrArg Job.kind same).trans second.kind)
    cases left : source.pool <;> cases right : other.pool <;> simp_all [Pool.jobKind]

private theorem orderedSpans {n : Nat} {first last : Cursor} {spans : List Span}
    (wire : Steps (BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes) n first spans last)
    {i j : Nat} {left right : Span} (indices : i < j)
    (atLeft : spans[i]? = some left) (atRight : spans[j]? = some right) : left.stop ≤ right.start := by
  induction wire generalizing i j with
  | nil => simp at atLeft
  | cons here later ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at atRight
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atLeft
        subst left
        obtain ⟨_, _, rightWire, _, _, lower, _⟩ := later.at_index
          (fun wire => wire.1.advances) atRight
        simpa only [here.2.2, rightWire.2.1] using lower
      | succ i => exact ih (i := i) (j := j) (by omega) (by simpa using atLeft) atRight

/-- Distinct indexed spend signatures have disjoint physical spans, even
when their key, digest or complete bytes happen to match. -/
theorem signatureOrder (original : source.Original prepared projection raw) {i j : Nat} {left right : Span}
    (indices : i < j) (atLeft : source.tail.actionSigs[i]? = some left)
    (atRight : source.tail.actionSigs[j]? = some right) : left.stop ≤ right.start := by
  obtain ⟨_, _, tail⟩ := original.tail_wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sigs, _⟩ := tail
  exact orderedSpans sigs indices atLeft atRight

theorem signatureSpan (original : source.Original prepared projection raw) {index : Nat} {signature : Span}
    (atSignature : source.tail.actionSigs[index]? = some signature) :
    signature.ValidFor raw ∧ (signature.extract raw).size = Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes := by
  obtain ⟨_, _, tail, bytes, _, _⟩ := originalTail original
  obtain ⟨_, _, wire, same, _, _, _⟩ := tail.actionSig_at_index atSignature
  have bounded := (same.trans bytes) ▸ bytesSpec_span_valid wire
  exact ⟨bounded, (Span.extract_size bounded).trans (bytesSpec_length wire)⟩

/-- Each indexed signature follows the proof and precedes the independently
framed binding signature in the original tail. -/
theorem signatureBetween {index : Nat} {signature : Span} (original : source.Original prepared projection raw)
    (atSignature : source.tail.actionSigs[index]? = some signature) :
    source.tail.proof.stop ≤ signature.start ∧ signature.stop ≤ source.tail.bindingSig.start := by
  obtain ⟨_, _, tail⟩ := original.tail_wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, proof, sigs, binding⟩ := tail
  obtain ⟨_, _, wire, _, _, lower, upper⟩ := sigs.at_index (fun wire => wire.1.advances) atSignature
  exact ⟨proof.2.2.symm ▸ wire.2.1.symm ▸ lower, wire.2.2.symm ▸ binding.2.1.symm ▸ upper⟩

/-- Select the original accepted use in the maintained mixed-block route.
The parent, complete block view, transaction ordinal, transaction interval,
previous outputs, pool and receipt are all inherited from that route. -/
theorem selectedOfMixedStep {sha : Sha256.Interpretation} {native : HistoricalPrimitives}
    {before : State} {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted}
    {tx : Transaction} {pool : Pool} {bundle : Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (policy : pool.revision result.prepared.era = some .postNu63) :
    ∃ source plan, source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      SelectedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan := by
  obtain ⟨source, plan, exactPool, exactIndex, balance, within, accepted⟩ :=
    observed.actionAuthorization parent provider adapter atTx present
  exact ⟨source, plan, exactPool, exactIndex, balance, within, ⟨accepted, exactPool.symm ▸ policy⟩⟩

/-- The selected revision is the revision at the next height of the actual
accepted parent, without reading a revision from the proof or transaction. -/
theorem SelectedUse.parentPolicy {sha : Sha256.Interpretation} {before : State} {receivedAt : Nat}
    {result : MixedBlockValidation.Accepted}
    (selected : SelectedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan)
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result) :
    (sourceEraAt before.profile.consensus (before.height + 1)).bind source.pool.revision = some .postNu63 := by
  rw [composition.accepted.admission.eraSelected]
  exact selected.policy

/-- Only the obligations independent of Action extraction are left here.
Association is for the concrete successful ordered inventory, not any list
which happens to open the commitments. -/
structure ResidualConditions (group : GroupOps) (algorithms : Algorithms) (source : Occurrence)
    (plan : Plan) {Transcript : Type} (transcript : Transcript) (witnesses : List AuxiliaryInputs) where
  bindingReturned : ZeroOpening group plan.bindingKey → Prop
  paired : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop
  binding : algorithms.bindingSignature plan.bindingKey plan.message source.bindingSignature →
    ∃ zero, bindingReturned zero
  associate : ∀ zero, bindingReturned zero →
    paired transcript plan.bindingKey (Hash32.ofWireBytes32 plan.message.val plan.message.property)
      (residualOpening witnesses source.tail.balance) zero.opening
  commitmentSecurity : TranscriptNoEquivocation group paired transcript plan.bindingKey
    (Hash32.ofWireBytes32 plan.message.val plan.message.property)

variable {primitives : Primitives} {Transcript : Type} {transcript : Transcript} {witnesses : List AuxiliaryInputs}

/-- A successful ordered extraction and the original binding signature imply
the net of this very list, independently of how the aggregate was checked. -/
theorem inventoryBalance (original : source.Original prepared projection raw)
    (inputs : SourcePlanFields group source plan)
    (binding : algorithms.bindingSignature plan.bindingKey plan.message source.bindingSignature)
    (laws : GroupLaws group)
    (ordered : OrderedActions (ActionRelation group primitives .postNu63) (input source plan).actions witnesses)
    (residuals : ResidualConditions group algorithms source plan transcript witnesses) :
    source.tail.balance = totalNet witnesses := by
  obtain ⟨zero, returned⟩ := residuals.binding binding
  have openings : BundleOpenings group plan.commitments witnesses := by
    simpa [input, Plan.commitments, List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  have count : plan.commitments.length < 2 ^ 16 := by
    simpa only [Plan.commitments, List.length_map, inputs.rows.lengths.1] using original.selected.size.2
  let message := Hash32.ofWireBytes32 plan.message.val plan.message.property
  have reduce (key : Point) (derived : key = group.bindingKey plan.commitments source.tail.balance)
      (opening : ZeroOpening group key)
      (pair : residuals.paired transcript key message (residualOpening witnesses source.tail.balance) opening.opening)
      (secure : TranscriptNoEquivocation group residuals.paired transcript key message) :
      source.tail.balance = totalNet witnesses := by
    subst key
    exact conditionalBalance laws openings source.tail.balance count original.signed_and_signatures.1 opening pair secure
  exact reduce plan.bindingKey inputs.bindingKey zero
    (residuals.associate zero returned) residuals.commitmentSecurity

namespace SelectedUse

variable (selected : SelectedUse group decoder hash algorithms source prepared projection raw receipts plan)
include selected

/-- Instantiate the existing extraction interface after the proof theorem's
successful branch. Its `actionProof` is discharged by this very inventory. -/
def finiteExtraction (bases : primitives.ProtocolBases group)
    (ordered : OrderedActions (ActionRelation group primitives .postNu63) (input source plan).actions witnesses)
    (residuals : ResidualConditions group algorithms source plan transcript witnesses) :
    FiniteExtraction group primitives algorithms source plan transcript where
  protocolBases := bases
  actionReturned := (· = witnesses)
  bindingReturned := residuals.bindingReturned
  paired := residuals.paired
  supported := (show source.revision = .postNu63 from selected.revision).symm ▸ KnowledgeRevision.postNu63
  actionProof := fun _ => ⟨witnesses, rfl,
    (show source.revision = .postNu63 from selected.revision).symm ▸ ordered⟩
  bindingSignature := residuals.binding
  associate := fun _ zero atWs returned => atWs.symm ▸ residuals.associate zero returned
  commitmentSecurity := residuals.commitmentSecurity

theorem hiddenBalance (laws : GroupLaws group) (bases : primitives.ProtocolBases group)
    (ordered : OrderedActions (ActionRelation group primitives .postNu63) (input source plan).actions witnesses)
    (residuals : ResidualConditions group algorithms source plan transcript witnesses) :
    ∃ ws, OrderedActions (ActionRelation group primitives source.revision)
      (plan.actions.map ActionUse.inputs) ws ∧ source.tail.balance = totalNet ws :=
  selected.accepted.hiddenBalance laws (selected.finiteExtraction bases ordered residuals)

/-- The existing finite-transcript balance consumer, specialized so its
conclusion is about the same list (not an existentially reselected list). -/
theorem inventoryBalance (laws : GroupLaws group)
    (ordered : OrderedActions (ActionRelation group primitives .postNu63) (input source plan).actions witnesses)
    (residuals : ResidualConditions group algorithms source plan transcript witnesses) :
    source.tail.balance = totalNet witnesses :=
  Ironwood.inventoryBalance selected.accepted.original selected.accepted.inputs.toSourcePlanFields
    selected.accepted.verifies.binding laws ordered residuals
 
omit selected in
/-- Read one extracted Action at the original ordinal, never by row equality. -/
theorem witnessAt (ordered : OrderedActions (ActionRelation group primitives .postNu63)
      (input source plan).actions witnesses) {index : Nat} {use : ActionUse}
    (atUse : plan.actions[index]? = some use) :
    ∃ witness, witnesses[index]? = some witness ∧ ActionRelation group primitives .postNu63 use.inputs witness :=
  ordered_action_at ordered atUse

end SelectedUse

def balanceAtPool (pool : Pool) (state : State) : Int :=
  match pool with
  | .orchard => state.orchard.valueBalance
  | .ironwood => state.ironwood.valueBalance

def transactionBalance (pool : Pool) (tx : Transaction) : Int :=
  Zcash.Pools.Orchard.Historical.balance (pool.projected tx)

/-- Substitute one private net at its original ordinal in the installed
public balance, leaving the ordered prefix and suffix untouched. -/
theorem installedNet {before after : State} {block : Block} {prepared : Prepared}
    {pool : Pool} {index : Nat} {tx : Transaction} {net : Int}
    (fold : SourcePreparedFold before block prepared)
    (orchardBalance : after.orchard.valueBalance = before.orchard.valueBalance + prepared.orchardDelta)
    (ironwoodBalance : after.ironwood.valueBalance = before.ironwood.valueBalance + prepared.ironwoodDelta)
    (atTx : block.transactions[index]? = some tx)
    (publicBalance : transactionBalance pool tx = net) :
    balanceAtPool pool after = balanceAtPool pool before -
      ((block.transactions.take index).map (transactionBalance pool)).sum - net -
      ((block.transactions.drop (index + 1)).map (transactionBalance pool)).sum := by
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp atTx
  have split := List.take_append_drop index block.transactions
  rw [List.drop_eq_getElem_cons bound, atIndex] at split
  obtain ⟨orchard, ironwood⟩ := prepared_modern_deltas fold
  have installed : balanceAtPool pool after =
      balanceAtPool pool before - (block.transactions.map (transactionBalance pool)).sum := by
    cases pool with
    | orchard =>
        rw [balanceAtPool, balanceAtPool, orchardBalance, orchard]
        exact Int.sub_eq_add_neg.symm
    | ironwood =>
        rw [balanceAtPool, balanceAtPool, ironwoodBalance, ironwood]
        exact Int.sub_eq_add_neg.symm
  rw [← split, List.map_append, List.map_cons, List.sum_append, List.sum_cons, publicBalance] at installed
  omega

/-- Install the selected source's exact witness net in the actual accepted
block's pool delta. All other transactions keep their source public values;
this requires no witness or proof theorem for any other occurrence. -/
theorem SelectedUse.installedContribution {sha : Sha256.Interpretation} {primitives : Primitives}
    {Transcript : Type} {transcript : Transcript} {witnesses : List AuxiliaryInputs}
    {before : State} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (selected : SelectedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan)
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (laws : GroupLaws group)
    (ordered : OrderedActions (ActionRelation group primitives .postNu63) (input source plan).actions witnesses)
    (residuals : ResidualConditions group algorithms source plan transcript witnesses) :
    let txs := result.commitments.projection.block.transactions
    let index := source.job.txIndex
    let balance := transactionBalance source.pool
    AcceptedHistory result.after ∧
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    (∃ tx, txs[index]? = some tx ∧ PoolNet group primitives source.pool tx (totalNet witnesses) ∧
      (source.pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet witnesses) ∧
    balanceAtPool source.pool result.after = balanceAtPool source.pool before -
      ((txs.take index).map balance).sum - totalNet witnesses - ((txs.drop (index + 1)).map balance).sum := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  obtain ⟨tx, bundle, atTx, present, serialized, _, _⟩ := selected.accepted.original.projected
  have exactTx : result.commitments.projection.block.transactions[source.job.txIndex]? = some tx := by
    rw [selected.accepted.original.block]
    exact atTx
  have exactBalance := selected.inventoryBalance laws ordered residuals
  have revision : source.revision = .postNu63 := selected.revision
  have net := PoolNet.present present rfl serialized (revision.symm ▸ ordered) exactBalance
  refine ⟨?_, composition, ledger, ⟨tx, exactTx, net, net.publicDelta PoolEffects.sourceContributions_sound⟩, ?_⟩
  · obtain ⟨_, prepared, finalized⟩ := observed.source
    exact .step _ _ _ _ _ _ parent prepared (CheckedHistory.finalize_refines finalized)
  · exact installedNet composition.composition.ordered.source composition.composition.installed.orchard
      composition.composition.installed.ironwood exactTx net.publicBalance

end Zcash.Validation.Historical.Ironwood
