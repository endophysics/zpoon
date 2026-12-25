module

public import Zcash.Primitives.RedPallas
public import Zcash.Validation.Historical.Pallas
import Zcash.Transaction.V5.LayoutProofs

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.Historical (CircuitRevision)
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Primitives.RedPallas (Role Valid verify verify_iff)
open Zcash.Validation.Historical.ActionAuthorization

inductive Failure where
  | spend (ordinal : Nat)
  | binding
  deriving Repr, DecidableEq

def Failure.role : Failure → Role
  | .spend _ => .spendAuth
  | .binding => .binding

/-- The order and site of the first invalid signature are retained. The
executable traversal does not allocate a separate signature inventory. -/
private def verifySpends (message : ByteArray) : List Pallas.ActionCall → Except Failure Unit
  | [] => .ok ()
  | action :: actions =>
    if verify .spendAuth action.rk.toWireBytes message action.signature then
      verifySpends message actions
    else
      .error (.spend action.ordinal)

/-- This low-level check authenticates only the supplied bytes. Authorization
of an original bundle uses the readback of its selected, checked source plan. -/
@[no_expose]
def verifyInputs (inputs : Pallas.SdkInputs) : Except Failure Unit := do
  verifySpends inputs.sighash.val inputs.actions
  if verify .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature then
    .ok ()
  else
    .error .binding

private theorem verifySpends_iff (message : ByteArray) (actions : List Pallas.ActionCall) :
    verifySpends message actions = .ok () ↔
      ∀ action ∈ actions, Valid .spendAuth action.rk.toWireBytes message action.signature := by
  induction actions with
  | nil => simp [verifySpends]
  | cons action actions ih =>
    by_cases valid : verify .spendAuth action.rk.toWireBytes message action.signature = true
    · have accepted := (verify_iff _ _ _ _).mp valid
      simp [verifySpends, valid, accepted, ih]
    · have rejected := mt (verify_iff _ _ _ _).mpr valid
      simp [verifySpends, valid, rejected]

theorem verifyInputs_iff (inputs : Pallas.SdkInputs) : verifyInputs inputs = .ok () ↔
    (∀ action ∈ inputs.actions,
      Valid .spendAuth action.rk.toWireBytes inputs.sighash.val action.signature) ∧
    Valid .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature := by
  rw [← verifySpends_iff, ← verify_iff]
  cases eq : verifySpends inputs.sighash.val inputs.actions with
  | error failure => simp [verifyInputs, eq, bind, Except.bind]
  | ok value =>
    cases value
    cases sig : verify .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature <;>
      simp [verifyInputs, eq, sig, bind, Except.bind]

abbrev Aggregate := CircuitRevision → List (List Hash32) → ByteArray → Prop

/-- Only the encoded aggregate-proof predicate remains a parameter. -/
def algorithms (proof : Aggregate) : Algorithms where
  aggregateProof revision rows bytes := proof revision (rows.map (·.map encodeBase)) bytes
  spendSignature key digest signature := Valid .spendAuth key.representation.toWireBytes digest.val signature
  bindingSignature key digest signature := Valid .binding key.representation.toWireBytes digest.val signature

private theorem readbackCallAt {source : Occurrence} {plan : Plan} {index : Nat} {call : Pallas.ActionCall}
    (selected : (Pallas.readback source plan).actions[index]? = some call) :
    ∃ use, plan.actions[index]? = some use ∧
      call = Pallas.ActionCall.ofUse source.transaction.bytes use index := by
  cases atUse : plan.actions[index]? with
  | none => simp [Pallas.readback, List.getElem?_zipIdx, atUse] at selected
  | some use => exact ⟨use, rfl, Option.some.inj (selected.symm.trans (Pallas.readbackAt atUse))⟩

private theorem instances_readback (source : Occurrence) (plan : Plan) :
    (Pallas.readback source plan).instances = plan.instances.map (·.map encodeBase) := by
  apply List.ext_getElem?
  intro index
  simp only [Pallas.SdkInputs.instances, Pallas.readback, Pallas.ActionCall.ofUse, Plan.instances,
    List.getElem?_map, List.getElem?_zipIdx]
  cases plan.actions[index]? <;> rfl

/-- Exact correspondence in both directions, with the original revision,
encoded instances and proof bytes left visible at the aggregate boundary. -/
theorem verified_iff {proof : Aggregate} {source : Occurrence} {plan : Plan} :
    Verification (algorithms proof) source plan ↔
      verifyInputs (Pallas.readback source plan) = .ok () ∧
      proof source.revision (Pallas.readback source plan).instances source.proofBytes := by
  rw [verifyInputs_iff, instances_readback]
  constructor
  · intro facts
    refine ⟨⟨?_, facts.binding⟩, facts.aggregate⟩
    intro call member
    obtain ⟨index, atCall⟩ := List.getElem?_of_mem member
    obtain ⟨use, atUse, rfl⟩ := readbackCallAt atCall
    exact facts.spends use (List.mem_of_getElem? atUse)
  · rintro ⟨⟨spends, binding⟩, aggregate⟩
    refine ⟨aggregate, ?_, binding⟩
    intro use member
    obtain ⟨index, atUse⟩ := List.getElem?_of_mem member
    let call := Pallas.ActionCall.ofUse source.transaction.bytes use index
    have atCall : (Pallas.readback source plan).actions[index]? = some call := Pallas.readbackAt atUse
    exact spends call (List.mem_of_getElem? atCall)

theorem verified {proof : Aggregate} {source : Occurrence} {plan : Plan}
    (localOk : verifyInputs (Pallas.readback source plan) = .ok ())
    (aggregate : proof source.revision (Pallas.readback source plan).instances source.proofBytes) :
    Verification (algorithms proof) source plan :=
  verified_iff.mpr ⟨localOk, aggregate⟩

/-- One role and its exact bytes. The message is the same readback digest for
all calls, so it need not be duplicated in the inventory. -/
structure SignatureUse where
  site : Failure
  key : Hash32
  signature : ByteArray

private def spendUse (call : Pallas.ActionCall) : SignatureUse :=
  ⟨.spend call.ordinal, call.rk, call.signature⟩

private def bindingUse (inputs : Pallas.SdkInputs) : SignatureUse :=
  ⟨.binding, inputs.bindingKey, inputs.bindingSignature⟩

/-- An inspectable inventory, with an Action use for every source ordinal,
then exactly one binding use for this present component. -/
@[no_expose]
def signatureUses (inputs : Pallas.SdkInputs) : List SignatureUse :=
  inputs.actions.map spendUse ++ [bindingUse inputs]

theorem verifyInputs_iff_inventory (inputs : Pallas.SdkInputs) : verifyInputs inputs = .ok () ↔
    ∀ use ∈ signatureUses inputs, Valid use.site.role use.key.toWireBytes inputs.sighash.val use.signature := by
  rw [verifyInputs_iff]
  constructor
  · rintro ⟨spends, binding⟩ use member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨call, atCall, rfl⟩ := List.mem_map.mp member
      exact spends call atCall
    · obtain rfl : use = bindingUse inputs := List.mem_singleton.mp member
      exact binding
  · intro all
    constructor
    · intro call member
      exact all (spendUse call) (List.mem_append_left _ (List.mem_map_of_mem member))
    · exact all (bindingUse inputs) (List.mem_append_right _ (List.mem_singleton_self _))

variable {group : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}

private theorem readbackCount (inputs : SourcePlan group hash source plan) :
    (Pallas.readback source plan).actions.length = source.component.actions.length := by
  simpa [Pallas.readback] using inputs.actionCount

/-- The complete one-to-one counts, also at zero balance and for disabled
Actions. Nothing is filtered by flags, balance, or signing eligibility. -/
theorem inventoryCount (inputs : SourcePlan group hash source plan) :
    (Pallas.readback source plan).actions.length = source.component.actions.length ∧
    source.tail.actionSigs.length = source.component.actions.length ∧
    (signatureUses (Pallas.readback source plan)).length = source.component.actions.length + 1 :=
  ⟨readbackCount inputs, inputs.rows.lengths.2.symm.trans inputs.actionCount,
    by simp [signatureUses, readbackCount inputs]⟩

/-- For every Action in the original component, the signature inventory has
the same ordinal and its original key and signature. Nonidentity is a
contextual admission condition on this key, not on all RedPallas points. -/
theorem sourceSpendAt (inputs : SourcePlan group hash source plan) {index : Nat} {action : ActionView}
    (selected : source.component.actions[index]? = some action) :
    ∃ (signature : Span) (key : Point), source.tail.actionSigs[index]? = some signature ∧
      Point.Decodes action.rk key ∧ key ≠ .identity ∧
      (signatureUses (Pallas.readback source plan))[index]? =
        some ⟨.spend index, action.rk, signature.extract source.transaction.bytes⟩ := by
  have bound := (List.getElem?_eq_some_iff.mp selected).1
  have atPlan : index < plan.actions.length := inputs.actionCount.symm ▸ bound
  have atUse := List.getElem?_eq_getElem atPlan
  obtain ⟨original, signature, atAction, atSignature, row, _⟩ := inputs.actionAt atUse
  have same := Option.some.inj (atAction.symm.trans selected)
  subst original
  have inside : index < ((Pallas.readback source plan).actions.map spendUse).length := by
    simpa [readbackCount inputs] using bound
  refine ⟨signature, _, atSignature, row.rk, row.rkNonidentity, ?_⟩
  have key : _ = action.rk := row.rk
  rw [signatureUses, List.getElem?_append_left inside, List.getElem?_map, Pallas.readbackAt atUse]
  simp only [Option.map_some, spendUse, Pallas.ActionCall.ofUse, key, row.signatureAt]

/-- The unique terminal inventory element has the Binding role, not the
SpendAuth role and not an independent caller-supplied key. -/
theorem sourceBindingAt (inputs : SourcePlan group hash source plan) :
    (signatureUses (Pallas.readback source plan))[source.component.actions.length]? =
      some ⟨.binding, plan.bindingKey.representation, source.bindingSignature⟩ := by
  rw [← readbackCount inputs]
  simp [signatureUses, bindingUse, Pallas.readback]

/-- V5 and V6 use the same original-transaction shielded digest for every
signature site in the component. -/
theorem commonMessage (inputs : SourcePlan group hash source plan) :
    source.transaction.CommonMessage hash source.job.previousOutputs (Pallas.readback source plan).sighash ∧
    (Pallas.readback source plan).sighash.val.size = 32 :=
  ⟨inputs.message, plan.message.property⟩

theorem spendAt (inputs : SourcePlan group hash source plan)
    (localOk : verifyInputs (Pallas.readback source plan) = .ok ()) {index : Nat} {action : ActionView}
    (selected : source.component.actions[index]? = some action) :
    ∃ (signature : Span) (key : Point), source.tail.actionSigs[index]? = some signature ∧
      Point.Decodes action.rk key ∧ key ≠ .identity ∧
      Valid .spendAuth action.rk.toWireBytes plan.message.val (signature.extract source.transaction.bytes) := by
  obtain ⟨signature, key, atSignature, canonical, nonidentity, atUse⟩ := sourceSpendAt inputs selected
  let use : SignatureUse := ⟨.spend index, action.rk, signature.extract source.transaction.bytes⟩
  have member : use ∈ signatureUses (Pallas.readback source plan) := List.mem_of_getElem? atUse
  have valid := (verifyInputs_iff_inventory (Pallas.readback source plan)).mp localOk use member
  exact ⟨signature, key, atSignature, canonical, nonidentity, valid⟩

theorem binding (localOk : verifyInputs (Pallas.readback source plan) = .ok ()) :
    Valid .binding plan.bindingKey.representation.toWireBytes plan.message.val source.bindingSignature :=
  ((verifyInputs_iff _).mp localOk).2

/-- Characterize a successful local readback check directly by the original
key and signature at every source index, and the original binding signature. -/
theorem verifyReadback_iff (inputs : SourcePlan group hash source plan) :
    verifyInputs (Pallas.readback source plan) = .ok () ↔
      (∀ (index : Nat) (action : ActionView) (signature : Span),
        source.component.actions[index]? = some action →
        source.tail.actionSigs[index]? = some signature →
        Valid .spendAuth action.rk.toWireBytes plan.message.val (signature.extract source.transaction.bytes)) ∧
      Valid .binding plan.bindingKey.representation.toWireBytes plan.message.val source.bindingSignature := by
  constructor
  · intro localOk
    refine ⟨?_, binding localOk⟩
    intro index action signature atAction atSignature
    obtain ⟨original, _, indexed, _, _, valid⟩ := spendAt inputs localOk atAction
    simpa only [Option.some.inj (indexed.symm.trans atSignature)] using valid
  · rintro ⟨spends, binding⟩
    refine (verifyInputs_iff _).mpr ⟨?_, binding⟩
    intro call member
    obtain ⟨index, atCall⟩ := List.getElem?_of_mem member
    obtain ⟨use, atUse, rfl⟩ := readbackCallAt atCall
    obtain ⟨action, signature, atAction, atSignature, row, _⟩ := inputs.actionAt atUse
    have key : use.inputs.rk.representation = action.rk := row.rk
    simpa only [Pallas.ActionCall.ofUse, Pallas.readback, key, row.signatureAt] using
      spends index action signature atAction atSignature

/-- Use the checked concrete signed fold, including all commitments and
negative or zero balances. There is no nonidentity premise on this key. -/
theorem bindingKeySigned (inputs : SourcePlan Pallas.realization.group hash source plan) :
    plan.bindingKey = Zcash.Primitives.Pallas.bindingKey plan.commitments source.tail.balance :=
  inputs.bindingKey.trans (Zcash.Primitives.Pallas.bindingKey_eq _ _).symm

private theorem componentWire {tx : TxView} {pool : Pool} {component : WireV5.View}
    (wire : tx.Wire) (region : tx.region pool = some component) :
    ∃ first last, WireV5.ViewWireSpec first component last ∧ first.bytes = tx.bytes := by
  cases tx with
  | v5 view =>
    cases pool with
    | ironwood => simp [TxView.region] at region
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨cursor, start, stop, afterEnvelope, envelope, _, body⟩ := wire
      have front : Zcash.Transaction.V5.FrontWireSpec view.cursor view view.next :=
        ⟨cursor, start, stop, afterEnvelope, envelope, body⟩
      obtain ⟨_, orchard, same, _⟩ := front.orchard_source
      exact ⟨_, view.next, orchard, same⟩
  | v6 view =>
    have wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := wire
    obtain ⟨middle, front, ironwood⟩ := wire.pool_source
    cases pool with
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨_, orchard, same, _⟩ := front.orchard_source
      exact ⟨_, middle, orchard, same⟩
    | ironwood =>
      change some view.ironwood = some component at region
      obtain rfl := Option.some.inj region
      exact ⟨middle, view.next, ironwood, front.advances.2.1⟩

private theorem tailWire (wire : source.transaction.Wire)
    (region : source.transaction.region source.pool = some source.component)
    (present : source.component.tail = some source.tail) :
    ∃ first last, WireV5.Tail.ViewWireSpec source.component.actions.length first source.tail last ∧
      first.bytes = source.transaction.bytes := by
  obtain ⟨_, last, component, bytes⟩ := componentWire wire region
  obtain ⟨_, _, first, actions, tail⟩ := component
  have same := (actions.advances WireV5.Action.elementMinimum).2.1.trans bytes
  cases all : source.component.actions with
  | nil => simp [all, present] at tail
  | cons head rest => exact ⟨first, last, by simpa [all, present] using tail, same⟩

structure SignatureSpan (raw : ByteArray) (tail signature : Span) : Prop where
  bounded : signature.ValidFor raw
  within : signature.Within tail
  width : (signature.extract raw).size = 64

theorem spendSpan (wire : source.transaction.Wire)
    (region : source.transaction.region source.pool = some source.component)
    (present : source.component.tail = some source.tail) {index : Nat} {signature : Span}
    (selected : source.tail.actionSigs[index]? = some signature) :
    SignatureSpan source.transaction.bytes source.tail.span signature := by
  obtain ⟨_, _, tail, bytes⟩ := tailWire wire region present
  obtain ⟨_, _, sig, same, _, lower, upper⟩ := tail.actionSig_at_index selected
  have bounded := (same.trans bytes) ▸ bytesSpec_span_valid sig
  refine ⟨bounded, ?_, (Span.extract_size bounded).trans (bytesSpec_length sig)⟩
  unfold Span.Within
  rw [tail.1, tail.2.1, sig.2.1, sig.2.2]
  exact ⟨lower, upper⟩

theorem bindingSpan (wire : source.transaction.Wire)
    (region : source.transaction.region source.pool = some source.component)
    (present : source.component.tail = some source.tail) :
    SignatureSpan source.transaction.bytes source.tail.span source.tail.bindingSig := by
  obtain ⟨_, _, tail, bytes⟩ := tailWire wire region present
  have ending := tail.advances
  have lower := tail.proof_extent.1
  obtain ⟨start, stop, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, proof, sigs, sig⟩ := tail
  have same := sig.1.bytes_eq.symm.trans (ending.2.1.trans bytes)
  have bounded := same ▸ bytesSpec_span_valid sig
  have spendsFollow := (steps_preserve_view WireV5.Tail.actionSigMinimum sigs).2.2
  have proofStart := proof.2.1
  have proofFollow := proof.1.advances.position_le
  refine ⟨bounded, ?_, (Span.extract_size bounded).trans (bytesSpec_length sig)⟩
  unfold Span.Within
  rw [start, stop, sig.2.1, sig.2.2]
  omega

inductive BundleError where
  | preflight (error : Pallas.Error)
  | signature (failure : Failure)
  deriving Repr, DecidableEq

/-- The executable result retains the same original block, admitted era,
selected job and source plan that supplied the signature calls. -/
structure CheckedBundle (raw : ByteArray) (era : Era) (job : Job) where
  readback : Pallas.BundleReadback Pallas.realization Zcash.Primitives.Blake2b256.hash raw era job
  localOk : verifyInputs readback.inputs = .ok ()

/-- Verify a present original bundle, with the actual resolved job supplied
by its caller. This does not decide the remaining aggregate-proof predicate. -/
def verifyBundle (raw : ByteArray) (era : Era) (job : Job) (expectedSpan : Option Span := none) :
    Except BundleError (CheckedBundle raw era job) := do
  let readback ← (Pallas.preflight raw era job expectedSpan).mapError .preflight
  match localOk : verifyInputs readback.inputs with
  | .error failure => .error (.signature failure)
  | .ok () => .ok ⟨readback, localOk⟩

namespace CheckedBundle

variable {raw : ByteArray} {era : Era} {job : Job}

/-- A successful raw-bundle check supplies the spend verdict at each
original Action ordinal, over the original backing buffer. -/
theorem spendAt (result : CheckedBundle raw era job) {index : Nat} {action : ActionView}
    (selected : result.readback.selection.source.component.actions[index]? = some action) :
    let source := result.readback.selection.source
    let plan := result.readback.plan.checked.val
    ∃ (signature : Span) (key : Point), source.tail.actionSigs[index]? = some signature ∧
      Point.Decodes action.rk key ∧ key ≠ .identity ∧ SignatureSpan raw source.tail.span signature ∧
      Valid .spendAuth action.rk.toWireBytes plan.message.val (signature.extract raw) := by
  let selection := result.readback.selection
  obtain ⟨signature, key, atSignature, canonical, nonidentity, verdict⟩ :=
    RedPallas.spendAt result.readback.sourcePlan result.localOk selected
  have span := spendSpan selection.originalWire.1 selection.component selection.tail atSignature
  rw [selection.originalWire.2.1] at span verdict
  exact ⟨signature, key, atSignature, canonical, nonidentity, span, verdict⟩

/-- The terminal signature uses the original binding span and the concrete
key derived with this component's signed balance. -/
theorem binding (result : CheckedBundle raw era job) :
    let source := result.readback.selection.source
    let plan := result.readback.plan.checked.val
    SignatureSpan raw source.tail.span source.tail.bindingSig ∧
    plan.bindingKey = Zcash.Primitives.Pallas.bindingKey plan.commitments source.tail.balance ∧
    Valid .binding plan.bindingKey.representation.toWireBytes plan.message.val
      (source.tail.bindingSig.extract raw) := by
  let selection := result.readback.selection
  have span := bindingSpan selection.originalWire.1 selection.component selection.tail
  have verdict := RedPallas.binding result.localOk
  have bytes : result.readback.selection.source.transaction.bytes = raw := selection.originalWire.2.1
  change SignatureSpan raw result.readback.selection.source.tail.span
    result.readback.selection.source.tail.bindingSig ∧ _ ∧ _
  rw [bytes] at span
  refine ⟨span, bindingKeySigned result.readback.sourcePlan, ?_⟩
  rw [Occurrence.bindingSignature, bytes] at verdict
  exact verdict

theorem verified (result : CheckedBundle raw era job) {proof : Aggregate}
    (aggregate : proof result.readback.selection.source.revision result.readback.inputs.instances
      result.readback.selection.source.proofBytes) :
    Verification (algorithms proof) result.readback.selection.source result.readback.plan.checked.val :=
  RedPallas.verified result.localOk aggregate

end CheckedBundle

end Zcash.Validation.Historical.RedPallas
