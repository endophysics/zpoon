module

public import Zcash.Validation.Historical.ActionAuthorizationSpec
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V6.Exec

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Blake2b256 (Interpretation Digest)

inductive PointRole where
  | valueCommitment | spendKey | ephemeralKey
  deriving DecidableEq, Repr

inductive FieldRole where
  | anchor | nullifier | noteCommitment
  deriving DecidableEq, Repr

inductive PlanError where
  | framing
  | field (role : FieldRole)
  | point (role : PointRole)
  | pointIdentity (role : PointRole)
  | pointMismatch (role : PointRole)
  | decoder (role : PointRole) (failure : DecoderFailure)
  | message
  | atAction (ordinal : Nat) (cause : PlanError)
  deriving DecidableEq, Repr

def PlanError.ordinal : PlanError → Option Nat
  | .atAction index _ => some index
  | _ => none

def PlanError.invalidField : PlanError → Bool
  | .field _ | .point _ | .pointIdentity _ => true
  | .atAction _ cause => cause.invalidField
  | _ => false

def PlanError.providerFailure : PlanError → Bool
  | .pointMismatch _ | .decoder .. => true
  | .atAction _ cause => cause.providerFailure
  | _ => false

private def readField (role : FieldRole) (raw : Hash32) :
    Except PlanError {element : BaseField // decodeBase raw = some element} :=
  if bounded : raw.value < pallasQ then
    .ok ⟨⟨raw.value, bounded⟩, by simp [decodeBase, bounded]⟩
  else .error (.field role)

private def readPoint (decoder : PointDecoder) (role : PointRole) (raw : Hash32) :
    Except PlanError {point : Point // Point.Decodes raw point ∧ (role ≠ .valueCommitment → point ≠ .identity)} := do
  let decoded ← (decoder raw).mapError (.decoder role)
  let some point := decoded | .error (.point role)
  if representation : point.representation = raw then
    if cv : role = .valueCommitment then
      .ok ⟨point, representation, fun prohibited => False.elim (prohibited cv)⟩
    else if identity : point = .identity then
      .error (.pointIdentity role)
    else
      .ok ⟨point, representation, fun _ => identity⟩
  else
    .error (.pointMismatch role)

private def buildAction (decoder : PointDecoder) (anchor : BaseField) (flags : UInt8)
    (restriction : Option Bool) (action : ActionView) (signature : Span) :
    Except PlanError {use : ActionUse // SourceAction anchor flags restriction action signature use} := do
  let cv ← readPoint decoder .valueCommitment action.cv
  let nf ← readField .nullifier action.nullifier
  let rk ← readPoint decoder .spendKey action.rk
  let cmx ← readField .noteCommitment action.cmx
  let ephemeral ← readPoint decoder .ephemeralKey action.ephemeralKey
  return ⟨⟨action, signature,
    ⟨anchor, cv.val, nf.val, rk.val, cmx.val, V6Projection.Body.enableSpends flags,
      V6Projection.Body.enableOutputs flags, restriction⟩, ephemeral.val⟩,
    ⟨rfl, rfl, rfl, cv.property.1, nf.property, rk.property.1, rk.property.2 (by decide),
      cmx.property, ephemeral.property.1, ephemeral.property.2 (by decide), rfl, rfl, rfl⟩⟩

/-- Check the exact ordered effect/signature rows without selecting a transaction
message. A format adapter supplies its own independently resolved messages. -/
@[no_expose]
def buildRows (decoder : PointDecoder) (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    (actions : List ActionView) (signatures : List Span) (start : Nat := 0) :
    Except PlanError {uses : List ActionUse // SourceRows anchor flags restriction actions signatures uses} :=
  go start actions signatures
where
  go (index : Nat) : (actions : List ActionView) → (signatures : List Span) →
      Except PlanError {uses : List ActionUse // SourceRows anchor flags restriction actions signatures uses}
    | [], [] => .ok ⟨[], trivial⟩
    | action :: actions, signature :: signatures => do
      let use ← (buildAction decoder anchor flags restriction action signature).mapError (.atAction index)
      let rest ← go (index + 1) actions signatures
      pure ⟨use.val :: rest.val, use.property, rest.property⟩
    | _, _ => .error .framing

/-- Run the checked digest core, including for coinbase and dummy signatures.
The refinement to the independent source message is proved separately. -/
def TxView.checkedMessage (hash : Interpretation) (view : TxView) (previous : List Output) :
    Except PlanError Digest :=
  match view with
  | .v5 view =>
    ((Zcash.Transaction.SignatureDigest.V5.digest hash view
      (V5SignatureDigest.shieldedContext previous)).map (·.raw)).mapError (fun _ => .message)
  | .v6 view =>
    ((Zcash.Transaction.SignatureDigest.V6.digest hash view
      (V6SignatureDigest.shieldedContext previous)).map (·.raw)).mapError (fun _ => .message)

abbrev CheckedPlan (group : GroupOps) (hash : Interpretation) (source : Occurrence) :=
  {plan : Plan // SourcePlanFields group source plan ∧
    source.transaction.checkedMessage hash source.job.previousOutputs = .ok plan.message}

/-- Point readback precedes message resolution. The caller supplies either
the checked historical digest operation or its already resolved result. -/
@[no_expose]
def buildResolvedPlan (group : GroupOps) (decoder : PointDecoder) (source : BundleSource)
    (resolve : Unit → Except PlanError Digest) :
    Except PlanError {plan : Plan // BundlePlanFields group source plan ∧ resolve () = .ok plan.message} := do
  let anchor ← readField .anchor source.tail.anchor
  let rows ← buildRows decoder anchor.val source.tail.flags
    (source.pool.crossAddress source.revision source.tail.flags) source.component.actions source.tail.actionSigs
  match computed : resolve () with
  | .error error => .error error
  | .ok digest =>
    let key := group.bindingKey (rows.val.map (·.inputs.cv)) source.tail.balance
    .ok ⟨⟨anchor.val, rows.val, digest, key⟩, ⟨anchor.property, rows.property, rfl⟩, computed⟩

/-- The historical job resolves its own message, using its exact scheduled
previous outputs. The mixed owner already resolved the corresponding message. -/
@[no_expose]
def buildPlan (group : GroupOps) (decoder : PointDecoder) (hash : Interpretation) (source : Occurrence) :
    Except PlanError (CheckedPlan group hash source) :=
  (buildResolvedPlan group decoder source.bundle
    (fun () => source.transaction.checkedMessage hash source.job.previousOutputs)).map fun built =>
    ⟨built.val, ⟨built.property.1.anchor, built.property.1.rows, built.property.1.bindingKey⟩, built.property.2⟩

private theorem readField_complete (role : FieldRole) {raw : Hash32} (bounded : raw.value < pallasQ) :
    ∃ result, readField role raw = .ok result := by
  simp [readField, bounded]

private theorem readPoint_complete {decoder : PointDecoder} (truth : FaithfulPointDecoder decoder)
    {raw point} (role : PointRole) (encoded : Point.Decodes raw point)
    (nonidentity : role ≠ .valueCommitment → point ≠ .identity) :
    ∃ result, readPoint decoder role raw = .ok result := by
  have decoded := (truth raw point).mpr encoded
  have bytes : point.representation = raw := encoded
  by_cases cv : role = .valueCommitment
  · simp [readPoint, decoded, Except.mapError, bind, Except.bind, bytes, cv]
  · simp [readPoint, decoded, Except.mapError, bind, Except.bind, bytes, cv, nonidentity cv]

private theorem buildAction_complete {decoder : PointDecoder} (truth : FaithfulPointDecoder decoder)
    (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    {action : ActionView} (signature : Span) (domain : ActionDomain action) :
    ∃ result, buildAction decoder anchor flags restriction action signature = .ok result := by
  obtain ⟨cv, cvEncoded⟩ := domain.cv
  obtain ⟨rk, rkEncoded, rkNonidentity⟩ := domain.rk
  obtain ⟨epk, epkEncoded, epkNonidentity⟩ := domain.ephemeral
  obtain ⟨_, a⟩ := readPoint_complete truth .valueCommitment cvEncoded (fun h => False.elim (h rfl))
  obtain ⟨_, b⟩ := readField_complete .nullifier domain.nullifier
  obtain ⟨_, c⟩ := readPoint_complete truth .spendKey rkEncoded (fun _ => rkNonidentity)
  obtain ⟨_, d⟩ := readField_complete .noteCommitment domain.cmx
  obtain ⟨_, e⟩ := readPoint_complete truth .ephemeralKey epkEncoded (fun _ => epkNonidentity)
  simp [buildAction, a, b, c, d, e, bind, Except.bind]
  exact ⟨_, _, rfl⟩

private theorem buildRows_complete {decoder : PointDecoder} (truth : FaithfulPointDecoder decoder)
    (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    {actions : List ActionView} {signatures : List Span}
    (lengths : actions.length = signatures.length)
    (domain : ∀ action ∈ actions, ActionDomain action) (start : Nat := 0) :
    ∃ result, buildRows decoder anchor flags restriction actions signatures start = .ok result := by
  induction actions generalizing signatures start with
  | nil => cases signatures <;> simp_all [buildRows, buildRows.go]
  | cons action actions ih =>
    cases signatures with
    | nil => simp at lengths
    | cons signature signatures =>
      obtain ⟨_, first⟩ := buildAction_complete truth anchor flags restriction signature (domain action (by simp))
      obtain ⟨_, rest⟩ := ih (by simpa using lengths) (fun later member => domain later (by simp [member])) (start + 1)
      simp [buildRows, buildRows.go, first, show buildRows.go decoder anchor flags restriction
        (start + 1) actions signatures = .ok _ from rest, Except.mapError, bind, Except.bind]
      exact ⟨_, _, rfl⟩

theorem buildPlan_of_message (group : GroupOps) {decoder : PointDecoder} {hash : Interpretation}
    {source : Occurrence} {message : Digest}
    (domain : PlanDomain source) (truth : FaithfulPointDecoder decoder)
    (computed : source.transaction.checkedMessage hash source.job.previousOutputs = .ok message) :
    ∃ result, buildPlan group decoder hash source = .ok result := by
  obtain ⟨anchor, a⟩ := readField_complete .anchor domain.anchor
  obtain ⟨_, rows⟩ := buildRows_complete truth anchor.val source.tail.flags
    (source.pool.crossAddress source.revision source.tail.flags) domain.signatures domain.actions
  simp only [buildPlan, buildResolvedPlan, Occurrence.bundle, a, rows, bind, Except.bind]
  split
  · rename_i err failure
    rw [computed] at failure
    cases failure
  · exact ⟨_, rfl⟩

/-- The row proof gives an exact cardinality, without trusting a provider count. -/
theorem SourceRows.lengths {anchor flags restriction actions signatures uses}
    (source : SourceRows anchor flags restriction actions signatures uses) :
    uses.length = actions.length ∧ uses.length = signatures.length := by
  induction actions generalizing signatures uses with
  | nil => cases signatures <;> cases uses <;> simp_all [SourceRows]
  | cons action actions ih =>
    cases signatures with
    | nil => cases uses <;> simp_all [SourceRows]
    | cons signature signatures =>
      cases uses with
      | nil => simp [SourceRows] at source
      | cons use uses =>
        obtain ⟨ha, hs⟩ := ih source.2
        exact ⟨congrArg Nat.succ ha, congrArg Nat.succ hs⟩

theorem SourceRows.atIndex {anchor flags restriction actions signatures uses} {index : Nat} {use : ActionUse}
    (source : SourceRows anchor flags restriction actions signatures uses)
    (selected : uses[index]? = some use) :
    ∃ action signature, actions[index]? = some action ∧ signatures[index]? = some signature ∧
      SourceAction anchor flags restriction action signature use := by
  induction actions generalizing signatures uses index use with
  | nil => cases signatures <;> cases uses <;> simp_all [SourceRows]
  | cons action actions ih =>
    cases signatures with
    | nil => cases uses <;> simp_all [SourceRows]
    | cons signature signatures =>
      cases uses with
      | nil => simp at selected
      | cons head rest =>
        cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
          subst use
          exact ⟨action, signature, rfl, rfl, source.1⟩
        | succ index => exact ih source.2 selected

end Zcash.Validation.Historical.ActionAuthorization
