module

public import Zcash.Block.Supported.Spec
public import Zcash.Transaction.Historical
public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Validation.Historical.V6Projection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction
open Zcash.Types

/-- The ID-free, lossless V6 body is the complete source-bearing view.  Every
opaque field remains a span into its original backing array. -/
structure Body where
  view : V6.View

/-- Preserve every V6 source field without assigning a transaction identifier
or authorization digest. -/
def fields (view : V6.View) : Body := ⟨view⟩

namespace Body

def bytes (body : Body) : ByteArray := body.view.bytes
def span (body : Body) : Span := body.view.span
def size (body : Body) : Nat := body.span.length
def version (body : Body) := body.view.version
def groupId (body : Body) := body.view.groupId
def branchId (body : Body) := body.view.branchId
def lockTime (body : Body) := body.view.lockTime
def expiryHeight (body : Body) := body.view.expiryHeight
def inputs (body : Body) := body.view.inputs
def outputs (body : Body) := body.view.outputs
def sapling (body : Body) := body.view.sapling
def orchard (body : Body) := body.view.orchard
def ironwood (body : Body) := body.view.ironwood

/-- Raw flag bits are interpreted independently for each serialized component. -/
def enableSpends (flags : UInt8) : Bool := decide (flags.toNat % 2 = 1)
def enableOutputs (flags : UInt8) : Bool := decide (flags.toNat / 2 % 2 = 1)
def enableCrossAddress (flags : UInt8) : Bool := decide (flags.toNat / 4 % 2 = 1)

def componentFlags (component : Zcash.Pools.Orchard.WireV5.View) : Option UInt8 :=
  component.tail.map (·.flags)

def componentProofLength (component : Zcash.Pools.Orchard.WireV5.View) : Option Nat :=
  component.tail.map (fun tail => tail.proof.length)

def orchardFlags (body : Body) : Option UInt8 := componentFlags body.orchard
def ironwoodFlags (body : Body) : Option UInt8 := componentFlags body.ironwood
def orchardProofLength (body : Body) : Option Nat := componentProofLength body.orchard
def ironwoodProofLength (body : Body) : Option Nat := componentProofLength body.ironwood

def transparentInputs (body : Body) : List Zcash.Validation.Historical.TxInput :=
  body.inputs.map fun input =>
    { point := input.previousOutput
      sequence := input.sequence.toNat
      scriptSig := input.scriptSig.extract body.bytes }

def transparentOutputs (body : Body) : List Zcash.Validation.Historical.Output :=
  body.outputs.map fun output =>
    { value := output.value
      scriptPubKey := output.scriptPubKey.extract body.bytes }

def saplingBalance (body : Body) : Int :=
  match body.sapling.balance with
  | none => 0
  | some (balance, _) => balance

def saplingSpends (body : Body) : Option (List Zcash.Pools.Sapling.Spend) :=
  body.sapling.anchor.map fun (anchor, _) =>
    body.sapling.spends.map fun spend => { anchor, nullifier := spend.nullifier }

def saplingCommitments (body : Body) : List Hash32 := body.sapling.outputs.map (·.cmu)

def componentBundle (component : Zcash.Pools.Orchard.WireV5.View) :
    Option Zcash.Pools.Orchard.Historical.Bundle :=
  component.tail.map fun tail =>
    { enableSpends := enableSpends tail.flags
      enableOutputs := enableOutputs tail.flags
      valueBalance := tail.balance
      anchor := tail.anchor
      actions := component.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }
      proofLength := tail.proof.length
      enableCrossAddress := enableCrossAddress tail.flags }

def orchardBundle (body : Body) : Option Zcash.Pools.Orchard.Historical.Bundle :=
  componentBundle body.orchard

def ironwoodBundle (body : Body) : Option Zcash.Pools.Orchard.Historical.Bundle :=
  componentBundle body.ironwood

end Body

structure Scope where
  bytes : ByteArray
  start : Nat
  stop : Nat
  index : Nat

namespace Scope

def extract (scope : Scope) : ByteArray := scope.bytes.extract scope.start scope.stop
def ofView (index : Nat) (view : V6.View) : Scope :=
  { bytes := view.bytes, start := view.span.start, stop := view.span.stop, index }
def FromBody (scope : Scope) (body : Body) : Prop :=
  scope.bytes = body.bytes ∧ scope.start = body.span.start ∧ scope.stop = body.span.stop
end Scope

/-- The source relation binds a body to its exact original V6 cursor, not merely
to a structurally similar field record. -/
def SourceAt (scope : Scope) (view : V6.View) (body : Body) : Prop :=
  Scope.FromBody scope body ∧ V6.ViewWireSpec view.cursor view view.next ∧ body = fields view

def ExactSource (cursor : Cursor) (body : Body) : Prop :=
  ∃ view, V6.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧ body = fields view

/-- The external roles are intentionally visible: this package makes no digest
claim.  They receive the original occurrence index and exact transaction bytes. -/
structure Roles where
  transactionId : Nat → ByteArray → Hash32
  authorizationDigest : Nat → ByteArray → Hash32
/-- Independently named source projections for the historical DTO.  These
read the selected V6 view directly, rather than passing through `Body` or
`assemble`; opaque transparent fields are extracted from the enclosing block
source supplied by the caller. -/
def sourceTransparentInputs (raw : ByteArray) (view : V6.View) :
    List Zcash.Validation.Historical.TxInput :=
  view.inputs.map fun input =>
    { point := input.previousOutput
      sequence := input.sequence.toNat
      scriptSig := input.scriptSig.extract raw }

def sourceTransparentOutputs (raw : ByteArray) (view : V6.View) :
    List Zcash.Validation.Historical.Output :=
  view.outputs.map fun output =>
    { value := output.value
      scriptPubKey := output.scriptPubKey.extract raw }

/-- Sapling's absent component maps to the DTO's zero balance.  Unlike the
two optional Action bundles below, the DTO has no field that distinguishes an
absent Sapling balance from a present encoded zero. -/
def sourceSaplingBalance (view : V6.View) : Int :=
  match view.sapling.balance with
  | none => 0
  | some (balance, _) => balance

/-- A missing Sapling shared anchor has no DTO spend, rather than an invented
zero anchor. -/
def sourceSaplingSpends (view : V6.View) : List Zcash.Pools.Sapling.Spend :=
  match view.sapling.anchor with
  | none => []
  | some (anchor, _) =>
      view.sapling.spends.map fun spend => { anchor, nullifier := spend.nullifier }

def sourceSaplingCommitments (view : V6.View) : List Hash32 :=
  view.sapling.outputs.map (·.cmu)

/-- A present Action-pool tail remains present even when its signed balance is
zero.  Thus `none` is not used as a spelling of a zero-valued pool. -/
def sourceComponentBundle (component : Zcash.Pools.Orchard.WireV5.View) :
    Option Zcash.Pools.Orchard.Historical.Bundle :=
  component.tail.map fun tail =>
    { enableSpends := Body.enableSpends tail.flags
      enableOutputs := Body.enableOutputs tail.flags
      valueBalance := tail.balance
      anchor := tail.anchor
      actions := component.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }
      proofLength := tail.proof.length
      enableCrossAddress := Body.enableCrossAddress tail.flags }


/-- Executable conversion failures.  These guard only information discarded by
the historical DTO; they are neither parser failures nor consensus verdicts. -/
inductive GuardError where
  | outputsBounded
  | saplingAnchor
  | orchardFlags
  | ironwoodFlags
  deriving DecidableEq, Repr

def componentFlagsBelow (bound : Nat) (component : Zcash.Pools.Orchard.WireV5.View) : Prop :=
  match component.tail with
  | none => True
  | some tail => tail.flags.toNat < bound

instance componentFlagsBelowDecidable (bound : Nat) (component : Zcash.Pools.Orchard.WireV5.View) :
    Decidable (componentFlagsBelow bound component) := by
  unfold componentFlagsBelow
  cases component.tail <;> infer_instance

/-- Safe narrowing to the historical record keeps the two pool flags distinct.
The Orchard `< 4` contextual rule is intentionally not folded into this DTO
shape: bit 2 is retained and is checked by `OrchardContextualFlags`. -/
def DTOAdmission (body : Body) : Prop :=
  body.outputs.length ≤ UInt32.size ∧
    (body.sapling.anchor = none → body.sapling.spends = []) ∧
      componentFlagsBelow 8 body.orchard ∧ componentFlagsBelow 8 body.ironwood

/-- Check exactly the information the narrow historical DTO cannot retain. -/
def checkAdmission (body : Body) : Except GuardError (PLift (DTOAdmission body)) :=
  if outputsOverflow : UInt32.size < body.outputs.length then .error .outputsBounded
  else if saplingMissingAnchor : body.sapling.anchor = none ∧ body.sapling.spends ≠ [] then
    .error .saplingAnchor
  else if orchardUnrepresentable : ¬ componentFlagsBelow 8 body.orchard then .error .orchardFlags
  else if ironwoodUnrepresentable : ¬ componentFlagsBelow 8 body.ironwood then .error .ironwoodFlags
  else .ok ⟨⟨Nat.le_of_not_lt outputsOverflow,
    fun absent => by
      cases spends : body.sapling.spends with
      | nil => simp
      | cons spend rest =>
          exact False.elim (saplingMissingAnchor ⟨absent, by simp [spends]⟩),
    by
      by_cases valid : componentFlagsBelow 8 body.orchard
      · exact valid
      · exact False.elim (orchardUnrepresentable valid),
    by
      by_cases valid : componentFlagsBelow 8 body.ironwood
      · exact valid
      · exact False.elim (ironwoodUnrepresentable valid)⟩⟩


/-- Existing Orchard contextual admission: its third flag bit is not admitted
for Orchard even though the original V6 byte is retained in the DTO. -/
def OrchardContextualFlags (body : Body) : Prop := componentFlagsBelow 4 body.orchard

/-- Ironwood retains and admits all three low flag bits, including bit 2. -/
def IronwoodContextualFlags (body : Body) : Prop := componentFlagsBelow 8 body.ironwood
/-- Independent, source-facing characterization of an actual assembled V6
historical record.  The field equations name the selected raw view directly;
they intentionally do not characterize the result as `assemble ...`. -/
structure ActualRecord (roles : Roles) (raw : ByteArray) (block : Zcash.Block.Supported.View)
    (index : Nat) (view : V6.View) (transaction : Zcash.Validation.Historical.Transaction) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block
    { bytes := raw, position := raw.size, limit := raw.size }
  indexed : block.transactions[index]? = some (.v6 view)
  admission : DTOAdmission (fields view)
  transactionId : transaction.hash = roles.transactionId index (raw.extract view.span.start view.span.stop)
  authorizationDigest :
    transaction.authDigest = some (roles.authorizationDigest index
      (raw.extract view.span.start view.span.stop))
  version : transaction.version = Int.ofNat view.version.raw
  overwintered : transaction.overwintered = view.version.overwintered
  groupId : transaction.versionGroupId = view.groupId.toNat
  branchId : transaction.consensusBranchId = some view.branchId.toNat
  lockTime : transaction.lockTime = view.lockTime.toNat
  expiryHeight : transaction.expiryHeight = view.expiryHeight.toNat
  rawSize : transaction.rawSize = view.span.length
  inputs : transaction.inputs = sourceTransparentInputs raw view
  outputs : transaction.outputs = sourceTransparentOutputs raw view
  joinSplits : transaction.joinSplits = []
  saplingBalance : transaction.saplingBalance = sourceSaplingBalance view
  saplingSpends : transaction.saplingSpends = sourceSaplingSpends view
  saplingCommitments : transaction.saplingCommitments = sourceSaplingCommitments view
  orchard : transaction.orchard = sourceComponentBundle view.orchard
  ironwood : transaction.ironwood = sourceComponentBundle view.ironwood

/-- The three retained low flag interpretations reconstruct a raw flag only
under the DTO's `< 8` guard; reserved high bits are deliberately not inferred
from the historical bundle. -/
def reconstructedFlags (enableSpends enableOutputs enableCrossAddress : Bool) : Nat :=
  (if enableSpends then 1 else 0) +
    2 * (if enableOutputs then 1 else 0) +
      4 * (if enableCrossAddress then 1 else 0)

/-- The retained historical fields are shared by external-role and computed
projection. Already derived digests require no transaction-slice copy. -/
def assembleDigests (body : Body) (admission : DTOAdmission body)
    (transactionId authorizationDigest : Hash32) : Zcash.Validation.Historical.Transaction :=
  { hash := transactionId
    version := Int.ofNat body.version.raw
    overwintered := body.version.overwintered
    versionGroupId := body.groupId.toNat
    expiryHeight := body.expiryHeight.toNat
    rawSize := body.size
    lockTime := body.lockTime.toNat
    inputs := body.transparentInputs
    outputs := body.transparentOutputs
    outputsBounded := by simpa [Body.transparentOutputs] using admission.1
    joinSplits := []
    saplingBalance := body.saplingBalance
    saplingSpends := body.saplingSpends.getD []
    saplingCommitments := body.saplingCommitments
    consensusBranchId := some body.branchId.toNat
    authDigest := some authorizationDigest
    orchard := body.orchardBundle
    ironwood := body.ironwoodBundle }

/-- Assemble only from a source-bound body and explicit external digest roles. -/
def assemble (roles : Roles) (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (_bound : Scope.FromBody scope body) : Zcash.Validation.Historical.Transaction :=
  let original := scope.extract
  assembleDigests body admission (roles.transactionId scope.index original)
    (roles.authorizationDigest scope.index original)

/-- Restrict a framed V6 view to its own consumed interval before exposing it
as an occurrence body.  This excludes later block transactions from every
opaque-span read and materialization. -/
def restrictOccurrence (view : V6.View) : V6.View :=
  view.replaceSource { view.cursor with limit := view.stop }

/-- Selection is from the actual supported block occurrence, preserving its
index while restricting the exposed source view to that occurrence. -/
def bodyAt (block : Zcash.Block.Supported.View) (index : Nat) : Option (Scope × Body) :=
  match block.transactions[index]? with
  | some (.v6 view) =>
      let restricted := restrictOccurrence view
      some (Scope.ofView index restricted, fields restricted)
  | _ => none

/-- Failure to select a V6 occurrence is distinct from a source-derived DTO
guard failure. -/
inductive AssembleError where
  | notV6Occurrence
  | guard (error : GuardError)
  deriving DecidableEq, Repr

/-- Guarded assembly starts from the actual indexed block occurrence. -/
def assembleAt (roles : Roles) (block : Zcash.Block.Supported.View) (index : Nat) :
    Except AssembleError Zcash.Validation.Historical.Transaction :=
  match block.transactions[index]? with
  | some (.v6 view) =>
      let restricted := restrictOccurrence view
      let scope := Scope.ofView index restricted
      let body := fields restricted
      match checkAdmission body with
      | .error error => .error (.guard error)
      | .ok admission => .ok (assemble roles scope body admission.down ⟨rfl, rfl, rfl⟩)
  | _ => .error .notV6Occurrence

def AssembledAt (roles : Roles) (block : Zcash.Block.Supported.View) (index : Nat)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  ∃ (roleScope : Scope) (body : Body) (admission : DTOAdmission body)
    (bound : Scope.FromBody roleScope body),
    bodyAt block index = some (roleScope, body) ∧
      transaction = assemble roles roleScope body admission bound

end Zcash.Validation.Historical.V6Projection
