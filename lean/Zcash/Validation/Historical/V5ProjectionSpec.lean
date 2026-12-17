module

public import Zcash.Block.Supported.Spec
public import Zcash.Transaction.Historical
public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Validation.Historical.V5Projection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction
open Zcash.Types

/-- The ID-free, lossless contextual body. Opaque fields remain spans into `bytes`. -/
structure Body where
  bytes : ByteArray
  span : Span
  size : Nat
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  inputs : List Transparent.Wire.InputView
  outputs : List Transparent.Wire.OutputView
  sapling : Zcash.Pools.Sapling.WireV5.View
  orchard : Zcash.Pools.Orchard.WireV5.View
  sprout : List Zcash.Pools.Sprout.JoinSplit
  ironwood : Option Zcash.Pools.Orchard.Historical.Bundle

/-- Preserve every field from the V5 view without introducing an identity or
native typed-record interpretation. -/
def fields (view : V5.View) : Body where
  bytes := view.bytes
  span := view.span
  size := view.span.length
  version := view.version
  groupId := view.groupId
  branchId := view.branchId
  lockTime := view.lockTime
  expiryHeight := view.expiryHeight
  inputs := view.inputs
  outputs := view.outputs
  sapling := view.sapling
  orchard := view.orchard
  sprout := []
  ironwood := none

namespace OrchardFlags

def enableSpends (flags : UInt8) : Bool := decide (flags.toNat % 2 = 1)
def enableOutputs (flags : UInt8) : Bool := decide (flags.toNat / 2 % 2 = 1)
end OrchardFlags

namespace Body

def orchardFlags (body : Body) : Option UInt8 := body.orchard.tail.map (·.flags)
def orchardEnableSpends (body : Body) : Option Bool := body.orchardFlags.map OrchardFlags.enableSpends
def orchardEnableOutputs (body : Body) : Option Bool := body.orchardFlags.map OrchardFlags.enableOutputs
def orchardProofLength (body : Body) : Option Nat := body.orchard.tail.map (fun tail => tail.proof.length)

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

def orchardBundle (body : Body) : Option Zcash.Pools.Orchard.Historical.Bundle :=
  body.orchard.tail.map fun tail =>
    { enableSpends := OrchardFlags.enableSpends tail.flags
      enableOutputs := OrchardFlags.enableOutputs tail.flags
      valueBalance := tail.balance
      anchor := tail.anchor
      actions := body.orchard.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }
      proofLength := tail.proof.length
      enableCrossAddress := false }
end Body

structure Scope where
  bytes : ByteArray
  start : Nat
  stop : Nat
  index : Nat

namespace Scope

def extract (scope : Scope) : ByteArray := scope.bytes.extract scope.start scope.stop
def ofView (index : Nat) (view : V5.View) : Scope :=
  { bytes := view.bytes, start := view.span.start, stop := view.span.stop, index }
def FromBody (scope : Scope) (body : Body) : Prop :=
  scope.bytes = body.bytes ∧ scope.start = body.span.start ∧ scope.stop = body.span.stop
end Scope

/-- The two external roles receive the occurrence index and only its original
transaction bytes, never the surrounding backing buffer. -/
structure Roles where
  transactionId : Nat → ByteArray → Hash32
  authorizationDigest : Nat → ByteArray → Hash32

def SourceAt (scope : Scope) (view : V5.View) (body : Body) : Prop :=
  Scope.FromBody scope body ∧ V5.ViewWireSpec view.cursor view view.next ∧ body = fields view

def ExactSource (cursor : Cursor) (body : Body) : Prop :=
  ∃ view, V5.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧ body = fields view

/-- Field admission only: no proof verification, money-range, or canonical proof-length claim. -/
structure DTOAdmission (body : Body) : Prop where
  outputsBounded : body.outputs.length ≤ UInt32.size
  orchardFlags : ∀ tail, body.orchard.tail = some tail → tail.flags.toNat < 4
  saplingNoAnchorEmpty : body.sapling.anchor = none → body.sapling.spends = []

def assemble (roles : Roles) (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (_bound : Scope.FromBody scope body) :
    Zcash.Validation.Historical.Transaction :=
  let original := scope.extract
  { hash := roles.transactionId scope.index original
    version := Int.ofNat body.version.raw
    overwintered := body.version.overwintered
    versionGroupId := body.groupId.toNat
    expiryHeight := body.expiryHeight.toNat
    rawSize := body.size
    lockTime := body.lockTime.toNat
    inputs := body.transparentInputs
    outputs := body.transparentOutputs
    outputsBounded := by simpa [Body.transparentOutputs] using admission.outputsBounded
    joinSplits := []
    saplingBalance := body.saplingBalance
    saplingSpends := body.saplingSpends.getD []
    saplingCommitments := body.saplingCommitments
    consensusBranchId := some body.branchId.toNat
    authDigest := some (roles.authorizationDigest scope.index original)
    orchard := body.orchardBundle
    ironwood := none }

def bodyAt (block : Zcash.Block.Supported.View) (index : Nat) : Option (Scope × Body) :=
  match block.transactions[index]? with
  | some (.v5 view) => some (Scope.ofView index view, fields view)
  | _ => none

def AssembledAt (roles : Roles) (block : Zcash.Block.Supported.View) (index : Nat)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  ∃ (roleScope : Scope) (body : Body) (admission : DTOAdmission body)
    (bound : Scope.FromBody roleScope body),
    bodyAt block index = some (roleScope, body) ∧
      transaction = assemble roles roleScope body admission bound

end Zcash.Validation.Historical.V5Projection
