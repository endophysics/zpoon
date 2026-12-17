module

public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V5.Fields

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools Zcash.Types

/-- The effect-side contribution of a transparent input.  Its script belongs
exclusively to the authorization projection. -/
structure TransparentInputEffect where
  previousOutput : OutPoint
  sequence : UInt32
  deriving DecidableEq

/-- The effect-side fields of the V5 Sapling region. -/
structure SaplingEffectPayload where
  spends : List Sapling.WireV5.Spend.Value
  outputs : List Sapling.WireV5.Output.Value
  balance : Option Int
  anchor : Option Hash32
  deriving DecidableEq

/-- The effect-side fields of a present V5 Orchard tail. -/
structure OrchardEffectTail where
  flags : UInt8
  balance : Int
  anchor : Hash32
  deriving DecidableEq

/-- The effect-side fields of the V5 Orchard region. -/
structure OrchardEffectPayload where
  actions : List Orchard.WireV5.Action.Value
  tail : Option OrchardEffectTail
  deriving DecidableEq

/-- Exactly the fields selected by the V5 effect construction.  This record
contains neither a full transaction/view nor source backing bytes. -/
structure EffectPayload where
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  inputs : List TransparentInputEffect
  outputs : List Zcash.Transaction.Transparent.Wire.Output
  sapling : SaplingEffectPayload
  orchard : OrchardEffectPayload
  deriving DecidableEq

/-- Authorization fields from A.1. -/
structure TransparentAuthorizationPayload where
  scriptSigs : List ByteArray
  deriving DecidableEq

/-- Authorization fields from A.2, grouped by physical field category rather
than interleaved with effect records. -/
structure SaplingAuthorizationPayload where
  spendProofs : List ByteArray
  spendAuthSigs : List ByteArray
  outputProofs : List ByteArray
  bindingSig : Option ByteArray
  deriving DecidableEq

/-- Authorization fields from A.3.  `proof` is the complete opaque proof
payload, without its separately encoded CompactSize length. -/
structure OrchardAuthorizationPayload where
  proof : ByteArray
  actionSigs : List ByteArray
  bindingSig : ByteArray
  deriving DecidableEq

/-- Exactly the fields selected by ZIP 244's authorization construction. -/
structure AuthorizationPayload where
  transparent : TransparentAuthorizationPayload
  sapling : SaplingAuthorizationPayload
  orchard : Option OrchardAuthorizationPayload
  deriving DecidableEq

/-- Project only effect fields from the V5 source view. -/
def effectPayload (view : Zcash.Transaction.V5.View) : EffectPayload where
  version := view.version
  groupId := view.groupId
  branchId := view.branchId
  lockTime := view.lockTime
  expiryHeight := view.expiryHeight
  inputs := view.inputs.map fun input => ⟨input.previousOutput, input.sequence⟩
  outputs := view.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize view.bytes)
  sapling :=
    { spends := view.sapling.spends.map (Sapling.WireV5.Spend.View.materialize view.bytes)
      outputs := view.sapling.outputs.map (Sapling.WireV5.Output.View.materialize view.bytes)
      balance := view.sapling.balance.map Prod.fst
      anchor := view.sapling.anchor.map Prod.fst }
  orchard :=
    { actions := view.orchard.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)
      tail := view.orchard.tail.map fun tail => ⟨tail.flags, tail.balance, tail.anchor⟩ }

/-- Project only authorization fields from the V5 source view. -/
def authorizationPayload (view : Zcash.Transaction.V5.View) : AuthorizationPayload where
  transparent := { scriptSigs := view.inputs.map (fun input => input.scriptSig.extract view.bytes) }
  sapling :=
    { spendProofs := view.sapling.spendProofs.map (·.extract view.bytes)
      spendAuthSigs := view.sapling.spendAuthSigs.map (·.extract view.bytes)
      outputProofs := view.sapling.outputProofs.map (·.extract view.bytes)
      bindingSig := view.sapling.bindingSig.map (·.extract view.bytes) }
  orchard := view.orchard.tail.map fun tail =>
    { proof := tail.proof.extract view.bytes
      actionSigs := tail.actionSigs.map (·.extract view.bytes)
      bindingSig := tail.bindingSig.extract view.bytes }

/-- The source view projects these exact selected field records; neither payload
uses a residual V5 value, source view, or backing array for reconstruction. -/
def Projection (view : Zcash.Transaction.V5.View) (effect : EffectPayload)
    (authorization : AuthorizationPayload) : Prop :=
  effect = effectPayload view ∧ authorization = authorizationPayload view

end Zcash.Transaction.Digest.V5.Fields
