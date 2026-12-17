module

public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Fields

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools Zcash.Types

/-- The effect-side contribution of a transparent input. Its script belongs
exclusively to the authorization projection. -/
structure TransparentInputEffect where
  previousOutput : OutPoint
  sequence : UInt32
  deriving DecidableEq

/-- The effect-side fields of the V6 Sapling region. The shared anchor is an
authorization field in V6, not an effect field. -/
structure SaplingEffectPayload where
  spends : List Sapling.WireV5.Spend.Value
  outputs : List Sapling.WireV5.Output.Value
  balance : Option Int
  deriving DecidableEq

/-- The effect-side fields of one present V6 action-pool tail. Its anchor is
kept with that pool's authorization data. -/
structure ActionEffectTail where
  flags : UInt8
  balance : Int
  deriving DecidableEq

/-- The effect-side fields of an independently named V6 action pool. -/
structure ActionEffectPayload where
  actions : List Orchard.WireV5.Action.Value
  tail : Option ActionEffectTail
  deriving DecidableEq

/-- Exactly the fields selected by the V6 effect construction. The original
five header words, including the branch used by root personalizations, remain
explicit; this is not a V5 selector nor a retained physical front. -/
structure EffectPayload where
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  inputs : List TransparentInputEffect
  outputs : List Zcash.Transaction.Transparent.Wire.Output
  sapling : SaplingEffectPayload
  orchard : ActionEffectPayload
  ironwood : ActionEffectPayload
  deriving DecidableEq

/-- Authorization fields from A.1. -/
structure TransparentAuthorizationPayload where
  scriptSigs : List ByteArray
  deriving DecidableEq

/-- Authorization fields from V6 Sapling. The shared anchor is present exactly
when Sapling spends are present, and occurs after the binding signature in the
authorization message. -/
structure SaplingAuthorizationPayload where
  spendProofs : List ByteArray
  spendAuthSigs : List ByteArray
  outputProofs : List ByteArray
  bindingSig : Option ByteArray
  anchor : Option Hash32
  deriving DecidableEq

/-- Authorization fields for one V6 action pool. `proof` is the complete opaque
aggregate-proof payload, with neither its CompactSize length nor action count.
The anchor is deliberately separate from the effect payload. -/
structure ActionAuthorizationPayload where
  proof : ByteArray
  actionSigs : List ByteArray
  bindingSig : ByteArray
  anchor : Hash32
  deriving DecidableEq

/-- Exactly the fields selected by V6's authorization construction. Orchard and
Ironwood remain distinct fields even when their raw contents happen to agree. -/
structure AuthorizationPayload where
  transparent : TransparentAuthorizationPayload
  sapling : SaplingAuthorizationPayload
  orchard : Option ActionAuthorizationPayload
  ironwood : Option ActionAuthorizationPayload
  deriving DecidableEq

/-- Select the V6 effect fields from a materialized physical value. This is a
one-way projection: the returned payload does not retain the value or a V5
front. -/
def effectPayloadValue (value : Zcash.Transaction.V6.Value) : EffectPayload where
  version := value.common.version
  groupId := value.common.groupId
  branchId := value.common.branchId
  lockTime := value.common.lockTime
  expiryHeight := value.common.expiryHeight
  inputs := value.common.inputs.map fun input => ⟨input.previousOutput, input.sequence⟩
  outputs := value.common.outputs
  sapling :=
    { spends := value.common.sapling.spends
      outputs := value.common.sapling.outputs
      balance := value.common.sapling.balance }
  orchard :=
    { actions := value.common.orchard.actions
      tail := value.common.orchard.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }
  ironwood :=
    { actions := value.ironwood.actions
      tail := value.ironwood.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }

/-- Select the V6 authorization fields from a materialized physical value.
Anchors remain in this authorization-only projection. -/
def authorizationPayloadValue (value : Zcash.Transaction.V6.Value) : AuthorizationPayload where
  transparent := { scriptSigs := value.common.inputs.map (·.scriptSig) }
  sapling :=
    { spendProofs := value.common.sapling.spendProofs
      spendAuthSigs := value.common.sapling.spendAuthSigs
      outputProofs := value.common.sapling.outputProofs
      bindingSig := value.common.sapling.bindingSig
      anchor := value.common.sapling.anchor }
  orchard := value.common.orchard.tail.map fun tail =>
    { proof := tail.proof
      actionSigs := tail.actionSigs
      bindingSig := tail.bindingSig
      anchor := tail.anchor }
  ironwood := value.ironwood.tail.map fun tail =>
    { proof := tail.proof
      actionSigs := tail.actionSigs
      bindingSig := tail.bindingSig
      anchor := tail.anchor }

/-- Project only effect fields from the V6 source view. -/
def effectPayload (view : Zcash.Transaction.V6.View) : EffectPayload where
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
      balance := view.sapling.balance.map Prod.fst }
  orchard :=
    { actions := view.orchard.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)
      tail := view.orchard.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }
  ironwood :=
    { actions := view.ironwood.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)
      tail := view.ironwood.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }

/-- The source effect projection is exactly the selected projection of its
materialized value. -/
theorem effectPayload_materialize (view : Zcash.Transaction.V6.View) :
    effectPayload view = effectPayloadValue view.materialize := by
  simp [effectPayload, effectPayloadValue, Zcash.Transaction.V6.View.materialize,
    Zcash.Transaction.V6.View.version, Zcash.Transaction.V6.View.groupId,
    Zcash.Transaction.V6.View.branchId, Zcash.Transaction.V6.View.lockTime,
    Zcash.Transaction.V6.View.expiryHeight, Zcash.Transaction.V6.View.inputs,
    Zcash.Transaction.V6.View.outputs, Zcash.Transaction.V6.View.sapling,
    Zcash.Transaction.V6.View.orchard, Zcash.Transaction.V6.View.cursor, Zcash.Transaction.V6.View.bytes,
    Zcash.Transaction.V5.View.materialize, Zcash.Transaction.V5.View.bytes,
    Zcash.Transaction.Transparent.Wire.InputView.materialize,
    Sapling.WireV5.View.materialize, Orchard.WireV5.View.materialize,
    Orchard.WireV5.Tail.View.materialize, List.map_map, Function.comp_def]

/-- Project only authorization fields from the V6 source view. -/
def authorizationPayload (view : Zcash.Transaction.V6.View) : AuthorizationPayload where
  transparent := { scriptSigs := view.inputs.map (fun input => input.scriptSig.extract view.bytes) }
  sapling :=
    { spendProofs := view.sapling.spendProofs.map (·.extract view.bytes)
      spendAuthSigs := view.sapling.spendAuthSigs.map (·.extract view.bytes)
      outputProofs := view.sapling.outputProofs.map (·.extract view.bytes)
      bindingSig := view.sapling.bindingSig.map (·.extract view.bytes)
      anchor := view.sapling.anchor.map Prod.fst }
  orchard := view.orchard.tail.map fun tail =>
    { proof := tail.proof.extract view.bytes
      actionSigs := tail.actionSigs.map (·.extract view.bytes)
      bindingSig := tail.bindingSig.extract view.bytes
      anchor := tail.anchor }
  ironwood := view.ironwood.tail.map fun tail =>
    { proof := tail.proof.extract view.bytes
      actionSigs := tail.actionSigs.map (·.extract view.bytes)
      bindingSig := tail.bindingSig.extract view.bytes
      anchor := tail.anchor }

/-- The source authorization projection is exactly the selected projection of
its materialized value. -/
theorem authorizationPayload_materialize (view : Zcash.Transaction.V6.View) :
    authorizationPayload view = authorizationPayloadValue view.materialize := by
  simp [authorizationPayload, authorizationPayloadValue, Zcash.Transaction.V6.View.materialize,
    Zcash.Transaction.V6.View.inputs, Zcash.Transaction.V6.View.sapling,
    Zcash.Transaction.V6.View.orchard, Zcash.Transaction.V6.View.cursor, Zcash.Transaction.V6.View.bytes,
    Zcash.Transaction.V5.View.materialize, Zcash.Transaction.V5.View.bytes,
    Zcash.Transaction.Transparent.Wire.InputView.materialize,
    Sapling.WireV5.View.materialize, Orchard.WireV5.View.materialize,
    Orchard.WireV5.Tail.View.materialize, List.map_map, Function.comp_def]

/-- The source view projects these exact selected field records; neither payload
uses a residual V6 value, V6 view, V5 common front, or backing array for
reconstruction. -/
def Projection (view : Zcash.Transaction.V6.View) (effect : EffectPayload)
    (authorization : AuthorizationPayload) : Prop :=
  effect = effectPayload view ∧ authorization = authorizationPayload view

/-- The original V6 header words and all shielded effect fields. Transparent
inputs and outputs are intentionally absent: their mode-specific commitments
are governed by the signing context rather than this shared source projection. -/
structure OriginalHeaderShieldedEffectPayload where
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  sapling : SaplingEffectPayload
  orchard : ActionEffectPayload
  ironwood : ActionEffectPayload
  deriving DecidableEq

/-- Forget only the transparent effect fields from a complete V6 effect
projection. This keeps the original header and each named shielded pool,
including Ironwood. -/
def originalHeaderShieldedEffectPayloadOf (payload : EffectPayload) :
    OriginalHeaderShieldedEffectPayload where
  version := payload.version
  groupId := payload.groupId
  branchId := payload.branchId
  lockTime := payload.lockTime
  expiryHeight := payload.expiryHeight
  sapling := payload.sapling
  orchard := payload.orchard
  ironwood := payload.ironwood

/-- Project the source fields which must remain unchanged across transparent
mode variation. It reads only the original header and shielded fields, so no
transparent input or output projection is constructed and discarded. -/
def originalHeaderShieldedEffectPayload (view : Zcash.Transaction.V6.View) :
    OriginalHeaderShieldedEffectPayload where
  version := view.version
  groupId := view.groupId
  branchId := view.branchId
  lockTime := view.lockTime
  expiryHeight := view.expiryHeight
  sapling :=
    { spends := view.sapling.spends.map (Sapling.WireV5.Spend.View.materialize view.bytes)
      outputs := view.sapling.outputs.map (Sapling.WireV5.Output.View.materialize view.bytes)
      balance := view.sapling.balance.map Prod.fst }
  orchard :=
    { actions := view.orchard.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)
      tail := view.orchard.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }
  ironwood :=
    { actions := view.ironwood.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)
      tail := view.ironwood.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }

/-- The original header and every shielded source effect agree. This relation
does not constrain either transparent input or output payload. -/
def OriginalHeaderShieldedEffectAgreement (left right : Zcash.Transaction.V6.View) : Prop :=
  originalHeaderShieldedEffectPayload left = originalHeaderShieldedEffectPayload right

/-- The source relation is executable because it is equality of finite
selected source records. -/
instance (left right : Zcash.Transaction.V6.View) :
    Decidable (OriginalHeaderShieldedEffectAgreement left right) := by
  unfold OriginalHeaderShieldedEffectAgreement
  infer_instance

/-- The direct source projection is definitionally the shielded/header slice
of `effectPayload`; this bridge is for proof reuse, not runtime projection. -/
theorem originalHeaderShieldedEffectPayload_eq_effectPayload
    (view : Zcash.Transaction.V6.View) :
    originalHeaderShieldedEffectPayload view =
      originalHeaderShieldedEffectPayloadOf (effectPayload view) := rfl

/-- Full selected-effect equality implies the smaller source relation used by
transparent hash-mode invariance. -/
theorem originalHeaderShieldedEffectAgreement_of_effectPayload
    {left right : Zcash.Transaction.V6.View} (same : effectPayload left = effectPayload right) :
    OriginalHeaderShieldedEffectAgreement left right := by
  unfold OriginalHeaderShieldedEffectAgreement
  rw [originalHeaderShieldedEffectPayload_eq_effectPayload,
    originalHeaderShieldedEffectPayload_eq_effectPayload]
  exact congrArg originalHeaderShieldedEffectPayloadOf same

end Zcash.Transaction.Digest.V6.Fields
