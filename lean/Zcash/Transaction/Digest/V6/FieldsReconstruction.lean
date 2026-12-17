module

public import Zcash.Transaction.Digest.V6.Fields
public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
public import Zcash.Transaction.V6.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Fields

open Zcash.Encoding.Fields Zcash.Pools

private def rebuildInputs : List TransparentInputEffect → List ByteArray →
    Option (List Zcash.Transaction.Transparent.Wire.Input)
  | [], [] => some []
  | effect :: effects, script :: scripts =>
      (rebuildInputs effects scripts).map (fun rest =>
        { previousOutput := effect.previousOutput, scriptSig := script, sequence := effect.sequence } :: rest)
  | _, _ => none

private def rebuildSapling (effect : SaplingEffectPayload) (authorization : SaplingAuthorizationPayload) :
    Option Sapling.WireV5.Value :=
  if authorization.spendProofs.length = effect.spends.length ∧
      authorization.spendAuthSigs.length = effect.spends.length ∧
      authorization.outputProofs.length = effect.outputs.length then
    match effect.spends, effect.outputs, effect.balance, authorization.bindingSig, authorization.anchor with
    | [], [], none, none, none =>
        some
          { spends := effect.spends
            outputs := effect.outputs
            balance := none
            anchor := none
            spendProofs := authorization.spendProofs
            spendAuthSigs := authorization.spendAuthSigs
            outputProofs := authorization.outputProofs
            bindingSig := none }
    | [], _ :: _, some balance, some bindingSig, none =>
        some
          { spends := effect.spends
            outputs := effect.outputs
            balance := some balance
            anchor := none
            spendProofs := authorization.spendProofs
            spendAuthSigs := authorization.spendAuthSigs
            outputProofs := authorization.outputProofs
            bindingSig := some bindingSig }
    | _ :: _, _, some balance, some bindingSig, some anchor =>
        some
          { spends := effect.spends
            outputs := effect.outputs
            balance := some balance
            anchor := some anchor
            spendProofs := authorization.spendProofs
            spendAuthSigs := authorization.spendAuthSigs
            outputProofs := authorization.outputProofs
            bindingSig := some bindingSig }
    | _, _, _, _, _ => none
  else none

private def rebuildAction (effect : ActionEffectPayload)
    (authorization : Option ActionAuthorizationPayload) : Option Orchard.WireV5.Value :=
  match effect.actions, effect.tail, authorization with
  | [], none, none => some { actions := [], tail := none }
  | _ :: _, some tail, some authorization =>
      if authorization.actionSigs.length = effect.actions.length then
        some
          { actions := effect.actions
            tail := some
              { flags := tail.flags
                balance := tail.balance
                anchor := authorization.anchor
                proof := authorization.proof
                actionSigs := authorization.actionSigs
                bindingSig := authorization.bindingSig } }
      else none
  | _, _, _ => none

/-- Reconstruct the materialized V6 transaction solely from selected effect and
authorization fields. The canonical V6 writer derives every count, CompactSize
proof length, and conditional tail framing from this value. -/
@[no_expose]
def reconstruct (effect : EffectPayload) (authorization : AuthorizationPayload) :
    Option Zcash.Transaction.V6.Value := do
  let inputs ← rebuildInputs effect.inputs authorization.transparent.scriptSigs
  let sapling ← rebuildSapling effect.sapling authorization.sapling
  let orchard ← rebuildAction effect.orchard authorization.orchard
  let ironwood ← rebuildAction effect.ironwood authorization.ironwood
  pure
    { common :=
        { version := effect.version
          groupId := effect.groupId
          branchId := effect.branchId
          lockTime := effect.lockTime
          expiryHeight := effect.expiryHeight
          inputs := inputs
          outputs := effect.outputs
          sapling := sapling
          orchard := orchard }
      ironwood := ironwood }

/-- Canonical reconstruction uses the V6 writer, never retained source bytes. -/
def reconstructEncoded (effect : EffectPayload) (authorization : AuthorizationPayload) :
    Option ByteArray :=
  (reconstruct effect authorization).bind Zcash.Transaction.V6.encode

private theorem rebuildInputs_projected (bytes : ByteArray)
    (inputs : List Zcash.Transaction.Transparent.Wire.InputView) :
    rebuildInputs
      (inputs.map fun input => ⟨input.previousOutput, input.sequence⟩)
      (inputs.map fun input => input.scriptSig.extract bytes) =
        some (inputs.map (Zcash.Transaction.Transparent.Wire.InputView.materialize bytes)) := by
  induction inputs with
  | nil => rfl
  | cons input inputs induction =>
      simp [rebuildInputs, induction, Zcash.Transaction.Transparent.Wire.InputView.materialize]

private theorem rebuildSapling_value (value : Sapling.WireV5.Value) (valid : value.WellFormed) :
    rebuildSapling
      { spends := value.spends
        outputs := value.outputs
        balance := value.balance }
      { spendProofs := value.spendProofs
        spendAuthSigs := value.spendAuthSigs
        outputProofs := value.outputProofs
        bindingSig := value.bindingSig
        anchor := value.anchor } = some value := by
  cases value with
  | mk spends outputs balance anchor spendProofs spendAuthSigs outputProofs bindingSig =>
    simp only [Sapling.WireV5.Value.WellFormed] at valid
    obtain ⟨_, _, _, _, spendProofLength, spendAuthSigLength, outputProofLength,
      _, _, _, _, _, shape⟩ := valid
    cases spends <;> cases outputs <;> cases balance <;> cases anchor <;> cases bindingSig <;>
      simp [rebuildSapling, spendProofLength, spendAuthSigLength, outputProofLength] at shape ⊢

private theorem rebuildSapling_projected (bytes : ByteArray) (view : Sapling.WireV5.View)
    (valid : (view.materialize bytes).WellFormed) :
    rebuildSapling
      { spends := view.spends.map (Sapling.WireV5.Spend.View.materialize bytes)
        outputs := view.outputs.map (Sapling.WireV5.Output.View.materialize bytes)
        balance := view.balance.map Prod.fst }
      { spendProofs := view.spendProofs.map (·.extract bytes)
        spendAuthSigs := view.spendAuthSigs.map (·.extract bytes)
        outputProofs := view.outputProofs.map (·.extract bytes)
        bindingSig := view.bindingSig.map (·.extract bytes)
        anchor := view.anchor.map Prod.fst } =
      some (view.materialize bytes) := by
  simpa [Sapling.WireV5.View.materialize] using rebuildSapling_value (view.materialize bytes) valid

private theorem rebuildAction_value (value : Orchard.WireV5.Value) (valid : value.WellFormed) :
    rebuildAction
      { actions := value.actions
        tail := value.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }
      (value.tail.map fun tail =>
        { proof := tail.proof
          actionSigs := tail.actionSigs
          bindingSig := tail.bindingSig
          anchor := tail.anchor }) = some value := by
  cases value with
  | mk actions tail =>
    simp only [Orchard.WireV5.Value.WellFormed] at valid
    obtain ⟨_, _, shape⟩ := valid
    cases actions with
    | nil =>
      cases tail <;> simp [rebuildAction] at shape ⊢
    | cons action actions =>
      cases tail with
      | none => simp at shape
      | some tail =>
        have actionSigLength : tail.actionSigs.length = (action :: actions).length :=
          shape.2.2.1
        simp [rebuildAction, actionSigLength]

private theorem rebuildAction_projected (bytes : ByteArray) (view : Orchard.WireV5.View)
    (valid : (view.materialize bytes).WellFormed) :
    rebuildAction
      { actions := view.actions.map (Orchard.WireV5.Action.View.materialize bytes)
        tail := view.tail.map fun tail => ⟨tail.flags, tail.balance⟩ }
      (view.tail.map fun tail =>
        { proof := tail.proof.extract bytes
          actionSigs := tail.actionSigs.map (·.extract bytes)
          bindingSig := tail.bindingSig.extract bytes
          anchor := tail.anchor }) =
      some (view.materialize bytes) := by
  cases tail : view.tail with
  | none =>
      simpa [tail, Orchard.WireV5.View.materialize] using
        rebuildAction_value (view.materialize bytes) valid
  | some tail =>
      simpa [tail, Orchard.WireV5.View.materialize, Orchard.WireV5.Tail.View.materialize] using
        rebuildAction_value (view.materialize bytes) valid

/-- The two field projections reconstruct every materialized V6 value on an
actual V6 source view, including its separately serialized Ironwood component.
All count and length framing is re-derived by the canonical writer. -/
theorem reconstruct_projected {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    reconstruct (effectPayload view) (authorizationPayload view) = some view.materialize := by
  have valid := wire.materialize_wellFormed
  have commonValid := valid.2.1
  have saplingValid : (view.sapling.materialize view.bytes).WellFormed := commonValid.2.2.2.2.2.1
  have orchardValid : (view.orchard.materialize view.bytes).WellFormed := commonValid.2.2.2.2.2.2
  have ironwoodValid : (view.ironwood.materialize view.bytes).WellFormed := valid.2.2
  unfold reconstruct effectPayload authorizationPayload Zcash.Transaction.V6.View.materialize
    Zcash.Transaction.V5.View.materialize
  rw [rebuildInputs_projected, rebuildSapling_projected _ _ saplingValid,
    rebuildAction_projected _ _ orchardValid, rebuildAction_projected _ _ ironwoodValid]
  rfl

/-- Canonical encoding of the reconstructed selected fields is the exact original
V6 interval, via V6's encoder/readback theorem. -/
theorem reconstructEncoded_original {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    reconstructEncoded (effectPayload view) (authorizationPayload view) =
      some (view.span.extract view.bytes) := by
  unfold reconstructEncoded
  rw [reconstruct_projected wire, Option.bind_some]
  exact wire.encode_original

/-- Any witness of the selected-field relation reconstructs the materialized V6
value; the relation has no full-value, view, common-front, or source-byte fallback. -/
theorem Projection.reconstruct {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    {effect : EffectPayload} {authorization : AuthorizationPayload}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (projected : Projection view effect authorization) :
    reconstruct effect authorization = some view.materialize := by
  obtain ⟨rfl, rfl⟩ := projected
  exact reconstruct_projected wire

/-- The same relation composes with V6's exact original-byte encoder theorem. -/
theorem Projection.encode_original {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    {effect : EffectPayload} {authorization : AuthorizationPayload}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (projected : Projection view effect authorization) :
    reconstructEncoded effect authorization = some (view.span.extract view.bytes) := by
  obtain ⟨rfl, rfl⟩ := projected
  exact reconstructEncoded_original wire

end Zcash.Transaction.Digest.V6.Fields
