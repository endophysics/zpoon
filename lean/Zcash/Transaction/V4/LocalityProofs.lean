module

public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Pools.Sapling.WireV4.Proofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.LocalityProofs
public import Zcash.Transaction.V4.Proofs

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- Transport every V4 source field and opaque range to an agreeing replacement
cursor while retaining all source coordinates. -/
private theorem ViewWireSpec.transport {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterEnvelope, envelope, selected, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, afterAuthorization, inputs, outputs, lockTime, expiryStart,
    expiry, balanceStart, balance, spends, saplingOutputs, joinSplits, authorization, binding⟩
  obtain ⟨lockRaw, lockLE, lockEq⟩ := lockTime.raw_eq_toNat
  obtain ⟨expiryRaw, expiryLE, expiryEq⟩ := expiry.raw_eq_toNat
  have envelopeAdvance := envelope.advances
  have inputAdvance := inputs.advances Transparent.Wire.inputWireMinimum
  have outputAdvance := outputs.advances Transparent.Wire.outputWireMinimum
  have lockAdvance := lockLE.1.advances
  have expiryAdvance := expiryLE.1.advances
  have balanceAdvance := balance.1.advances
  have spendsAdvance := spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum
  have saplingOutputsAdvance := saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum
  have joinSplitsAdvance := joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorization
  have bindingAdvance := binding.advances
    (authorizationAdvance.nextValid (joinSplitsAdvance.nextValid joinSplitsAdvance.1))
  have afterAuthorizationToEnd := bindingAdvance.position_le
  have afterJoinSplitsToEnd := Nat.le_trans authorizationAdvance.position_le afterAuthorizationToEnd
  have afterSaplingOutputsToEnd := Nat.le_trans joinSplitsAdvance.position_le afterJoinSplitsToEnd
  have afterSpendsToEnd := Nat.le_trans saplingOutputsAdvance.position_le afterSaplingOutputsToEnd
  have afterBalanceToEnd := Nat.le_trans spendsAdvance.position_le afterSpendsToEnd
  have afterExpiryToEnd := Nat.le_trans balanceAdvance.position_le afterBalanceToEnd
  have afterLockToEnd := Nat.le_trans expiryAdvance.position_le afterExpiryToEnd
  have afterOutputsToEnd := Nat.le_trans lockAdvance.position_le afterLockToEnd
  have afterInputsToEnd := Nat.le_trans outputAdvance.position_le afterOutputsToEnd
  have afterEnvelopeToEnd : afterEnvelope.position ≤ next.position :=
    Nat.le_trans inputAdvance.position_le afterInputsToEnd
  obtain ⟨envelopeFrame, rest⟩ := frame.split envelopeAdvance afterEnvelopeToEnd
  obtain ⟨inputFrame, rest⟩ := rest.split inputAdvance afterInputsToEnd
  obtain ⟨outputFrame, rest⟩ := rest.split outputAdvance afterOutputsToEnd
  obtain ⟨lockFrame, rest⟩ := rest.split lockAdvance afterLockToEnd
  obtain ⟨expiryFrame, rest⟩ := rest.split expiryAdvance afterExpiryToEnd
  obtain ⟨balanceFrame, rest⟩ := rest.split balanceAdvance afterBalanceToEnd
  obtain ⟨spendsFrame, rest⟩ := rest.split spendsAdvance afterSpendsToEnd
  obtain ⟨saplingOutputsFrame, rest⟩ := rest.split saplingOutputsAdvance afterSaplingOutputsToEnd
  obtain ⟨joinSplitsFrame, rest⟩ := rest.split joinSplitsAdvance afterJoinSplitsToEnd
  obtain ⟨authorizationFrame, bindingFrame⟩ :=
    rest.split authorizationAdvance afterAuthorizationToEnd
  have envelopeMoved : Envelope.ViewWireSpec replacement
      ⟨⟨replacement.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩
      { replacement with position := afterEnvelope.position } := by
    simpa only [frame.start_eq] using envelope.replace_source envelopeFrame
  refine ⟨⟨rfl, startEq.trans frame.start_eq.symm, stopEq, _,
    envelopeMoved, selected, ⟨_, _, _, _, _, _, _, _, _,
      inputs.replace_source Transparent.Wire.inputWireMinimum
        Transparent.Wire.InputWireSpec.replace_source inputFrame,
      outputs.replace_source Transparent.Wire.outputWireMinimum
        Transparent.Wire.OutputWireSpec.replace_source outputFrame,
      lockTime.replace_source lockFrame, expiryStart, expiry.replace_source expiryFrame,
      balanceStart, balance.replace_source balanceFrame,
      spends.replace_source Zcash.Pools.Sapling.WireV4.Spend.elementMinimum
        Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec.replace_source spendsFrame,
      saplingOutputs.replace_source Zcash.Pools.Sapling.WireV4.Output.elementMinimum
        Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec.replace_source saplingOutputsFrame,
      joinSplits.replace_source Zcash.Pools.Sprout.Groth16Wire.elementMinimum
        Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec.replace_source joinSplitsFrame,
      authorization.replace_source authorizationFrame,
      binding.replace_source bindingFrame⟩⟩, ?_⟩
  have inputsSame := inputs.materialize_replace_source Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.InputWireSpec.materialize_replace_source inputFrame
  have outputsSame := outputs.materialize_replace_source Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.OutputWireSpec.materialize_replace_source outputFrame
  have spendsSame := spends.materialize_replace_source Zcash.Pools.Sapling.WireV4.Spend.elementMinimum
    Zcash.Pools.Sapling.WireV4.Spend.View.materialize
    Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec.materialize_replace_source spendsFrame
  have saplingOutputsSame := saplingOutputs.materialize_replace_source
    Zcash.Pools.Sapling.WireV4.Output.elementMinimum Zcash.Pools.Sapling.WireV4.Output.View.materialize
    Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec.materialize_replace_source saplingOutputsFrame
  have joinSplitsSame := joinSplits.materialize_replace_source Zcash.Pools.Sprout.Groth16Wire.elementMinimum
    Zcash.Pools.Sprout.Groth16Wire.View.materialize
    Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec.materialize_replace_source joinSplitsFrame
  have authSame := authorization.materialize_replace_source authorizationFrame
  have bindingSame := binding.materialize_replace_source bindingFrame
  simp only [View.materialize, View.bytes, View.replaceSource, cursorEq]
  rw [inputsSame, outputsSame, spendsSame, saplingOutputsSame, joinSplitsSame, authSame, bindingSame]
  simp only [authorizationAdvance.2.1, joinSplitsAdvance.2.1, saplingOutputsAdvance.2.1,
    spendsAdvance.2.1, balanceAdvance.2.1, expiryAdvance.2.1, lockAdvance.2.1,
    outputAdvance.2.1, inputAdvance.2.1, envelopeAdvance.2.1]

/-- Transport the independently specified V4 source ranges without changing
coordinates, including Sapling, Groth16, and both conditional tails. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } :=
  (source.transport frame).1

/-- Materialized V4 fields are invariant under an agreeing replacement of the
transaction interval. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    (view.replaceSource replacement).materialize = view.materialize :=
  (source.transport frame).2

/-- Default prefix decoding depends only on its consumed source interval at the
same start, including nonzero cursor starts. -/
theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  obtain ⟨wire, same⟩ := source.transport frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, same⟩

/-- Restrict an agreeing replacement to the original endpoint for exact V4
framing while preserving the materialized transaction. -/
theorem decodeExact_restrict_to_prefix {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (view.replaceSource exactCursor) ∧
      (view.replaceSource exactCursor).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  have restricted : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ source.advances.position_le, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  obtain ⟨wire, same⟩ := source.transport restricted
  exact ⟨(decodeExact_view_iff _ _).2 wire, same⟩

/-- An agreeing buffer may retain a suffix for a following transaction; prefix
framing remains local while exact framing rejects that suffix. -/
theorem decodePrefix_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, sameValue⟩ := decodePrefix_locality decoded frame
  exact ⟨samePrefix, sameValue,
    decodeExact_rejects_trailing _ _ _ samePrefix (Nat.ne_of_lt trailing)⟩

end Zcash.Transaction.V4
