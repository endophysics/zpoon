module

public import Zcash.Experimental.NU8.Acceptance.MixedShielded
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded

open Zcash.Experimental.NU8
open Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256

/-- The historical digest implementation refines the independent source
message relation for either original old-format wire grammar. -/
theorem old_message_source {index r v result}
    (ok : old index r v = .ok result) (wire : v.Wire) :
    ∃ outputs message, previous r = .ok outputs ∧
      v.CommonMessage Model.hash outputs message ∧
      result = .old ⟨index, r, v, outputs, message, pools v⟩ := by
  obtain ⟨outputs, message, previousAt, computed, resultAt⟩ := old_sound ok
  refine ⟨outputs, message, previousAt, ?_, resultAt⟩
  cases v with
  | v5 view =>
    cases h : Zcash.Transaction.SignatureDigest.V5.digest Model.hash view
        (V5SignatureDigest.shieldedContext outputs) with
    | error err => simp [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have eq : digest.raw = message := by
        simpa [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff Model.hash _ wire digest).mp h
  | v6 view =>
    cases h : Zcash.Transaction.SignatureDigest.V6.digest Model.hash view
        (V6SignatureDigest.shieldedContext outputs) with
    | error err => simp [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have eq : digest.raw = message := by
        simpa [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff Model.hash _ wire digest).mp h

end Zcash.Experimental.NU8.Acceptance.MixedShielded
