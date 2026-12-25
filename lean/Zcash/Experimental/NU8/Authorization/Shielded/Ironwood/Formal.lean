import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Coverage
import Zcash.Primitives.Ironwood.PostNu63

namespace Zcash.Experimental.NU8.Authorization.Shielded.Ironwood

open Zcash.Primitives.Ironwood

/-- The selected evidence index and resolved frame are indices of `use`.
SpendAuth and Binding keep their own sites and messages; neither message
is supplied to the SNARK. -/
structure FormalUse {m p plan es u} (use : AcceptedUse m p plan es u) : Prop where
  formal : use.input.Accepted postNu63

theorem AcceptedUse.check_iff {m p plan es u} (use : AcceptedUse m p plan es u) :
    use.input.check use.supported postNu63 = true ↔ FormalUse use := by
  rw [Input.check_iff]
  exact ⟨fun h => ⟨h⟩, fun h => h.formal⟩

/-- Complete consumption is of the authorization inside this V7 envelope,
not of an independently supplied byte vector. -/
theorem FormalUse.consumed {m p plan es u} {use : AcceptedUse m p plan es u}
    (ok : FormalUse use) :
    ∃ ps, (Zcash.Snark.readProof? (postNu63.shape use.input.actions.length)).run
      (u.action.source.body.auth.proof.extract u.tx.cursor.bytes).data.toList = some (ps, []) ∧
      Zcash.Snark.serializeProof ps = (u.action.source.body.auth.proof.extract u.tx.cursor.bytes).data.toList := by
  rw [← use.proof_eq]
  exact ok.formal.canonical

end Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
