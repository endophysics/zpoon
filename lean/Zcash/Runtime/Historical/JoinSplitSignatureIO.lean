module

public import Zcash.Runtime.Historical.BranchStateIO
public import Zcash.Runtime.Historical.LocalStateWire
public import Zcash.Runtime.Historical.PedersenChecks
public import Zcash.Runtime.Historical.BranchReplay
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- The state owner adds only its own receipts; no signature observation can
be transferred to a different residual row by local state production. -/
theorem withState_signatureAuthorizer {deployment state authorization base}
    (owned : JoinSplitSignatureAuthorizer deployment base) :
    JoinSplitSignatureAuthorizer deployment (withState state authorization base) := by
  intro scope rows calls ran row member observation seen
  cases enabled : state.enabled with
  | false => exact owned scope rows calls (by simpa [withState, enabled] using ran) row member observation seen
  | true =>
    obtain ⟨actual, _, packet, made, issued, woven, same, _⟩ := withState_authorize_returned enabled ran
    exact owned scope rows actual issued row
      (LocalState.Plan.materialize_signature_origin made woven (same ▸ member) seen) observation seen

/-- The Pedersen observer preserves receipts and delegates postflight to the
original authorizer before observing its own completion. -/
theorem withPedersenChecks_authorize_returned {mode profile localSprout selection base scope rows e}
    (ran : Returns ((withPedersenChecks mode profile localSprout selection base).authorize scope rows) e) :
    ∃ calls, Returns (base.authorize scope rows) calls ∧ e.receipts = calls.receipts ∧
      ∀ result, Returns (e.inspect result) () → Returns (calls.inspect result) () := by
  unfold withPedersenChecks at ran
  dsimp only at ran
  obtain ⟨calls, issued, ran⟩ := transport_bind ran
  have preserve {out : Exchanges Transport} (same : out = e) (sameRows : out.receipts = calls.receipts)
      (delegate : ∀ result, Returns (out.inspect result) () → Returns (calls.inspect result) ()) :
      ∃ calls, Returns (base.authorize scope rows) calls ∧ e.receipts = calls.receipts ∧
        ∀ result, Returns (e.inspect result) () → Returns (calls.inspect result) () := by
    cases same
    exact ⟨calls, issued, sameRows, delegate⟩
  cases mode with
  | none =>
    obtain ⟨_, _, ran⟩ := transport_bind ran
    refine preserve (pure_returns ran) rfl ?_
    intro result inspected
    obtain ⟨⟨⟩, returned, _⟩ := transport_bind inspected
    exact returned
  | some selected =>
    dsimp only at ran
    generalize selected.recover scope calls.receipts selection = gate at ran
    obtain ⟨decision, _, _⟩ := gate
    obtain ⟨_, _, ran⟩ := transport_bind ran
    cases decision with
    | error err =>
      obtain ⟨_, _, stopped⟩ := transport_bind ran
      obtain ⟨_, impossible, _⟩ := transport_bind stopped
      obtain ⟨_, _, returned⟩ := impossible
      cases returned
    | ok pass =>
      cases pass
      refine preserve (pure_returns ran) rfl ?_
      intro result inspected
      obtain ⟨⟨⟩, returned, _⟩ := transport_bind inspected
      exact returned

theorem withPedersenChecks_signatureAuthorizer {deployment mode profile localSprout selection base}
    (owned : JoinSplitSignatureAuthorizer deployment base) :
    JoinSplitSignatureAuthorizer deployment (withPedersenChecks mode profile localSprout selection base) := by
  intro scope rows calls ran row member observation seen
  obtain ⟨baseCalls, issued, agreement, _⟩ := withPedersenChecks_authorize_returned ran
  exact owned scope rows baseCalls issued row (agreement ▸ member) observation seen

theorem worker_signatureAuthorizer {p base mode} (selected : p.joinSplitSignatures = some mode)
    (issued : Returned (backend p) base) (equihash : Bool) :
    JoinSplitSignatureAuthorizer mode.deployment
      (withState p.state p.receiptMode (if equihash then withEquihash base else base)) := by
  apply withState_signatureAuthorizer
  have owned := backend_signatureAuthorizer selected issued
  cases equihash
  · exact owned
  · exact withEquihash_signatureAuthorizer owned

theorem replayBackend_signatureAuthorizer {deployment p realize base}
    (owned : JoinSplitSignatureAuthorizer deployment (realize base)) :
    JoinSplitSignatureAuthorizer deployment (replayBackend p realize base) := by
  intro scope rows calls ran
  exact owned scope (replayReceipts p rows) calls ran

end Zcash.Runtime.Historical.BranchProbe
