-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Chain.Historical.Ironwood.LocalAcceptance

open Zcash.Primitives.Ironwood Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection

/-- Use a real success at the concrete staged endpoint. The selected site's
proof is from the returned inventory, and its receipt is for signatures only. -/
example {p backend keys script localSprout c x} {ok : Checked c x}
    (exchanges : LocalProofExchanges p backend)
    (done : validateWithLocalIronwoodM keys backend script localSprout c x = .ok ok) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result)
      (inventory : LocalAuthorization.Inventory LocalDecision.check out.result.checked.scope),
      out.action = some inventory ∧
      (ok.localAction = same ▸ some ⟨LocalDecision.check, inventory⟩) ∧
      (install ok).active.state = out.result.after ∧
      ∀ {site}, site ∈ inventory.val →
        (input site.source site.plan).Accepted postNu63 := by
  obtain ⟨out, same, attached, source⟩ := validateWithLocalIronwoodM_source exchanges done
  obtain ⟨inventory, localProofs, checked⟩ := source.actionPresent (by decide)
  have proofOnly := (LocalAuthorization.runFor_policy (full := false) checked).1
  exact ⟨out, same, inventory, localProofs, by simpa [localProofs] using attached,
    congrArg MixedBlockValidation.Accepted.after same.symm,
    fun {site} member => site.formalPostNu63 (inventory.modern proofOnly member)⟩

/-- The selected winner's fresh suffix is from the retained parent. Its
formal local-use relation uses the same installed result as the worker. -/
example {p keys backend script localSprout s owner}
    (exchanges : LocalProofExchanges p backend)
    (active : RetainedProofs p LocalDecision.check .localOnly keys s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .localOnly keys tip.path)
    (done : (publish (validateWithLocalIronwoodM keys backend script localSprout) s owner).status = .published) :
    let next := (publish (validateWithLocalIronwoodM keys backend script localSprout) s owner).book.current.active
    ∃ tip base fresh, Greatest s.tips s.limits s.current.active tip ∧ Matches next tip.path ∧
      Suffix base fresh next ∧ ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .localOnly keys edge := by
  obtain ⟨_, tip, base, fresh, _, greatest, agrees, _, suffix, _, checked⟩ :=
    publishLocalIronwood exchanges active contenders done
  exact ⟨tip, base, fresh, greatest, agrees, suffix, checked⟩

/-- In full-local mode the candidate's actual installed child and both
local inventories come from one staged result. Every covered Action bundle
has local authorization and no corresponding residual native job. -/
example {p backend keys script localSprout c x} {ok : Checked c x}
    (exchanges : LocalProofExchanges p backend)
    (done : validateWithLocalAuthorizationM (some keys) backend script localSprout c x = .ok ok)
    (parent : Zcash.Validation.Historical.StateInvariant c.active.state) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      (install ok).active.state = out.result.after ∧
      (ok.localAuthorization = same ▸ out.sapling) ∧
      (ok.localAction = same ▸ (out.action.map (⟨LocalDecision.check, ·⟩))) ∧
      out.SaplingChecked (some keys) ∧ out.FullActions x.source.raw (some keys) := by
  obtain ⟨out, same, sapling, action, completed, verified⟩ :=
    validateWithLocalAuthorizationM_completed exchanges done
  exact ⟨out, same, congrArg MixedBlockValidation.Accepted.after same.symm,
    sapling, action, completed.source.sapling, verified parent⟩
