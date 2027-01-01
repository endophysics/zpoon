module

public import Zcash.Runtime.Historical.LocalStartup
public import Zcash.Runtime.Historical.BranchIO
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open JoinSplitPlan

-- Only the decoded constructor matters for this proof; do not reduce the
-- checked parameter artifacts while classifying their returned owners.
attribute [local irreducible] Zcash.Primitives.Groth16.selectedSproutKey Zcash.Primitives.PHGR.selectedKey

/-- The selected hash, state, signature and proof owners of a genuinely
opened local session. No assumption about provider truth is recorded here. -/
structure LocalSelection (check : Zcash.Primitives.Ironwood.Input →
    Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (config : ExecutionConfig) (p : Providers) : Prop where
  selected : p.config = some config
  localHash : p.localHash = true
  state : p.state = AuthorizationMode.covered.state
  action : p.actionMode = .fullLocal
  checkAction : p.checkAction = check
  sprout : p.localSprout = true
  receiptMode : p.receiptMode = .actionFull true
  signatures : p.joinSplitSignatures = some config.signatureMode
  groth16 : p.proofRoute.groth16.mode = config.authorization.sproutGroth16
  phgr : p.proofRoute.phgr.mode = config.authorization.sproutPhgr

private theorem returned_load [Repr ε] {decode : Except ε κ} {make : κ → β} {label : String} {value}
    (r : Returned (JoinSplitProofs.loadDecoded label decode make) value) : ∃ key, value = make key := by
  obtain ⟨_, _, ran⟩ := r
  unfold JoinSplitProofs.loadDecoded at ran
  cases decode with
  | error e => cases ran
  | ok key => exact ⟨key, (EST.Out.ok.inj ran).1.symm⟩

private theorem groth16_mode {mode result} (r : Returned (JoinSplitProofs.initializeRoute mode) result) :
    result.mode = mode := by
  cases mode with
  | native =>
    obtain ⟨_, _, ran⟩ := r
    exact congrArg Groth16Route.mode (EST.Out.ok.inj ran).1.symm
  | standalone =>
    obtain ⟨_, rfl⟩ := returned_load (decode := Zcash.Primitives.Groth16.selectedSproutKey)
      (label := "sprout-groth16-key") (make := Groth16Route.standalone) r
    rfl
  | compare =>
    obtain ⟨_, rfl⟩ := returned_load (decode := Zcash.Primitives.Groth16.selectedSproutKey)
      (label := "sprout-groth16-key") (make := Groth16Route.compare) r
    rfl

private theorem phgr_mode {mode result} (r : Returned (JoinSplitProofs.initializePhgrRoute mode) result) :
    PhgrRoute.mode result = mode := by
  cases mode with
  | native =>
    obtain ⟨_, _, ran⟩ := r
    exact congrArg PhgrRoute.mode (EST.Out.ok.inj ran).1.symm
  | standalone =>
    obtain ⟨_, rfl⟩ := returned_load (decode := Zcash.Primitives.PHGR.selectedKey)
      (label := "sprout-phgr-key") (make := PhgrRoute.standalone) r
    rfl
  | compare =>
    obtain ⟨_, rfl⟩ := returned_load (decode := Zcash.Primitives.PHGR.selectedKey)
      (label := "sprout-phgr-key") (make := PhgrRoute.compare) r
    rfl

theorem createProviders_selected {check config p} (r : Returned (createProviders check config) p) :
    LocalSelection check config p := by
  obtain ⟨s,t,ran⟩ := r
  unfold createProviders at ran
  obtain ⟨_,s₁,_,ran⟩ := returned_bind ran
  obtain ⟨_,s₂,groth,ran⟩ := returned_bind ran
  obtain ⟨_,s₃,phgr,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  have same := (EST.Out.ok.inj ran).1
  subst p
  have gm := groth16_mode ⟨s₁,s₂,groth⟩
  have pm := phgr_mode ⟨s₂,s₃,phgr⟩
  cases config <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,gm,pm⟩

/-- The real IO startup returned the configured owners and the original
certified genesis in a fresh retained controller. -/
theorem startLocal_returned {check config profile raw p c}
    (started : Returned (startLocal check config profile raw) (.ok (p,c))) :
    LocalSelection check config p ∧ ∃ state,
      c = ⟨⟨state, []⟩, 0⟩ ∧ config.checkProfile profile = .ok () ∧ LocalHeader.GenesisSource profile raw state := by
  obtain ⟨s,t,ran⟩ := started
  cases initial : initializeLocal config profile raw with
  | error e =>
    simp only [startLocal, initial] at ran
    cases (EST.Out.ok.inj ran).1
  | ok state =>
    simp only [startLocal, initial] at ran
    obtain ⟨issued,w,ready,done⟩ := returned_bind ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (EST.Out.ok.inj done).1)
    exact ⟨createProviders_selected ⟨s,w,ready⟩, state, rfl, initializeLocal_source initial⟩

end Zcash.Runtime.Historical.BranchProbe
