module

public import Zcash.Runtime.Historical.LocalStartupProofs
import all Zcash.Runtime.Historical.LocalStartup
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- The selected startup also fixes the Script profile, disables challenges,
and loads the local Sapling keys. Parameter authenticity is a separate
opening fact; this record does not postulate successful checks. -/
structure Selection (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (deployment : JoinSplitPlan.Ed25519Deployment) (providers : Providers) : Prop where
  startup : BranchProbe.LocalSelection check (.local deployment) providers
  script : providers.script = ScriptLocal.combined
  challenge : providers.scriptChallenge = none
  sapling : ∃ keys, providers.localSapling = some keys

theorem Selection.ofCreated {check deployment providers}
    (opened : Returned (createProviders check (.local deployment)) providers) :
    Selection check deployment providers := by
  have selected := createProviders_selected opened
  obtain ⟨_, _, ran⟩ := opened
  unfold createProviders at ran
  obtain ⟨keys, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  obtain ⟨_, _, _, ran⟩ := returned_bind ran
  cases (EST.Out.ok.inj ran).1
  exact ⟨selected, rfl, rfl, keys, rfl⟩

theorem Selection.ofStartup {check deployment profile raw providers controller}
    (opened : Returned (startLocal check (.local deployment) profile raw) (.ok (providers, controller))) :
    Selection check deployment providers := by
  obtain ⟨s,t,ran⟩ := opened
  cases initial : initializeLocal (.local deployment) profile raw with
  | error e =>
    simp only [startLocal, initial] at ran
    cases (EST.Out.ok.inj ran).1
  | ok state =>
    simp only [startLocal, initial] at ran
    obtain ⟨actual,w,created,done⟩ := returned_bind ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (EST.Out.ok.inj done).1)
    exact .ofCreated ⟨s,w,created⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
