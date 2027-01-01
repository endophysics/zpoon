-- The selected Action verifier and its publication certificates are opt-in.
import Zcash.Chain.Historical.SourceAuthority
import Zcash.Runtime.Historical.StatePublication
import Zcash.Runtime.Historical.WorkerConcreteCompletion
import Zcash.Runtime.Historical.WorkerPreparationResources
import Zcash.Runtime.Historical.WorkerInventory
import Zcash.Runtime.Historical.WorkerPhgr

namespace Zcash.Runtime.Historical.BranchProbe.WorkerLocalExecution

open WorkerPreparation WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives

/-- The selected pure interpretations of the four in-process producers.
These are not a table of trusted receipts or a separate validator. -/
def interpretations : Interpreters :=
  ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩

/-- Only selector and interpretation equalities. There is no field claiming
that a reply is valid, a provider available, or a worker successful. -/
structure LocalSelection (p : Interpreters) (providers : Providers) : Prop where
  localHash : providers.localHash = true
  trees : providers.state.trees = true
  verdicts : providers.state.verdicts = true
  mode : providers.actionMode = .fullLocal
  verifier : providers.checkAction = LocalDecision.check
  sha : p.sha = Sha256.hash
  blake : p.blake = Blake2b256.hash
  sinsemilla : p.sinsemilla = Sinsemilla.tree
  pedersen : p.pedersen = Pedersen.Protocol.tree

/-- A returned startup with the built-in Action verifier selects these
interpretations without additional backend assertions. -/
theorem LocalSelection.ofStartup {config providers}
    (started : BranchProbe.LocalSelection LocalDecision.check config providers) :
    LocalSelection interpretations providers :=
  ⟨started.localHash, by simp [started.state, AuthorizationMode.covered],
    by simp [started.state, AuthorizationMode.covered], started.action,
    started.checkAction, rfl, rfl, rfl, rfl⟩

/-- Compute the existing publication laws from the chosen local producers.
The resource law is read out of the actual preflight, not assumed for an
arbitrary plan. The same derivation works for fresh retained replay. -/
theorem configuredLocalIO {p providers} (selected : LocalSelection p providers)
    (equihash replay : Bool) :
    LocalIOExchanges p providers (configured providers equihash replay) .fullLocal := by
  refine ⟨selected.mode, by decide, selected.verifier,
    fun _ _ ran => MixedBlockCommitments.Staged.preflight_resources ran, ?_, ?_⟩
  · intro b issued
    exact ((issuedLocalDigests selected.localHash selected.sha selected.blake issued).configured
      providers equihash replay).replies
  · intro b issued scope rows calls ran
    exact configuredCompletionReplies (issuedLocalDigests selected.localHash selected.sha selected.blake issued)
      selected.blake selected.sinsemilla selected.pedersen selected.trees selected.verdicts issued ran

theorem configuredStateAuthorizer {providers b equihash replay} (enabled : providers.state.enabled = true) :
    StateAuthorizer providers.state providers.receiptMode (configured providers equihash replay b) := by
  intro scope rows calls ran
  rw [configuredCall] at ran
  exact withState_authorizer enabled scope _ calls (selectedState_returned ran)

/-- Read the original prepared bytes, authorization, and installed state
from the same worker return. The child index remains the actual parent and
candidate and is unchanged when invoked under the retained replay wrapper. -/
theorem configured_attempt {p providers equihash replay limit c input} {ok : Checked c input}
    (selected : LocalSelection p providers) (sprout : providers.localSprout = true)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) c input) (.ok ok)) :
    LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling (recorded ok) ∧
      LocalStateObserved p providers.state providers.receiptMode (recorded ok) := by
  have enabled : providers.state.enabled = true := by simp [LocalState.Mode.enabled, selected.trees]
  exact attemptWith_state_local (configuredLocalIO selected equihash replay)
    (fun _ => configuredStateAuthorizer enabled) (fun _ => sprout) ran

open Zcash.Chain.Historical.Selection WorkerPublication in
/-- Derive the selected retained publication from its actual spool-wrapped
return. Both state and authorization are on the newly issued suffix with
the original replacement inputs, not the contender's earlier proof records. -/
theorem configured_retained {p providers equihash limit context spool failed book key result}
    (selection : LocalSelection p providers) (sprout : providers.localSprout = true)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (ran : Returned
      (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        limit book key) result)
    (published : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧
      ∀ e ∈ fresh, LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling e ∧
        LocalStateObserved p providers.state providers.receiptMode e := by
  obtain ⟨tip,base,fresh,picked,owned,matched,cut,suffix,sources,seen,progress⟩ :=
    publishM_returned (observed := fun e =>
      LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling e ∧
        LocalStateObserved p providers.state providers.receiptMode e)
      (fun _ _ _ done => configured_attempt (equihash := equihash) (replay := true)
        selection sprout (persistAttempt_readback done)) ran published
  exact ⟨tip,base,fresh,owned,greatest_of_eligible_work (fun t mem => (contenders t mem).work)
    (nomination picked).1,matched,cut,suffix,sources,progress,seen⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerLocalExecution
