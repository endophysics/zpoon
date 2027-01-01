module

public import Zcash.Chain.Historical.BranchSourceProofs
public import Zcash.Runtime.Historical.WorkerServed
public import Zcash.Chain.Historical.Monetary

@[expose] public section

namespace Downstream.Branch

open Zcash.Chain.Historical.Branch
open Zcash.Primitives.Historical

/-- The caller names retained edges, not post-states. Even an unavailable
cut retires the session's pending generation without publishing a prefix. -/
def replace (p : Interpreters) (c : Controller) (ids : List Nat) (blocks : List Candidate) : Outcome :=
  match selectHandles c.generation c.active.records ids with
  | .error e => ⟨retire c, some e, 0⟩
  | .ok keys => switchBranch p c keys blocks

theorem current_history {p ids blocks} {c : Controller} (history : Certified p c.active)
    (ok : (replace p c ids blocks).failure = none) :
    Certified p (replace p c ids blocks).published.active := by
  unfold replace at ok ⊢
  split at ok
  · contradiction
  · exact (switch_success (validate_refines p) (c := c) (blocks := blocks) history ok).1

/-- The selected common cut inherits the old certificate. Only newly
installed occurrences require projection and native-provider premises. -/
theorem replace_fullSource {p ids blocks primitives} {c : Controller}
    (history : Certified p c.active) (source : FullSource primitives c.active)
    (ok : (replace p c ids blocks).failure = none)
    (residual : ∀ edge ∈ (replace p c ids blocks).published.active.records.take blocks.length,
      SourceResidual primitives edge) :
    Certified p (replace p c ids blocks).published.active ∧
    FullSource primitives (replace p c ids blocks).published.active ∧
    Zcash.Chain.Historical.SourceAcceptedHistory primitives
      (replace p c ids blocks).published.active.state := by
  cases h : selectHandles c.generation c.active.records ids <;> simp only [replace, h] at ok residual ⊢
  · contradiction
  · obtain ⟨_, _, _, _, _, _, _, _, _, certified, full, accepted, _⟩ :=
      switch_fullSource (validate_refines p) history source ok residual
    exact ⟨certified, full, accepted⟩

/-- Detaching without replacement needs no new native or projection evidence. -/
theorem replace_empty_fullSource {p ids primitives} {c : Controller}
    (history : Certified p c.active) (source : FullSource primitives c.active)
    (ok : (replace p c ids []).failure = none) :
    FullSource primitives (replace p c ids []).published.active := by
  exact (replace_fullSource history source ok (by intro edge member; simp at member)).2.1

/-- An unavailable cut or failed replacement retains the original certificate. -/
theorem replace_failed_fullSource {p ids blocks primitives} {c : Controller}
    (source : FullSource primitives c.active)
    (failed : (replace p c ids blocks).failure ≠ none) :
    FullSource primitives (replace p c ids blocks).published.active := by
  cases h : selectHandles c.generation c.active.records ids <;> simp only [replace, h] at failed ⊢
  · exact source
  · exact switch_failed_fullSource source failed

open Zcash.Chain.Historical.Selection Zcash.Chain.Historical.Monetary
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Runtime.Historical.BranchProbe.WorkerPublication

/-- The CLI uses this same actor with the pinned Action checker. INIT has
only the configured profile; the root and every candidate use original bytes.
This variant retains PHGR and JoinSplit signatures when present. -/
def validateLocal (check : Zcash.Primitives.Ironwood.Input →
    Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (sha blake native init genesis : System.FilePath) : IO UInt32 :=
  run check [sha.toString, blake.toString, native.toString, init.toString, "local", "--local-validator", genesis.toString]

def localRoot := Zcash.Validation.Historical.LocalHeader.initializeGenesis

/-- A downstream client can follow a sealed `workPublish` back to the exact
book returned by the spool-wrapped worker, with the old ticket cleared. -/
theorem selected_book {run frame key budget decode checker providers realize context spool failed evidence step}
    (command : PublishCommand run frame key budget)
    (sealed : Returned (sealSelected spool failed
      (Zcash.Runtime.Historical.SelectionProbe.operate decode checker
        (chooseRetained providers realize (persistAttempt context spool failed)) run.book.current (some run) frame)
      evidence) (step,true))
    (published : step.status = .published) :
    ∃ result, Returned (chooseRetained providers realize (persistAttempt context spool failed)
      (run.book.current.generation + Zcash.Runtime.Historical.SelectionProbe.publishAllowance run.book key budget)
      run.book key) result ∧ step.next = some ⟨result.book,none⟩ ∧ result.status = .published := by
  obtain ⟨result,ran,rfl,succeeded⟩ := sealed_publish_readback command sealed published
  exact ⟨result,ran,rfl,succeeded⟩

/-- All opening families are indexed by the exact worker result. The public
consumer retains skipped outputs, claim loss, issuance and seed credit in
the same relative conservation equation. -/
theorem opened_value
    {p primitives base notes witnesses subsequent script native circuit sha512 book priorEdges priorInventory
      initialSprout cutOpenings incumbentSprout key result priorAuthorized authorized}
    {incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory}
    {ctx : SproutInventoryContext p script native circuit sha512 book.current.active}
    {sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout}
    {route : SproutReplayRoute p script native circuit sha512 book key result}
    (opened : PublishedOpened key result incumbent sprout route priorAuthorized authorized) :
    ∃ prior fresh live liveSprout,
      openedAssetValue result.book.current.active.state live liveSprout +
        skippedValue (prior ++ fresh) + permittedLoss (prior ++ fresh) =
        openedAssetValue base.state (Inventory.initial notes) initialSprout +
          scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨_,_,prior,_,fresh,_,live,_,liveSprout,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,conserved⟩ := opened
  exact ⟨prior,fresh,live,liveSprout,conserved⟩

/-- A source itinerary drives the selected parser arm and both mandatory
spool gates before the actor receives the exact installed book. -/
abbrev selected_from_original := @WorkerServed.serve_local_original

abbrev staged_from_original := @WorkerServed.staged_decision_from_source

end Downstream.Branch
