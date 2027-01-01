module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.Historical.ScriptBlakeSchedule
public import Zcash.Runtime.NU8HistoricalPrepare
public import Zcash.Runtime.NU8HistoricalCaptureReplay
public import Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.JoinSplitPlan.StagedProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Runtime.Historical.ScriptTrace

@[expose] public section
namespace Zcash.Runtime.NU8Capacity.HistoricalDigest
open HistoricalPrepare Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Transaction.SignatureDigest Zcash.Primitives.Blake2b256
open Batch (Request Reply)

variable (send : List Request → BranchProbe.Transport (List Reply))

/-- Only external, non-Script exchanges have service obligations. The
retained branch is discharged separately from the captured signing stream. -/
def request (r : List Request) : Schedule (List Reply) :=
  ⟨ConcreteBlake.exchange r, fun s post =>
    ¬ NU8HistoricalVMService.Retained r ∧ HistoricalAt post s (send r) (ConcreteBlake.exchange r)⟩

theorem request_external (capture : ScriptTrace.Capture) (other : List Request → BranchProbe.Transport (List Reply))
    (r : List Request) (unretained : ¬ NU8HistoricalVMService.Retained r) :
    (request (capture.exchange other) r).needs s post ↔ HistoricalAt post s (other r) (ConcreteBlake.exchange r) := by
  have bypass : (r.head?.bind (·.signingRequest)).getD 0 < 4 :=
    Nat.lt_of_not_ge unretained
  unfold request
  rw [show capture.exchange other r = other r by simp only [ScriptTrace.Capture.exchange, bypass, ↓reduceIte]]
  exact ⟨And.right, fun h => ⟨unretained, h⟩⟩

private theorem batch (r) : Tracks (send r) (request send r) (ConcreteBlake.exchange r) :=
  ⟨rfl, fun _ _ h => h.2, False.elim⟩

/-- The selected concrete actor is pure at the fallback sites. A retained
Script signing request belongs to a different owner. -/
def ConcreteActor : Prop :=
  ∀ r, ¬ NU8HistoricalVMService.Retained r →
    (send r).run = pure (.ok (ConcreteBlake.exchange r))

theorem ConcreteActor.selected {p : BranchProbe.Providers} (mode : p.localHash = true) (trace) :
    ConcreteActor (BranchProbe.blakeExchange p trace) :=
  fun _ _ => BranchProbe.blakeExchange_concrete mode

theorem ConcreteActor.capture (capture : ScriptTrace.Capture) {other}
    (actor : ConcreteActor other) : ConcreteActor (capture.exchange other) := by
  intro r site
  have bypass : (r.head?.bind (·.signingRequest)).getD 0 < 4 :=
    Nat.lt_of_not_ge site
  simpa only [ScriptTrace.Capture.exchange, bypass, ↓reduceIte] using actor r site

private abbrev Direct (act : BranchProbe.Transport α) (expected : Id α) :=
  act = pure expected

private theorem direct_pure (a : α) : Direct (pure a) (pure a) := rfl

private theorem directAt {act : BranchProbe.Transport α} {a : Id α}
    (ran : Direct act a) (ready : live s) : HistoricalAt live s act a :=
  ran.symm ▸ HistoricalAt.pure ready a

private theorem direct_bind {act : BranchProbe.Transport α} {x : Id α}
    {f : α → BranchProbe.Transport β} {k : α → Id β}
    (first : Direct act x) (rest : ∀ a, Direct (f a) (k a)) :
    Direct (act >>= f) (x >>= k) := by
  change act = pure x at first
  rw [first]
  exact rest x

private theorem directBatch (actor : ConcreteActor send) {head : Request} {tail : List Request}
    (site : head.signingRequest = some 3) :
    Direct (send (head :: tail)) (ConcreteBlake.exchange (head :: tail)) :=
  actor _ (by simp [NU8HistoricalVMService.Retained, site])

open Zcash.Transaction.Digest.V5.Staged in
private theorem directModern (actor : ConcreteActor send) {scope : Scope}
    (site : scope.signingRequest = some 3) (node limit) :
    Direct (runM send scope node limit) (runM (m := Id) ConcreteBlake.exchange scope node limit) := by
  suffices liftWork : ∀ (fuel : Nat) (work : Work), Direct (runWorkM send scope limit fuel work)
      (runWorkM (m := Id) ConcreteBlake.exchange scope limit fuel work) from
    liftWork (compile node).weight (compile node)
  intro fuel work
  induction fuel generalizing work with
  | zero => cases work <;> exact direct_pure _
  | succ fuel ih =>
    cases work with
    | done => exact direct_pure _
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      change Direct (runWorkM send scope limit (fuel + 1) work)
        (runWorkM (m := Id) ConcreteBlake.exchange scope limit (fuel + 1) work)
      by_cases fit : ((work.layer scope).requests.all (fun r => decide (r.input.size ≤ limit))) = true
      · unfold runWorkM
        simp only [Batch.planWithin, ite_eq_left fit]
        cases requests : (work.layer scope).requests with
        | nil => exact direct_pure _
        | cons head tail =>
          have member : head ∈ (work.layer scope).requests := requests ▸ List.mem_cons_self
          obtain ⟨st, p, coord⟩ := ScriptBlakeSchedule.layer_coordinates scope work head member
          have binding : head.signingRequest = some 3 := by rw [coord]; exact site
          apply direct_bind (directBatch send actor binding)
          intro reply
          repeat' first | exact direct_pure _ | exact ih _ | split
      · unfold runWorkM
        simp only [Batch.planWithin, ite_eq_right fit]
        exact direct_pure _

private theorem directComponents (actor : ConcreteActor send) (job tx view ctx plan) :
    Direct (Staged.exchangeNonemptyM send (ScriptZip.componentRequests job tx 3 view ctx plan))
      (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange
        (ScriptZip.componentRequests job tx 3 view ctx plan)) := by
  cases h : Staged.componentRequests job tx ctx plan with
  | nil => simp only [ScriptZip.componentRequests, h, List.map_nil, Staged.exchangeNonemptyM]; exact direct_pure _
  | cons r rs =>
    simp only [ScriptZip.componentRequests, h, List.map_cons, Staged.exchangeNonemptyM,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact directBatch send actor rfl

private theorem directZip (actor : ConcreteActor send) (job tx view ctx) :
    Direct (ScriptZip.digestM send job tx 3 view ctx)
      (ScriptZip.digestM (m := Id) ConcreteBlake.exchange job tx 3 view ctx) := by
  unfold ScriptZip.digestM ScriptZip.runPlanM
  repeat' first | exact direct_pure _ | exact directComponents send actor _ _ _ _ _ |
    exact directBatch send actor rfl | apply direct_bind | (intro x) | split

private theorem directSaplingOne (actor : ConcreteActor send) (job proj r) :
    Direct (SaplingAuthorization.checkOneM send job proj r)
      (SaplingAuthorization.checkOneM (m := Id) ConcreteBlake.exchange job proj r) := by
  unfold SaplingAuthorization.checkOneM
  simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
  repeat' first | exact direct_pure _ | exact directModern send actor rfl _ _ |
    apply direct_bind | (intro x) | split

private theorem directSapling (actor : ConcreteActor send) (job proj rows) :
    Direct (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) := by
  induction rows with
  | nil => exact direct_pure _
  | cons r rs ih =>
    simp only [SaplingAuthorization.checkM]
    apply direct_bind (directSaplingOne send actor _ _ _)
    rintro (_|_)
    · exact direct_pure _
    · exact ih

theorem sapling_direct (actor : ConcreteActor send) (job proj rows) (ready : live s) :
    HistoricalAt live s (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) :=
  directAt (directSapling send actor job proj rows) ready

private theorem directV4One (actor : ConcreteActor send) (job prep proj r) :
    Direct (SaplingV4.checkOneM send job prep proj r)
      (SaplingV4.checkOneM (m := Id) ConcreteBlake.exchange job prep proj r) := by
  unfold SaplingV4.checkOneM SaplingV4.buildPlanM SaplingV4.messageM SaplingV4.signingRequest
  repeat' first | exact direct_pure _ | exact directZip send actor _ _ _ _ |
    apply direct_bind | (intro x) | split

private theorem directV4 (actor : ConcreteActor send) (job prep proj rows) :
    Direct (SaplingV4.checkM send job prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job prep proj rows) := by
  induction rows with
  | nil => exact direct_pure _
  | cons r rs ih =>
    simp only [SaplingV4.checkM]
    apply direct_bind (directV4One send actor _ _ _ _)
    rintro (_|_)
    · exact direct_pure _
    · exact ih

theorem saplingV4_direct (actor : ConcreteActor send) (job prep proj rows) (ready : live s) :
    HistoricalAt live s (SaplingV4.checkM send job prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job prep proj rows) :=
  directAt (directV4 send actor job prep proj rows) ready

theorem header (job scope) :
    Tracks (MixedBlockValidation.checkHeaderM send job scope)
      (MixedBlockValidation.checkHeaderM (request send) job scope)
      (MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope) := by
  unfold MixedBlockValidation.checkHeaderM Zcash.Commitments.HistoryAuthorization.combineM
  repeat' first | exact Tracks.pure _ | exact batch send _ | apply Tracks.bind | (intro x) | split


open JoinSplitPlan
private theorem collect {f : α → BranchProbe.Transport (Except JoinSplitPlan.Error β)}
    {k : α → Id (Except JoinSplitPlan.Error β)}
    (rows : List α) (each : ∀ a, Direct (f a) (k a)) :
    Direct (collectM f rows) (collectM (m := Id) k rows) := by
  induction rows with
  | nil => exact direct_pure _
  | cons r rs ih =>
    simp only [collectM]
    apply direct_bind (each r)
    rintro (_|_)
    · exact direct_pure _
    · exact direct_bind ih (fun _ => direct_pure _)

private theorem directUntagged (actor : ConcreteActor send) {r : List Request}
    (site : r.head?.bind (·.signingRequest) = none) :
    Direct (send r) (ConcreteBlake.exchange r) :=
  actor r (by simp [NU8HistoricalVMService.Retained, site])

private theorem joinSig (actor : ConcreteActor send) (job i j input) :
    Direct (hSigM send job i j input) (hSigM (m := Id) ConcreteBlake.exchange job i j input) := by
  unfold hSigM
  dsimp only
  split
  · exact direct_pure _
  · rename_i requests planned
    have same := planWithin_self planned
    subst requests
    apply direct_bind (directUntagged send actor rfl)
    intro replies
    repeat' first | exact direct_pure _ | split

private theorem joinComponents (actor : ConcreteActor send) (job tx ctx plan) :
    Direct (Staged.exchangeNonemptyM send (Staged.componentRequests job tx ctx plan))
      (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange (Staged.componentRequests job tx ctx plan)) := by
  cases h : plan.componentMessages with
  | nil =>
    simp only [Staged.componentRequests, Batch.plan, h, List.map_nil, Staged.exchangeNonemptyM]
    exact direct_pure _
  | cons r rs =>
    simp only [Staged.componentRequests, Batch.plan, h, List.map_cons, Staged.exchangeNonemptyM,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact directUntagged send actor rfl

private theorem joinZip (actor : ConcreteActor send) (job tx ctx plan) :
    Direct (Staged.runPlanM (contextError := Unit) send job tx ctx plan)
      (Staged.runPlanM (m := Id) (contextError := Unit) ConcreteBlake.exchange job tx ctx plan) := by
  unfold Staged.runPlanM
  dsimp only
  split
  · exact direct_pure _
  · rename_i requests planned
    have same := planWithin_self planned
    subst requests
    apply direct_bind (joinComponents send actor job tx ctx plan)
    intro replies
    split
    · exact direct_pure _
    · split
      · exact direct_pure _
      · split
        · exact direct_pure _
        · rename_i requests planned
          have same := planWithin_self planned
          subst requests
          apply direct_bind (directUntagged send actor rfl)
          intro final
          repeat' first | exact direct_pure _ | split

private theorem joinMessage (actor : ConcreteActor send) (job era target) :
    Direct (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job era target)
      (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job era target) := by
  unfold signingMessageM signingShaM Zcash.Primitives.Sha256.Batch.runSingleDigestM
  repeat' first | exact direct_pure _ | exact joinZip send actor _ _ _ _ |
    apply direct_bind | (intro x) | split

private theorem joinTx (actor : ConcreteActor send) (job prep target) :
    Direct (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep.era)
        (hSigM send job) target)
      (buildTransactionM (m := Id) prep (signingMessageM MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep.era)
        (hSigM ConcreteBlake.exchange job) target) := by
  unfold buildTransactionM
  apply direct_bind (joinMessage send actor _ _ _)
  rintro (_|_)
  · exact direct_pure _
  refine direct_bind ?_ (fun _ => direct_pure _)
  apply collect
  rintro ⟨d,i⟩
  exact direct_bind (joinSig send actor _ _ _ _) (fun _ => direct_pure _)

/-- The reached JoinSplit component, final and hSig batches are untagged.
They use the selected fallback even after the retained Script cursor has
advanced. The actual checker runs the same bounded plans and comparisons
as the concrete checker, without a transport turn or a world change. -/
theorem joinSplits_direct (actor : ConcreteActor send) (job prep proj rows) :
    JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep proj rows =
      pure (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep proj rows) := by
  unfold JoinSplitPlan.checkM planM buildM
  refine direct_bind ?_ (fun _ => direct_pure _)
  split
  · exact direct_pure _
  · exact collect _ (joinTx send actor _ _)

end Zcash.Runtime.NU8Capacity.HistoricalDigest
