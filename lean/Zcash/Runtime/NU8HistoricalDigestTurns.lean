module

import all Init.System.ST
public import Zcash.Runtime.Historical.ScriptBlakeSchedule
public import Zcash.Runtime.NU8HistoricalPrepare
public import Zcash.Runtime.NU8HistoricalCaptureReplay
public import Zcash.Validation.Historical.ConcreteBlakeProofs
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
  ⟨rfl, fun _ _ h => h.2⟩

private theorem components (r) :
    Tracks (Staged.exchangeNonemptyM send r) (Staged.exchangeNonemptyM (request send) r)
      (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange r) := by
  unfold Staged.exchangeNonemptyM
  split
  · exact Tracks.pure _
  · exact batch _ _

/-- The selected concrete actor is a pure effect only at the common Sapling
scope. It cannot deliver or intercept a retained Script signing request. -/
def SaplingActor : Prop :=
  ∀ r, BranchProbe.saplingDigestBatch r = true →
    (send r).run = pure (.ok (ConcreteBlake.exchange r))

theorem SaplingActor.capture (capture : ScriptTrace.Capture) {other}
    (actor : SaplingActor other) : SaplingActor (capture.exchange other) := by
  intro r site
  have bypass : (r.head?.bind (·.signingRequest)).getD 0 < 4 := by
    have same := beq_iff_eq.mp site
    rw [same]
    decide
  simpa only [ScriptTrace.Capture.exchange, bypass, ↓reduceIte] using actor r site

private abbrev Direct (act : BranchProbe.Transport α) (expected : Id α) :=
  Tracks act (pure expected) expected

private theorem direct_bind {act : BranchProbe.Transport α} {x : Id α}
    {f : α → BranchProbe.Transport β} {k : α → Id β}
    (first : Direct act x) (rest : ∀ a, Direct (f a) (k a)) :
    Direct (act >>= f) (x >>= k) := Tracks.bind first rest

private theorem directBatch (actor : SaplingActor send) {head : Request} {tail : List Request}
    (site : head.signingRequest = some 3) :
    Direct (send (head :: tail)) (ConcreteBlake.exchange (head :: tail)) := by
  have run := actor (head :: tail) (by simp [BranchProbe.saplingDigestBatch, site])
  refine ⟨rfl, fun s post live => ⟨_, s, ?_, rfl, live⟩⟩
  rw [run]
  rfl

open Zcash.Transaction.Digest.V5.Staged in
private theorem directModern (actor : SaplingActor send) {scope : Scope}
    (site : scope.signingRequest = some 3) (node limit) :
    Direct (runM send scope node limit) (runM (m := Id) ConcreteBlake.exchange scope node limit) := by
  suffices liftWork : ∀ (fuel : Nat) (work : Work), Direct (runWorkM send scope limit fuel work)
      (runWorkM (m := Id) ConcreteBlake.exchange scope limit fuel work) from
    liftWork (compile node).weight (compile node)
  intro fuel work
  induction fuel generalizing work with
  | zero => cases work <;> exact Tracks.pure _
  | succ fuel ih =>
    cases work with
    | done => exact Tracks.pure _
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      change Direct (runWorkM send scope limit (fuel + 1) work)
        (runWorkM (m := Id) ConcreteBlake.exchange scope limit (fuel + 1) work)
      by_cases fit : ((work.layer scope).requests.all (fun r => decide (r.input.size ≤ limit))) = true
      · unfold runWorkM
        simp only [Batch.planWithin, ite_eq_left fit]
        cases requests : (work.layer scope).requests with
        | nil => exact Tracks.pure _
        | cons head tail =>
          have member : head ∈ (work.layer scope).requests := requests ▸ List.mem_cons_self
          obtain ⟨st, p, coord⟩ := ScriptBlakeSchedule.layer_coordinates scope work head member
          have binding : head.signingRequest = some 3 := by rw [coord]; exact site
          apply direct_bind (directBatch send actor binding)
          intro reply
          repeat' first | exact Tracks.pure _ | exact ih _ | split
      · unfold runWorkM
        simp only [Batch.planWithin, ite_eq_right fit]
        exact Tracks.pure _

private theorem directComponents (actor : SaplingActor send) (job tx view ctx plan) :
    Direct (Staged.exchangeNonemptyM send (ScriptZip.componentRequests job tx 3 view ctx plan))
      (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange
        (ScriptZip.componentRequests job tx 3 view ctx plan)) := by
  cases h : Staged.componentRequests job tx ctx plan with
  | nil => simp only [ScriptZip.componentRequests, h, List.map_nil, Staged.exchangeNonemptyM]; exact Tracks.pure _
  | cons r rs =>
    simp only [ScriptZip.componentRequests, h, List.map_cons, Staged.exchangeNonemptyM,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact directBatch send actor rfl

private theorem directZip (actor : SaplingActor send) (job tx view ctx) :
    Direct (ScriptZip.digestM send job tx 3 view ctx)
      (ScriptZip.digestM (m := Id) ConcreteBlake.exchange job tx 3 view ctx) := by
  unfold ScriptZip.digestM ScriptZip.runPlanM
  repeat' first | exact Tracks.pure _ | exact directComponents send actor _ _ _ _ _ |
    exact directBatch send actor rfl | apply direct_bind | (intro x) | split

private theorem directSaplingOne (actor : SaplingActor send) (job proj r) :
    Direct (SaplingAuthorization.checkOneM send job proj r)
      (SaplingAuthorization.checkOneM (m := Id) ConcreteBlake.exchange job proj r) := by
  unfold SaplingAuthorization.checkOneM
  simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
  repeat' first | exact Tracks.pure _ | exact directModern send actor rfl _ _ |
    apply direct_bind | (intro x) | split

private theorem saplingDirectTracks (actor : SaplingActor send) (job proj rows) :
    Direct (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [SaplingAuthorization.checkM]
    apply direct_bind (directSaplingOne send actor _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih

theorem sapling_direct (actor : SaplingActor send) (job proj rows) (ready : live s) :
    HistoricalAt live s (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) :=
  (saplingDirectTracks send actor job proj rows).2 _ _ ready

private theorem directV4One (actor : SaplingActor send) (job prep proj r) :
    Direct (SaplingV4.checkOneM send job prep proj r)
      (SaplingV4.checkOneM (m := Id) ConcreteBlake.exchange job prep proj r) := by
  unfold SaplingV4.checkOneM SaplingV4.buildPlanM SaplingV4.messageM SaplingV4.signingRequest
  repeat' first | exact Tracks.pure _ | exact directZip send actor _ _ _ _ |
    apply direct_bind | (intro x) | split

private theorem saplingV4DirectTracks (actor : SaplingActor send) (job prep proj rows) :
    Direct (SaplingV4.checkM send job prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job prep proj rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [SaplingV4.checkM]
    apply direct_bind (directV4One send actor _ _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih

theorem saplingV4_direct (actor : SaplingActor send) (job prep proj rows) (ready : live s) :
    HistoricalAt live s (SaplingV4.checkM send job prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job prep proj rows) :=
  (saplingV4DirectTracks send actor job prep proj rows).2 _ _ ready

theorem header (job scope) :
    Tracks (MixedBlockValidation.checkHeaderM send job scope)
      (MixedBlockValidation.checkHeaderM (request send) job scope)
      (MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope) := by
  unfold MixedBlockValidation.checkHeaderM Zcash.Commitments.HistoryAuthorization.combineM
  repeat' first | exact Tracks.pure _ | exact batch send _ | apply Tracks.bind | (intro x) | split


open JoinSplitPlan
private theorem collect {f : α → BranchProbe.Transport (Except JoinSplitPlan.Error β)}
    {g : α → Schedule (Except JoinSplitPlan.Error β)} {k : α → Id (Except JoinSplitPlan.Error β)}
    (rows : List α) (each : ∀ a, Tracks (f a) (g a) (k a)) :
    Tracks (collectM f rows) (collectM g rows) (collectM (m := Id) k rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [collectM]
    apply Tracks.bind (each r)
    rintro (_|_)
    · exact Tracks.pure _
    · exact Tracks.bind ih (fun _ => Tracks.pure _)

private theorem joinSig (job i j input) :
    Tracks (hSigM send job i j input) (hSigM (request send) job i j input)
      (hSigM (m := Id) ConcreteBlake.exchange job i j input) := by
  unfold hSigM
  repeat' first | exact Tracks.pure _ | exact batch send _ | apply Tracks.bind | (intro x) | split | dsimp only

private theorem joinMessage (job era target) :
    Tracks (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job era target)
      (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) (request send) job era target)
      (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job era target) := by
  unfold signingMessageM signingShaM Zcash.Primitives.Sha256.Batch.runSingleDigestM Staged.runPlanM
  repeat' first | exact Tracks.pure _ | exact components send _ | exact batch send _ | apply Tracks.bind | (intro x) | split | dsimp only

private theorem joinTx (job prep target) :
    Tracks (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep.era)
        (hSigM send job) target)
      (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
        (request send) job prep.era) (hSigM (request send) job) target)
      (buildTransactionM (m := Id) prep (signingMessageM MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep.era)
        (hSigM ConcreteBlake.exchange job) target) := by
  unfold buildTransactionM
  apply Tracks.bind (joinMessage send _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  refine Tracks.bind ?_ (fun _ => Tracks.pure _)
  apply collect
  rintro ⟨d,i⟩
  exact Tracks.bind (joinSig send _ _ _ _) (fun _ => Tracks.pure _)

theorem joinSplits (job prep proj rows) :
    Tracks (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep proj rows)
      (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) (request send) job prep proj rows)
      (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep proj rows) := by
  unfold JoinSplitPlan.checkM planM buildM
  refine Tracks.bind ?_ (fun _ => Tracks.pure _)
  split
  · exact Tracks.pure _
  · exact collect _ (joinTx send _ _)

end Zcash.Runtime.NU8Capacity.HistoricalDigest
