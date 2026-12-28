module

public import Zcash.Validation.Historical.JoinSplitPlan.Staged
public import Zcash.Transaction.SignatureDigest.StagedProofs
public import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Receipt)
open Zcash.Transaction.SignatureDigest

private theorem idBind (x : α) (next : α → Id β) : x >>= next = next x := rfl
private theorem idPure (x : α) : (pure x : Id α) = x := rfl

attribute [local simp] idBind idPure pure bind Except.bind Except.map Except.mapError Except.ok.injEq

private theorem signingSha_sound (sha : Sha) (exchange : ShaExchange Id)
    (truth : ∀ reqs, Zcash.Primitives.Sha256.Batch.Truthful sha reqs (exchange reqs))
    (job txIndex : Nat) (bytes digest : ByteArray)
    (ok : signingShaM (m := Id) exchange job txIndex bytes = .ok digest) :
    digest = (sha (sha bytes).val).val := by
  open Zcash.Primitives.Sha256.Batch in
  by_cases within : bytes.size ≤ maxInputBytes
  · have first : runSingleDigestM (m := Id) exchange job .primitive (2 * txIndex) bytes = .ok (sha bytes) :=
      runSingleDigest_truthful sha exchange job .primitive (2 * txIndex) bytes within truth
    have bound : (sha bytes).val.size ≤ maxInputBytes := by rw [(sha bytes).property]; decide
    have second : runSingleDigestM (m := Id) exchange job .primitive (2 * txIndex + 1) (sha bytes).val =
        .ok (sha (sha bytes).val) :=
      runSingleDigest_truthful sha exchange job .primitive (2 * txIndex + 1) _ bound truth
    have result : (Except.ok (sha (sha bytes).val).val : Except Error ByteArray) = .ok digest := by
      simpa only [signingShaM, pure, bind, first, second, Except.map, Except.mapError] using ok
    exact (Except.ok.inj result).symm
  · simp [signingShaM, runSingleDigestM, within] at ok

open Zcash.Primitives.Blake2b256.Batch in
private theorem planWithin_self {requests result : List Request} {limit : Nat}
    (ok : planWithin requests limit = .ok result) : requests = result := by
  unfold planWithin at ok
  dsimp only at ok
  split at ok
  · exact Except.ok.inj ok
  · cases ok

open Zcash.Primitives.Blake2b256.Batch in
private theorem hSigM_sound (blake : Blake) (exchange : BlakeExchange Id)
    (truth : ∀ reqs, Truthful blake reqs (exchange reqs)) (job txIndex jsIndex : Nat)
    (bytes : ByteArray) (digest : HDigest)
    (ok : hSigM (m := Id) exchange job txIndex jsIndex bytes = .ok digest) :
    digest = blake hSigPersonalization bytes := by
  unfold hSigM at ok
  dsimp only at ok
  cases staged : planWithin [hSigRequest job txIndex jsIndex bytes] with
  | error e => simp [staged] at ok
  | ok requests =>
    have same := planWithin_self staged
    subst requests
    have checked := check_truthful (truth [hSigRequest job txIndex jsIndex bytes])
    rw [staged] at ok
    have same : (Except.ok (blake hSigPersonalization bytes) : Except Error HDigest) = .ok digest := by
      simp only [pure, bind, checked, List.map_cons, List.map_nil] at ok
      exact ok
    exact (Except.ok.inj same).symm

open Zcash.Primitives.Blake2b256.Batch in
private theorem componentChecked (blake : Blake) (exchange : BlakeExchange Id)
    (truth : ∀ reqs, Truthful blake reqs (exchange reqs)) (job txIndex : Nat) (ctx : Context)
    (schedule : Zcash.Transaction.SignatureDigest.Plan) :
    Zcash.Primitives.Blake2b256.Batch.check (Staged.componentRequests job txIndex ctx schedule)
      (Staged.exchangeNonemptyM (m := Id) exchange (Staged.componentRequests job txIndex ctx schedule)) =
      .ok (schedule.componentMessages.map fun (_, person, bytes) => blake person bytes) := by
  have collected : ((Staged.componentRequests job txIndex ctx schedule).map fun req =>
      blake req.personalization req.input) = schedule.componentMessages.map
        (fun (_, person, bytes) => blake person bytes) := by
    simp [Staged.componentRequests, Zcash.Primitives.Blake2b256.Batch.plan, request, List.map_map,
      Function.comp_def]
  rw [← collected]
  cases selected : Staged.componentRequests job txIndex ctx schedule with
  | nil => rfl
  | cons req reqs =>
    simpa [selected, Staged.exchangeNonemptyM] using
      check_truthful (truth (Staged.componentRequests job txIndex ctx schedule))

open Zcash.Primitives.Blake2b256.Batch in
private theorem signingBlake_sound (blake : Blake) (exchange : BlakeExchange Id)
    (truth : ∀ reqs, Truthful blake reqs (exchange reqs)) (job txIndex : Nat) (ctx : Context)
    (schedule : Zcash.Transaction.SignatureDigest.Plan) (digest : HDigest)
    (ok : Staged.runPlanM (m := Id) (contextError := Unit) exchange job txIndex ctx schedule = .ok digest) :
    ∃ bytes, schedule.finalMessage (schedule.componentMessages.map fun (_, person, bytes) =>
      blake person bytes) = some bytes ∧ digest = blake schedule.finalPerson bytes := by
  unfold Staged.runPlanM at ok
  cases componentPlan : planWithin (Staged.componentRequests job txIndex ctx schedule) with
  | error e => simp [componentPlan] at ok
  | ok requests =>
    have same := planWithin_self componentPlan
    subst requests
    have checked := componentChecked blake exchange truth job txIndex ctx schedule
    cases assembled : schedule.finalMessage (schedule.componentMessages.map fun (_, person, bytes) =>
        blake person bytes) with
    | none => simp [componentPlan, checked, assembled] at ok
    | some bytes =>
      cases finalPlan : planWithin [Staged.finalRequest job txIndex ctx schedule bytes] with
      | error e => simp [componentPlan, checked, assembled, finalPlan] at ok
      | ok requests =>
        have same := planWithin_self finalPlan
        subst requests
        have finalChecked := check_truthful (truth [Staged.finalRequest job txIndex ctx schedule bytes])
        have sameDigest : (Except.ok (blake schedule.finalPerson bytes) :
            Except (Staged.Error Unit) HDigest) = Except.ok digest := by
          simp only [componentPlan, checked, assembled, finalPlan, finalChecked,
            pure, bind, List.map_cons, List.map_nil] at ok
          exact ok
        exact ⟨bytes, rfl, (Except.ok.inj sameDigest).symm⟩

private theorem signingMessageM_sound (sha : Sha) (blake : Blake)
    (shaExchange : ShaExchange Id) (blakeExchange : BlakeExchange Id)
    (shaTruth : ∀ reqs, Zcash.Primitives.Sha256.Batch.Truthful sha reqs (shaExchange reqs))
    (blakeTruth : ∀ reqs, Zcash.Primitives.Blake2b256.Batch.Truthful blake reqs (blakeExchange reqs))
    (job : Nat) (era : Zcash.Upgrades.Historical.Era) (target : Target) (digest : ByteArray)
    (ok : signingMessageM (m := Id) shaExchange blakeExchange job era target = .ok digest) :
    signingMessage sha blake era target = .ok digest := by
  cases planned : signingSchedule era target with
  | error e => simp [signingMessageM, planned] at ok
  | ok schedule =>
    cases schedule with
    | sha256d bytes =>
      have result := signingSha_sound sha shaExchange shaTruth job target.txIndex bytes digest
        (by simpa [signingMessageM, planned] using ok)
      simp [signingMessage, planned, SigningSchedule.evaluate, result]
    | personalized schedule =>
      cases hashed : Staged.runPlanM (m := Id) (contextError := Unit) blakeExchange job target.txIndex
          (signingContext era) schedule with
      | error e => cases e <;> simp [signingMessageM, planned, hashed] at ok
      | ok value =>
        obtain ⟨bytes, final, same⟩ := signingBlake_sound blake blakeExchange blakeTruth job target.txIndex
          (signingContext era) schedule value hashed
        have raw : (Except.ok value.val : Except Error ByteArray) = .ok digest := by
          simpa only [signingMessageM, planned, hashed, pure, bind] using ok
        have result := Except.ok.inj raw
        simp [signingMessage, planned, SigningSchedule.evaluate, final, ← same, result]

private theorem collect_success {f g : α → Except Error β}
    (rel : ∀ x y, f x = .ok y → g x = .ok y) (xs : List α) (ys : List β)
    (ok : collectM (m := Id) f xs = .ok ys) : collectM (m := Id) g xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons head tail ih =>
    cases first : f head with
    | error e => simp [collectM, first] at ok
    | ok value =>
      cases rest : collectM (m := Id) f tail with
      | error e => simp [collectM, first, rest] at ok
      | ok results =>
        have raw : (Except.ok (value :: results) : Except Error (List β)) = .ok ys := by
          simpa only [collectM, first, rest, pure, bind, Except.map] using ok
        have eq := Except.ok.inj raw
        simp [collectM, rel head value first, ih _ rest, eq]

private theorem buildTransaction_success (prepared : Prepared) (target : Target)
    {f g : Target → Except Error ByteArray} {h k : Nat → Nat → ByteArray → Except Error HDigest}
    (sig : ∀ x y, f x = .ok y → g x = .ok y)
    (hs : ∀ tx js x y, h tx js x = .ok y → k tx js x = .ok y)
    (out : TransactionCalls) (ok : buildTransactionM (m := Id) prepared f h target = .ok out) :
    buildTransactionM (m := Id) prepared g k target = .ok out := by
  cases first : f target with
  | error e => simp [buildTransactionM, first] at ok
  | ok message =>
    let row (hash : Nat → Nat → ByteArray → Except Error HDigest)
        (pair : SproutSource.Description × Nat) : Except Error ProofCall :=
      let input := messageFor (target.authorization.materialize target.view.bytes).publicKey pair.1
      (hash target.txIndex pair.2 input).map (makeProof prepared target pair.2 pair.1 input)
    have same : ∀ x y, row h x = .ok y → row k x = .ok y := by
      intro ⟨description, index⟩ y good
      let input := messageFor (target.authorization.materialize target.view.bytes).publicKey description
      change (h target.txIndex index input).map _ = .ok y at good
      change (k target.txIndex index input).map _ = .ok y
      cases one : h target.txIndex index input with
      | error e => simp [one] at good
      | ok digest => simpa [one, hs _ _ _ _ one] using good
    have reduce (hash : Nat → Nat → ByteArray → Except Error HDigest)
        (sign : Target → Except Error ByteArray) (signOk : sign target = .ok message) :
        buildTransactionM (m := Id) prepared sign hash target =
          (collectM (m := Id) (row hash) target.view.descriptions.zipIdx).map
            (fun proofs => ⟨makeAuthorization prepared target
              (target.authorization.materialize target.view.bytes) message, proofs⟩) := by
      simp only [buildTransactionM, pure, bind, signOk, row]
    rw [reduce h f first] at ok
    rw [reduce k g (sig target message first)]
    cases staged : collectM (m := Id) (row h) target.view.descriptions.zipIdx with
    | error e => simp [staged] at ok
    | ok results =>
      rw [collect_success same _ _ staged]
      simpa only [staged] using ok

/-- The actual staged checker has the same successful inventory as the pure
checker under the granular meanings of the SHA and BLAKE reply exchanges.
No external SHA or BLAKE implementation is proved correct here. -/
theorem checkM_sound (sha : Sha) (blake : Blake)
    (shaExchange : ShaExchange Id) (blakeExchange : BlakeExchange Id)
    (shaTruth : ∀ reqs, Zcash.Primitives.Sha256.Batch.Truthful sha reqs (shaExchange reqs))
    (blakeTruth : ∀ reqs, Zcash.Primitives.Blake2b256.Batch.Truthful blake reqs (blakeExchange reqs))
    (job : Nat) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) (accepted : Inventory)
    (ok : checkM (m := Id) shaExchange blakeExchange job prepared projection receipts = .ok accepted) :
    check sha blake prepared projection receipts = .ok accepted := by
  simp only [checkM, planM, check, plan, buildM, idBind] at ok ⊢
  cases selected : targets projection with
  | error e => simp [selected] at ok
  | ok targets =>
    simp only [selected] at ok ⊢
    cases staged : collectM (m := Id)
        (buildTransactionM (m := Id) prepared (signingMessageM shaExchange blakeExchange job prepared.era)
          (hSigM blakeExchange job)) targets with
    | error e => simp [staged] at ok
    | ok inventory =>
      have direct := collect_success
        (g := buildTransactionM (m := Id) prepared (signingMessage sha blake prepared.era)
          (fun _ _ input => .ok (blake hSigPersonalization input)))
        (fun target result eq => buildTransaction_success prepared target
          (signingMessageM_sound sha blake shaExchange blakeExchange shaTruth blakeTruth job prepared.era)
          (fun tx js input digest good => by
            rw [hSigM_sound blake blakeExchange blakeTruth job tx js input digest good]) result eq)
        targets inventory staged
      simpa only [staged, direct, Except.bind, pure, idPure] using ok

end Zcash.Validation.Historical.JoinSplitPlan
