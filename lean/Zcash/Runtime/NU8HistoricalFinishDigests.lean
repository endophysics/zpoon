module

public import Zcash.Validation.Historical.ScriptStagedProofs
public import Zcash.Validation.Historical.SaplingCheckProofs
public import Zcash.Validation.Historical.JoinSplitPlan.StagedProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Historical (Receipt)

private theorem bindId (value : α) (next : α → Id β) : value >>= next = next value := rfl
private theorem pureId (value : α) : (pure value : Id α) = value := rfl
attribute [local simp] bindId pureId bind pure Except.bind Except.pure Except.map Except.mapError

namespace ScriptDigest

open Zcash.Transaction.SignatureDigest
open Zcash.Pools.Transparent.Script

private theorem messageM_eq_pure (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input ordinal : Nat)
    (trial : VM.Trial) :
    messageM (m := Id) exchange job txIndex tx previous input ordinal trial = message hash tx previous input trial := by
  cases planned : plan tx previous input trial with
  | error e => simp [messageM, message, planned]
  | ok p =>
    cases p with
    | sprout bytes => simp [messageM, message, planned]
    | modern node => simpa [message, planned] using
        messageM_modern_complete hash exchange truth job txIndex tx previous input ordinal trial planned
    | zip v ctx =>
      rw [messageM, planned]
      simp only [ScriptZip.digestM_eq hash exchange truth, pureId, message, planned, bind,
        Except.bind]
      cases ScriptZip.digest hash v ctx <;> rfl

private theorem checkFromM_eq_pure (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (events : List VM.Event) :
    ∀ ordinal signing, checkFromM (m := Id) exchange job txIndex tx previous input ordinal events signing =
      check hash tx previous input events signing := by
  induction events with
  | nil => intro ordinal signing; cases signing <;> rfl
  | cons event rest ih =>
    intro ordinal signing
    cases event with
    | attempt _ | hash _ _ _ _ => exact ih (ordinal + 1) signing
    | verify trial digest result =>
      simp only [checkFromM, messageM_eq_pure hash exchange truth, check, bind, Except.bind]
      cases message hash tx previous input trial with
      | error => rfl
      | ok computed =>
        cases consumed : consume trial digest signing computed with
        | error => simp [consumed]
        | ok tail => simpa [consumed] using ih (ordinal + 1) tail

end ScriptDigest

namespace ScriptExecution

private theorem messagesM_eq_pure (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat) (work : List Work) :
    messagesM (m := Id) exchange job work = messages hash work := by
  induction work with
  | nil => rfl
  | cons w tail ih =>
    simp only [messagesM, ScriptDigest.checkM, bindId, ScriptDigest.checkFromM_eq_pure hash exchange truth,
      messages]
    cases ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events w.signing with
    | error => rfl
    | ok => exact ih

/-- The modeled Script traffic uses the source-selected digest schedules.
The concrete provider's availability and its frame bounds are separate. -/
theorem checkM_eq_pure (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt) :
    checkM (m := Id) exchange job projection prepared receipts = check hash projection prepared receipts := by
  cases collected : collect projection prepared receipts with
  | ok work => simp [checkM, check, collected, messagesM_eq_pure hash exchange truth]
  | error e =>
    cases e <;> simp [checkM, check, collected, messagesM_eq_pure hash exchange truth] <;> rfl

end ScriptExecution

namespace SaplingAuthorization

/-- Nonlocal V5 Sapling authorization still uses the per-message BLAKE
cap. This budget is attached only to the actual receipt sites. -/
theorem checkM_complete (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (receipts : List Receipt)
    (budget : ∀ receipt ∈ receipts, Budget projection receipt)
    (checked : check hash projection receipts = .ok ()) :
    checkM (m := Id) exchange job projection receipts = .ok () := by
  induction receipts with
  | nil => rfl
  | cons row rest ih =>
    have first := check_member checked List.mem_cons_self
    have staged := checkOneM_complete hash exchange truth job projection row
      (budget row List.mem_cons_self) first
    simp only [check, first, bind, Except.bind] at checked
    simp [checkM, staged, ih (fun r mem => budget r (List.mem_cons_of_mem _ mem)) checked]

end SaplingAuthorization

namespace JoinSplitPlan

open Zcash.Transaction.SignatureDigest

/-- Bounds the pure JoinSplit signature schedule on each selected transaction:
SHA256d preimages, and both component and final personalized BLAKE messages. -/
def SigningBudget (blake : Blake) (era : Zcash.Upgrades.Historical.Era) (target : Target) : Prop :=
  (∀ bytes, signingSchedule era target = .ok (.sha256d bytes) →
    bytes.size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes) ∧
  (∀ schedule, signingSchedule era target = .ok (.personalized schedule) →
    Staged.WithinLimit blake schedule)

/-- Capacity checks concern source preimages only, never a proof verdict or a
staged success. The hSig messages use just the selected descriptions. -/
def Budget (blake : Blake) (prepared : Prepared) (projection : MixedBlockProjection.Projection) : Prop :=
  ∀ sites target, targets projection = .ok sites → target ∈ sites →
    SigningBudget blake prepared.era target ∧
      ∀ description ∈ target.view.descriptions,
        (messageFor (target.authorization.materialize target.view.bytes).publicKey description).size ≤
          Batch.maxInputBytes

private theorem signingAssembles (blake : Blake) {era target schedule}
    (chosen : signingSchedule era target = .ok (.personalized schedule)) :
    ∃ bytes, schedule.finalMessage (schedule.componentMessages.map fun (_, p, b) => blake p b) = some bytes := by
  cases view : target.view with
  | effectiveV2 v =>
    cases h : Sprout.preimage (.effectiveV2 v) (signingContext era) <;>
      simp [signingSchedule, view, h] at chosen
  | v3 v =>
    cases h : V3.plan v (signingContext era) with
    | error e => simp [signingSchedule, view, h] at chosen
    | ok built =>
      have same : built = schedule := by simpa [signingSchedule, view, h] using chosen
      subst schedule
      exact V3.plan_finalMessage blake h
  | v4 v =>
    cases h : V4.plan v (signingContext era) with
    | error e => simp [signingSchedule, view, h] at chosen
    | ok built =>
      have same : built = schedule := by simpa [signingSchedule, view, h] using chosen
      subst schedule
      exact V4.plan_finalMessage blake h

private theorem signingMessageM_eq_pure (sha : Sha) (blake : Blake)
    (shaExchange : ShaExchange Id) (blakeExchange : BlakeExchange Id)
    (shaTruth : ∀ req, Zcash.Primitives.Sha256.Batch.Truthful sha req (shaExchange req))
    (blakeTruth : ∀ req, Batch.Truthful blake req (blakeExchange req))
    (job : Nat) (era : Zcash.Upgrades.Historical.Era) (target : Target)
    (budget : SigningBudget blake era target) :
    signingMessageM (m := Id) shaExchange blakeExchange job era target = signingMessage sha blake era target := by
  cases chosen : signingSchedule era target with
  | error e => simp [signingMessageM, signingMessage, chosen]
  | ok schedule =>
    cases schedule with
    | sha256d bytes =>
      open Zcash.Primitives.Sha256.Batch in
      have first : runSingleDigestM (m := Id) shaExchange job .primitive (2 * target.txIndex) bytes =
          .ok (sha bytes) :=
        runSingleDigest_truthful sha shaExchange job .primitive (2 * target.txIndex) bytes (budget.1 bytes chosen) shaTruth
      open Zcash.Primitives.Sha256.Batch in
      have second : runSingleDigestM (m := Id) shaExchange job .primitive (2 * target.txIndex + 1) (sha bytes).val =
          .ok (sha (sha bytes).val) :=
        runSingleDigest_truthful sha shaExchange job .primitive (2 * target.txIndex + 1)
          (sha bytes).val (by rw [(sha bytes).property]; decide) shaTruth
      simp [signingMessageM, signingMessage, chosen, signingShaM, first, second, SigningSchedule.evaluate]
    | personalized schedule =>
      obtain ⟨bytes, assembled⟩ := signingAssembles blake chosen
      have ran := Staged.runPlanM_truthful (contextError := Unit) blake blakeExchange blakeTruth
        job target.txIndex (signingContext era) schedule (budget.2 schedule chosen) bytes assembled
      simp [signingMessageM, signingMessage, chosen, ran, SigningSchedule.evaluate, assembled]

private theorem hSigM_complete (blake : Blake) (exchange : BlakeExchange Id)
    (truth : ∀ req, Batch.Truthful blake req (exchange req)) (job tx index : Nat)
    (bytes : ByteArray) (bound : bytes.size ≤ Batch.maxInputBytes) :
    hSigM (m := Id) exchange job tx index bytes = .ok (blake hSigPersonalization bytes) := by
  have within : Batch.WithinLimit ([hSigRequest job tx index bytes].map Batch.Request.input)
      Batch.maxInputBytes := by simpa [Batch.WithinLimit, hSigRequest, Batch.request] using bound
  have checked := Batch.check_truthful (truth [hSigRequest job tx index bytes])
  simp only [hSigM, Batch.planWithin_ok _ within, bindId, pureId, checked]
  rfl

private theorem collect_congr {f g : α → Except Error β} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : collectM (m := Id) f xs = collectM (m := Id) g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x List.mem_cons_self
    rw [collectM, collectM, head, ih (fun y mem => same y (List.mem_cons_of_mem _ mem))]

/-- The guarded JoinSplit checks consume the pure occurrence inventory when
its independently bounded preimages are hashed by associated replies. -/
theorem checkM_eq_pure (sha : Sha) (blake : Blake)
    (shaExchange : ShaExchange Id) (blakeExchange : BlakeExchange Id)
    (shaTruth : ∀ req, Zcash.Primitives.Sha256.Batch.Truthful sha req (shaExchange req))
    (blakeTruth : ∀ req, Batch.Truthful blake req (blakeExchange req))
    (job : Nat) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) (budget : Budget blake prepared projection) :
    checkM (m := Id) shaExchange blakeExchange job prepared projection receipts =
      check sha blake prepared projection receipts := by
  have plans : planM (m := Id) shaExchange blakeExchange job prepared projection = plan sha blake prepared projection := by
    unfold planM plan buildM
    cases selected : targets projection with
    | error e => rfl
    | ok sites =>
      apply collect_congr
      intro target mem
      obtain ⟨signing, hSig⟩ := budget sites target selected mem
      have signed := signingMessageM_eq_pure sha blake shaExchange blakeExchange shaTruth blakeTruth
        job prepared.era target signing
      unfold buildTransactionM
      simp only [bindId, signed]
      cases signingMessage sha blake prepared.era target with
      | error e => rfl
      | ok message =>
        apply congrArg (fun proofs : Except Error (List ProofCall) => proofs.map _)
        apply collect_congr
        rintro ⟨description, index⟩ row
        have member := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp row)
        simp only [pureId, hSigM_complete blake blakeExchange blakeTruth job target.txIndex index _
          (hSig description member)]
  simp [checkM, check, plans]

end JoinSplitPlan
end Zcash.Validation.Historical
