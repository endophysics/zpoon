module

import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.NU8HistoricalCaptureVM
public import Zcash.Runtime.NU8HistoricalAttemptTrees
public import Zcash.Runtime.NU8HistoricalFinishDigests
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalCapture

open Zcash.Runtime.Historical Zcash.Runtime.NU8Capacity
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 Zcash.Pools.Transparent.Script
open Batch (Request Reply)
open NU8HistoricalVMService (RecordLaws records_message recordBlake Retained record recordEvent)

abbrev ReplyStream := Array (List Reply)

def HistoricalCaptureCells.Indexed (cells : HistoricalCaptureCells live)
    (capture : ScriptTrace.Capture) (position : Nat) (s : World) : Prop :=
  cells.Holds .cursor capture.position position s ∧ cells.Holds .mismatch capture.mismatch false s ∧ live s

private theorem equalReplies (rows : List Reply) : (rows == rows) = true := by
  simp

private theorem exchange_indexed (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (concrete : capture.concrete = true) (other : List Request → BranchProbe.Transport (List Reply))
    {requests : List Request} {i : Nat} {s : World} (tag : Retained requests)
    (entry : cells.Indexed capture i s)
    (row : capture.replies[i]? = some (ConcreteBlake.exchange requests)) :
    HistoricalAt (cells.Indexed capture (i+1)) s (capture.exchange other requests) (ConcreteBlake.exchange requests) := by
  obtain ⟨pos, clean, ready⟩ := entry
  obtain ⟨value, t, read, same, ht, frame⟩ := cells.read .cursor capture.position i s pos ready
  subst value
  obtain ⟨_, u, write, next, hu, untouched⟩ :=
    cells.write .cursor capture.position i (i+1) t (frame _ _ _ pos) ht
  refine ⟨_, u, ?_, rfl, next, untouched .mismatch _ _ (Or.inl (by decide)) (frame _ _ _ clean), hu⟩
  unfold ScriptTrace.Capture.exchange
  have notOther := Nat.not_lt_of_ge tag
  simp only [notOther, ↓reduceIte]
  refine bind_run (bind_run read rfl) (bind_run (bind_run write rfl) ?_)
  simp only [concrete, ↓reduceIte, ScriptBackend.Backend.localBlake, row, Option.getD_some]
  simp only [ExceptT.bindCont]
  change ((if (ConcreteBlake.exchange requests != ConcreteBlake.exchange requests) then
    (do liftM (capture.mismatch.set true : IO Unit); pure [])
    else pure (ConcreteBlake.exchange requests) : BranchProbe.Transport (List Reply)).run) u = _
  simp only [bne, equalReplies, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Inspection reads the actual false flag and cursor at the exhausted stream. -/
theorem HistoricalCaptureCells.inspect (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (entry : cells.Indexed capture capture.replies.size s) :
    At capture.replayMismatch s fun bad t => bad = false ∧ live t ∧
      At capture.exhausted t (fun exhausted u => exhausted = true ∧ live u) := by
  obtain ⟨pos, flag, ready⟩ := entry
  apply (cells.read .mismatch capture.mismatch false s flag ready).weaken
  intro bad t ⟨same, ht, frame⟩
  refine ⟨same, ht, ?_⟩
  unfold ScriptTrace.Capture.exhausted
  apply (cells.read .cursor capture.position capture.replies.size t (frame _ _ _ pos) ht).bind
  intro a u ⟨same, hu, _⟩
  subst a
  exact At.pure ⟨beq_self_eq_true _, hu⟩

private def Prefix (first last : ReplyStream) : Prop := ∃ rest, last = first ++ rest

private theorem Prefix.refl (b : ReplyStream) : Prefix b b := ⟨#[], Array.append_empty.symm⟩

private theorem Prefix.trans (ab : Prefix a b) (bc : Prefix b c) : Prefix a c := by
  obtain ⟨x, rfl⟩ := ab
  obtain ⟨y, rfl⟩ := bc
  exact ⟨x ++ y, Array.append_assoc⟩

/-- Simulate the signing scheduler against a prefix of the actual retained
array. Monotonicity justifies each intermediate prefix, including all
control-dependent requests, without an availability premise for any reply. -/
private def Replays (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (act : BranchProbe.Transport α) (model : StateM ReplyStream α) : Prop :=
  ∀ prior, Prefix prior (model prior).2 ∧
    ∀ s, cells.Indexed capture prior.size s → Prefix (model prior).2 capture.replies →
      HistoricalAt (cells.Indexed capture (model prior).2.size) s act (model prior).1

private theorem replayLaws (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture) :
    RecordLaws (Replays cells capture) where
  pure := fun a prior => ⟨Prefix.refl prior, fun _ ready _ => HistoricalAt.pure ready a⟩
  bind := by
    intro α β act model next tail first later prior
    let mid := model prior
    obtain ⟨step, run⟩ := first prior
    obtain ⟨last, done⟩ := later mid.1 mid.2
    refine ⟨step.trans last, fun s hs covered => ?_⟩
    obtain ⟨_, t, ran, rfl, ht⟩ := run s hs (last.trans covered)
    obtain ⟨_, u, finished, rfl, hu⟩ := done t ht covered
    exact ⟨_, u, bind_run ran finished, rfl, hu⟩

private theorem replayBatch (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (concrete : capture.concrete = true) (other : List Request → BranchProbe.Transport (List Reply))
    (requests : List Request) (tag : Retained requests) :
    Replays cells capture (capture.exchange other requests) (recordBlake requests) := by
  intro prior
  refine ⟨⟨#[ConcreteBlake.exchange requests], Array.push_eq_append⟩, ?_⟩
  intro s entry planned
  obtain ⟨rest, eq⟩ := planned
  have row : capture.replies[prior.size]? = some (ConcreteBlake.exchange requests) := by
    rw [eq]
    simp [recordBlake, Array.getElem?_append]
  simpa only [recordBlake, Array.size_push] using exchange_indexed cells concrete other tag entry row

private theorem checkEvents {m : Type → Type} [Monad m] {rel}
    (laws : RecordLaws (m := m) rel)
    {exchange : List Request → m (List Reply)}
    (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job txIndex : Nat) (tx : ScriptDigest.TxView) (previous : List Output) (input : Nat)
    (ordinal : Nat) (events signing : List VM.Event) :
    rel (ScriptDigest.checkFromM exchange job txIndex tx previous input ordinal events signing)
      (ScriptDigest.checkFromM recordBlake job txIndex tx previous input ordinal events signing) := by
  induction events generalizing ordinal signing with
  | nil => cases signing <;> exact laws.pure _
  | cons e rest ih =>
    cases e with
    | attempt | hash => exact ih _ _
    | verify trial digest accepted =>
      simp only [ScriptDigest.checkFromM]
      apply laws.bind (records_message laws turn job txIndex tx previous input ordinal trial)
      rintro (_|d)
      · exact laws.pure _
      · dsimp only
        split
        · exact laws.pure _
        · exact ih _ _

private theorem checkMessages {m : Type → Type} [Monad m] {rel}
    (laws : RecordLaws (m := m) rel)
    {exchange : List Request → m (List Reply)}
    (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job : Nat) (work : List ScriptExecution.Work) :
    rel (ScriptExecution.messagesM exchange job work) (ScriptExecution.messagesM recordBlake job work) := by
  induction work with
  | nil => exact laws.pure _
  | cons w ws ih =>
    simp only [ScriptExecution.messagesM, ScriptDigest.checkM]
    apply laws.bind (checkEvents laws turn job w.job.txIndex w.tx w.job.previousOutputs w.input 0 w.events w.signing)
    rintro (_|_)
    · exact laws.pure _
    · exact ih

private def Erases (act : Id α) (model : StateM ReplyStream α) : Prop := ∀ b, (model b).1 = act

private theorem eraseLaws : RecordLaws Erases where
  pure := fun _ _ => rfl
  bind := by
    intro _ _ a b f g same next initial
    change (g (b initial).1 (b initial).2).1 = f a
    rw [next, same]

private def RunsLocally (act : BranchProbe.Transport α) (model : StateM ReplyStream α) : Prop :=
  ∀ prior, act = pure (model prior).1

private theorem localLaws : RecordLaws RunsLocally where
  pure := fun _ _ => rfl
  bind := by
    intro α β act model next tail first later prior
    rw [first prior]
    exact later _ (model prior).2

/-- In the local Script route every reached signing batch is recomputed.
The capture proof's schedule erases to the same staged check, without
requiring a trace reference, cursor, or delivered reply. -/
theorem script_check_local (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (rows : List Receipt) :
    ScriptExecution.checkM (fun request => (pure (ConcreteBlake.exchange request) : BranchProbe.Transport _))
        job projection prepared rows =
      pure (ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job projection prepared rows) := by
  have messages (work : List ScriptExecution.Work) :
      ScriptExecution.messagesM (fun request => (pure (ConcreteBlake.exchange request) : BranchProbe.Transport _))
          job work = pure (ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job work) :=
    (checkMessages localLaws (fun _ _ _ => rfl) job work #[]).trans
      (congrArg pure (checkMessages eraseLaws (fun _ _ _ => rfl) job work #[]))
  unfold ScriptExecution.checkM
  split
  · rw [messages]
    cases ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job
      (ScriptExecution.failedPrefix projection prepared rows) <;> rfl
  · rfl
  · exact messages _

private theorem recordedMessage (job txIndex input ordinal : Nat) (tx : ScriptDigest.TxView)
    (previous : List Output) (trial : VM.Trial) (prior : ReplyStream) :
    (ScriptDigest.messageM recordBlake job txIndex tx previous input ordinal trial prior).1 =
      ScriptDigest.message Model.hash tx previous input trial := by
  refine (records_message eraseLaws (exchange := ConcreteBlake.exchange) (fun _ _ _ => rfl)
    job txIndex tx previous input ordinal trial prior).trans ?_
  cases chosen : ScriptDigest.plan tx previous input trial with
  | error e => rw [ScriptDigest.messageM, ScriptDigest.message, chosen]; rfl
  | ok plan =>
    cases plan with
    | sprout bytes => rw [ScriptDigest.messageM, ScriptDigest.message, chosen]; rfl
    | zip view ctx =>
      rw [ScriptDigest.messageM, chosen, ScriptDigest.message, chosen]
      change (Zcash.Transaction.SignatureDigest.ScriptZip.digestM (m := Id) ConcreteBlake.exchange
        job txIndex (ScriptDigest.signingRequest input ordinal) view ctx >>= _) = _
      rw [Zcash.Transaction.SignatureDigest.ScriptZip.digestM_eq Model.hash ConcreteBlake.exchange
        ConcreteBlake.exchange_truth]
      simp only [bind, Except.bind]
      cases Zcash.Transaction.SignatureDigest.ScriptZip.digest Model.hash view ctx <;> rfl
    | modern node =>
      rw [ScriptDigest.messageM_modern_complete Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
        job txIndex tx previous input ordinal trial chosen, ScriptDigest.message, chosen]
      rfl

/-- At every verification, the source message selects the same hash demand
as the recorder. Its SHA row (if any) is consumed at this exact position. -/
private theorem checkedEvents (job : Nat) (j : Job) (tx : ScriptDigest.TxView)
    (input : Nat) (profile : ScriptLocal.Profile) (ordinal : Nat) (events : List VM.Event)
    (prior : ReplyStream) (p : VM.Primitives) (wire : tx.Wire)
    (source : ∀ t d b, VM.Event.verify t d b ∈ events →
      ScriptDigest.DigestSpec Model.hash p tx j.previousOutputs input t d) :
    let finish := record job j tx input profile ordinal events ⟨prior, #[], #[]⟩
    ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input ordinal events
      finish.signing.toList prior = (.ok (), finish.batches) := by
  induction events generalizing ordinal prior with
  | nil => rfl
  | cons event rest ih =>
    have later := fun t d b mem => source t d b (List.mem_cons_of_mem _ mem)
    cases event with
    | attempt =>
      exact ih (ordinal + 1) prior later
    | hash site alg bytes output =>
      simp only [record, recordEvent, NU8HistoricalVMService.retainHash]
      split
      · have restOk := ih (ordinal + 1) prior later
        rw [NU8HistoricalVMService.record_append job j tx input profile (ordinal + 1) rest prior #[] _]
        rw [NU8HistoricalVMService.record_append job j tx input profile (ordinal + 1) rest prior #[] #[]] at restOk
        exact restOk
      · exact ih (ordinal + 1) prior later
    | verify trial digest accepted =>
      obtain ⟨demand, made, value⟩ := (ScriptDigest.message_iff wire).mpr
        (source trial digest accepted List.mem_cons_self)
      let stage := ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial prior
      have head : stage.1 = .ok demand := (recordedMessage job j.txIndex input ordinal tx
        j.previousOutputs trial prior).trans made
      have restOk := ih (ordinal + 1) stage.2 later
      let finish := record job j tx input profile (ordinal + 1) rest
        (NU8HistoricalVMService.verifyRecord trial digest ⟨prior, #[], #[]⟩ stage)
      simp only [ScriptDigest.checkFromM]
      change (let (ans, state) := stage;
        (match ans with
        | .error e => (pure (Except.error e) : StateM ReplyStream (Except ScriptDigest.Error Unit))
        | .ok computed =>
          match ScriptDigest.consume trial digest finish.signing.toList computed with
          | .error e => (pure (Except.error e) : StateM ReplyStream (Except ScriptDigest.Error Unit))
          | .ok remaining => ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input
            (ordinal + 1) rest remaining) state) = (Except.ok (), finish.batches)
      dsimp only [finish, NU8HistoricalVMService.verifyRecord]
      generalize stage = answer at head restOk ⊢
      obtain ⟨observed, batches⟩ := answer
      change observed = .ok demand at head
      subst observed
      cases demand with
      | ready d =>
        have same : d.val = digest := value
        simpa only [ScriptDigest.consume, same, ↓reduceIte] using restOk
      | sha256d bytes =>
        have width : digest.size = 32 := value ▸ (p.hash .hash256 bytes).property
        rw [NU8HistoricalVMService.record_append job j tx input profile (ordinal + 1) rest batches
          (#[].push (.hash trial.candidate.site .hash256 bytes digest)) #[]]
        rw [NU8HistoricalVMService.record_append job j tx input profile (ordinal + 1) rest batches #[] #[]] at restOk
        simpa only [Array.toList_append, Array.empty_append, Array.toList_push, Array.toList_empty,
          List.nil_append, List.singleton_append, ScriptDigest.consume, width, and_self, ↓reduceIte] using restOk

/-- The selected local owners agree with the same primitive interpretation as
the VM. Unowned calls (including residual HASH160) remain independent. -/
structure ProfileAgreement (profile : ScriptLocal.Profile) (p : VM.Primitives) : Prop where
  hash : ∀ owned, profile.hash = some owned → ∀ algorithm input, (p.hash algorithm input).val = (owned algorithm input).val
  sha256 : profile.enabled = true → profile.hash = none →
    ∀ bytes, (p.hash .sha256 bytes).val = (Zcash.Primitives.Sha256.hash bytes).val
  hash256 : profile.enabled = true → profile.hash = none →
    ∀ bytes, (p.hash .hash256 bytes).val = (Zcash.Primitives.Sha256.double bytes).val
  verify : ∀ owned, profile.verify = some owned → ∀ key der digest, p.verify key der digest = owned key der digest

private def EventMeaning (p : VM.Primitives) (event : VM.Event) : Prop :=
  VM.Meaning p event ∧ match event with
  | .verify _ digest _ => digest.size = 32
  | _ => True

private theorem ProfileAgreement.event {profile p event} (source : ProfileAgreement profile p)
    (enabled : profile.enabled = true) (exactEvent : EventMeaning p event) : profile.eventCheck event = true := by
  obtain ⟨truth, width⟩ := exactEvent
  cases event with
  | attempt => rfl
  | hash site algorithm input output =>
    cases owned : profile.hash with
    | none =>
      cases algorithm <;> simp only [ScriptLocal.Profile.eventCheck, owned, ScriptSha.eventCheck]
      case sha256 =>
        change output = (p.hash .sha256 input).val at truth
        simp [truth, source.sha256 enabled owned]
      case hash256 =>
        change output = (p.hash .hash256 input).val at truth
        simp [truth, source.hash256 enabled owned]
    | some hash =>
      change output = (p.hash algorithm input).val at truth
      simp [ScriptLocal.Profile.eventCheck, owned, truth, source.hash hash owned]
  | verify trial digest result =>
    cases owned : profile.verify with
    | none => simp [ScriptLocal.Profile.eventCheck, owned]
    | some verify =>
      change digest.size = 32 at width
      change result = p.verify trial.candidate.key trial.der digest at truth
      simp [ScriptLocal.Profile.eventCheck, owned, width, truth, source.verify verify owned]

private theorem record_signing {p : VM.Primitives} {tx : ScriptDigest.TxView} (wire : tx.Wire)
    (job : Nat) (j : Job) (input : Nat) (profile : ScriptLocal.Profile) (ordinal : Nat)
    (events : List VM.Event) (cells : NU8HistoricalVMService.TraceCells)
    (truth : ∀ e ∈ cells.signing.toList, EventMeaning p e)
    (source : ∀ t d b, VM.Event.verify t d b ∈ events →
      ScriptDigest.DigestSpec Model.hash p tx j.previousOutputs input t d) :
    ∀ e ∈ (record job j tx input profile ordinal events cells).signing.toList, EventMeaning p e := by
  induction events generalizing ordinal cells with
  | nil => exact truth
  | cons event rest ih =>
    rw [record]
    apply ih
    · cases event with
      | attempt => exact truth
      | hash site alg input output =>
        simp only [recordEvent, NU8HistoricalVMService.retainHash]
        split <;> exact truth
      | verify t d b =>
        obtain ⟨demand, made, value⟩ := (ScriptDigest.message_iff wire).mpr
          (source t d b List.mem_cons_self)
        simp only [recordEvent, NU8HistoricalVMService.verifyRecord,
          (recordedMessage job j.txIndex input ordinal tx j.previousOutputs t cells.batches).trans made]
        cases demand with
        | ready => exact truth
        | sha256d preimage =>
          intro e mem
          rw [Array.toList_push] at mem
          rcases List.mem_append.mp mem with prior | first
          · exact truth e prior
          · simp only [List.mem_singleton] at first
            subst e
            exact ⟨value.symm, trivial⟩
    · exact fun t d b mem => source t d b (List.mem_cons_of_mem _ mem)

private theorem InputInventory.truthful
    (inventory : InputInventory (VMFact sha raw projection prepared p job profile) j tx i wires coins rows
      replies hashes failed) :
    ∀ row ∈ rows, (∀ e ∈ row.events, EventMeaning p e) ∧ (∀ e ∈ row.signing, EventMeaning p e) := by
  have one (i wire coin out) (fact : VMFact sha raw projection prepared p job profile j tx i wire coin out) :
      (∀ e ∈ out.events, EventMeaning p e) ∧ (∀ e ∈ out.signing.toList, EventMeaning p e) := by
    obtain ⟨events, verdict, source, rfl⟩ := fact
    have wire := (ScriptSigningCapacity.selected_extent source.block source.shape source.selected).1
    refine ⟨fun e mem => ⟨source.primitive e mem, ?_⟩,
      record_signing wire job j i profile 0 events ⟨#[], #[], #[]⟩ (by simp) source.message⟩
    cases e with
    | attempt | hash => trivial
    | verify trial digest result =>
      obtain ⟨demand, _, same⟩ := (ScriptDigest.message_iff wire).mpr (source.message trial digest result mem)
      change digest.size = 32
      rw [← same]
      cases demand with
      | ready d => exact d.property
      | sha256d b => exact (p.hash .hash256 b).property
  induction inventory with
  | nil => simp
  | next fact _ _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact one _ _ _ _ fact
    · exact ih row tail
  | stop fact _ =>
    intro row mem
    have eq := List.mem_singleton.mp mem
    subst row
    exact one _ _ _ _ fact

private theorem ReceiptInventory.truthful
    (inventory : ReceiptInventory (VMFact sha raw projection prepared p job profile)
      projection prepared failed original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none) :
    ∀ r ∈ receipts, ∀ transcript, r.scriptExecution = some transcript →
      ∀ row ∈ transcript.inputs, (∀ e ∈ row.events, EventMeaning p e) ∧
        (∀ e ∈ row.signing, EventMeaning p e) := by
  induction inventory with
  | nil => simp
  | skipped _ ih | unselected _ _ ih =>
    intro r mem t trace
    rcases List.mem_cons.mp mem with rfl | later
    · rw [clean _ (by simp)] at trace; cases trace
    · exact ih (fun r mem => clean r (by simp [mem])) r later t trace
  | selected _ _ inputs _ ih =>
    intro r mem t trace
    rcases List.mem_cons.mp mem with rfl | later
    · cases Option.some.inj trace
      exact inputs.truthful
    · exact ih (fun r mem => clean r (by simp [mem])) r later t trace

/-- The per-profile final gate is derived from source primitive meanings of
all reached events, including the separately recorded Sprout signing rows. -/
theorem ReceiptInventory.profileChecked
    (inventory : ReceiptInventory (VMFact sha raw projection prepared p job profile)
      projection prepared failed original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (source : ProfileAgreement profile p) : profile.check receipts = true := by
  have traces := inventory.truthful clean
  cases mode : profile.enabled with
  | false => simp [ScriptLocal.Profile.check, mode]
  | true =>
    simp only [ScriptLocal.Profile.check, mode, Bool.not_true, Bool.false_or]
    apply List.all_eq_true.mpr
    intro r mem
    cases transcript : r.scriptExecution with
    | none => rfl
    | some t =>
      apply List.all_eq_true.mpr
      intro row inRow
      obtain ⟨events, signing⟩ := traces r mem t transcript row inRow
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun e hit => source.event mode (events e hit)),
        List.all_eq_true.mpr (fun e hit => source.event mode (signing e hit))⟩

private def receiptWork (projection : MixedBlockProjection.Projection) (prepared : Prepared) (r : Receipt) :
    List ScriptExecution.Work :=
  match ScriptExecution.selected projection prepared r.job, r.scriptExecution with
  | some tx, some t => t.inputs.map (ScriptExecution.workFor tx r.job)
  | _, _ => []

private theorem InputInventory.successful
    (inventory : InputInventory fact j tx i wires coins rows replies hashes failed)
    (legal : ∀ i wire coin out, fact j tx i wire coin out → out.verdict = .ok ()) :
    failed = false := by
  induction inventory with
  | nil => rfl
  | next _ _ _ ih => exact ih
  | stop vm failed => cases failed.symm.trans (legal _ _ _ _ vm)

private theorem InputInventory.checked {j tx i wires coins rows replies hashes failed}
    (inventory : InputInventory (VMFact sha raw projection prepared prim job profile)
      j tx i wires coins rows replies hashes failed) (success : failed = false) :
    ScriptExecution.replayInputs tx j i wires coins rows = .ok () ∧
    ∀ tail prior, ScriptExecution.messagesM recordBlake job
      (rows.map (ScriptExecution.workFor tx j) ++ tail) prior =
        ScriptExecution.messagesM recordBlake job tail (prior ++ replies) := by
  induction inventory with
  | nil => exact ⟨rfl, fun _ _ => by rw [Array.append_empty]; rfl⟩
  | @next i wire coin out wires coins rows replies hashes failed fact succeeded _ ih =>
    obtain ⟨events, verdict, source, rfl⟩ := fact
    have same : verdict = .ok () := succeeded
    subst verdict
    have replay := (ScriptExecution.replay_exact tx i wire coin events (.ok ())).mpr source.evaluation
    have txWire := (ScriptSigningCapacity.selected_extent source.block source.shape source.selected).1
    have ih := ih success
    refine ⟨by simp [ScriptExecution.replayInputs, DriveOutput.ofEvents, replay, ih.1], fun tail prior => ?_⟩
    have checked := checkedEvents job j tx i profile 0 events prior prim txWire source.message
    rw [NU8HistoricalVMService.record_append job j tx i profile 0 events prior #[] #[]] at checked
    simp only [Array.empty_append] at checked
    simp only [DriveOutput.ofEvents, List.map_cons, List.cons_append, ScriptExecution.messagesM,
      ScriptExecution.workFor, ScriptDigest.checkM]
    change (let (ans, state) := (ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs i 0 events
        (record job j tx i profile 0 events ⟨#[], #[], #[]⟩).signing.toList prior);
      (match ans with
      | .error e => (pure (Except.error (ScriptExecution.Error.signing e)) :
          StateM ReplyStream (Except ScriptExecution.Error Unit))
      | .ok _ => ScriptExecution.messagesM recordBlake job (List.map (ScriptExecution.workFor tx j) rows ++ tail)) state) = _
    rw [checked]
    rw [← Array.append_assoc]
    exact ih.2 tail _
  | stop => contradiction

/-- Every Script job must select an original wire occurrence. In successful
inventories this is the only contextual requirement not carried by a row. -/
def ScriptSites (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, r.job.kind = .scripts → r.job.txIndex < projection.view.transactions.length

/-- Each source drive reached in this accepted inventory has a positive
relational VM verdict, independently of capture and receipt checking. -/
def SuccessfulDrives (fact : DriveFact) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, ∀ tx i wire coin out, fact r.job tx i wire coin out → out.verdict = .ok ()

private theorem ReceiptInventory.checked {failed}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared failed original receipts replies hashes)
    (successful : failed = false)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (sites : ScriptSites projection original)
    (legal : SuccessfulDrives (VMFact sha raw projection prepared prim job profile) original) :
    ScriptExecution.collect projection prepared receipts = .ok (receipts.flatMap (receiptWork projection prepared)) ∧
    ∀ tail prior, ScriptExecution.messagesM recordBlake job
      (receipts.flatMap (receiptWork projection prepared) ++ tail) prior =
        ScriptExecution.messagesM recordBlake job tail (prior ++ replies) := by
  induction inventory with
  | nil => exact ⟨rfl, fun _ _ => by rw [Array.append_empty]; rfl⟩
  | skipped => contradiction
  | @unselected original enriched replies hashes r absent _ ih =>
    obtain ⟨collected, recorded⟩ := ih successful (fun r mem => clean r (by simp [mem]))
      (fun r mem => sites r (by simp [mem])) (fun r mem => legal r (by simp [mem]))
    have notScript : r.job.kind ≠ .scripts := by
      intro script
      have index := sites r (by simp) script
      simp [ScriptExecution.selected, script, List.getElem?_eq_getElem index] at absent
    exact ⟨by simp [ScriptExecution.collect, ScriptExecution.inspect, receiptWork, absent, notScript,
      clean r (by simp), collected, bind, Except.bind, pure, Except.pure],
      by simpa [receiptWork, absent] using recorded⟩
  | @selected tx rows rs hs failed original enriched replies hashes r chosen allowed inputs _ ih =>
    have failure := inputs.successful (legal r (by simp) tx)
    obtain ⟨replayed, first⟩ := inputs.checked failure
    obtain ⟨collected, recorded⟩ := ih failure (fun r mem => clean r (by simp [mem]))
      (fun r mem => sites r (by simp [mem])) (fun r mem => legal r (by simp [mem]))
    refine ⟨?_, fun tail prior => ?_⟩
    · simp [ScriptExecution.collect, ScriptExecution.inspect, receiptWork, chosen, allowed,
        replayed, collected, bind, Except.bind, pure, Except.pure]
    · simp only [List.flatMap_cons, receiptWork, chosen, List.append_assoc]
      rw [first, recorded, Array.append_assoc]

/-- Independent successful VM paths derive both the concrete pure checker
result and live replay on exactly the ordered captured stream. -/
theorem ReceiptInventory.replay
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared false original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (sites : ScriptSites projection original)
    (legal : SuccessfulDrives (VMFact sha raw projection prepared prim job profile) original)
    (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (rowEq : capture.receipts = receipts) (replyEq : capture.replies = replies)
    (concrete : capture.concrete = true) :
    ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job projection prepared capture.receipts = .ok () ∧
    ∀ other s, cells.Indexed capture 0 s →
      HistoricalAt (cells.Indexed capture capture.replies.size) s
        (ScriptExecution.checkM (capture.exchange other) job projection prepared capture.receipts) (.ok ()) := by
  obtain ⟨collected, recorded⟩ := inventory.checked rfl clean sites legal
  have check := recorded [] #[]
  simp only [List.append_nil, Array.empty_append, ScriptExecution.messagesM] at check
  rw [rowEq]
  simp only [ScriptExecution.checkM, collected]
  refine ⟨(checkMessages eraseLaws (fun _ _ _ => rfl) job _ #[]).symm.trans (congrArg Prod.fst check), ?_⟩
  intro other s entry
  have turn := (checkMessages (replayLaws cells capture) (replayBatch cells concrete other) job
    (receipts.flatMap (receiptWork projection prepared)) #[]).2
  rw [check, ← replyEq] at turn
  exact turn s entry (Prefix.refl _)

end Zcash.Runtime.NU8HistoricalCapture
