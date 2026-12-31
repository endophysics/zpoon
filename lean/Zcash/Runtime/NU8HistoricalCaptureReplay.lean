module

import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.NU8HistoricalCaptureVM
public import Zcash.Runtime.NU8HistoricalAttemptTrees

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

private theorem recordStepBatches (job : Nat) (j : Job) (tx : ScriptDigest.TxView)
    (input : Nat) (profile : ScriptLocal.Profile) (ordinal : Nat) (c : NU8HistoricalVMService.TraceCells)
    (trial : VM.Trial) (digest : ByteArray) (accepted : Bool) :
    (recordEvent job j tx input profile ordinal (.verify trial digest accepted) c).batches =
      (ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial c.batches).2 := by
  simp only [recordEvent, NU8HistoricalVMService.verifyRecord]
  split <;> rfl

private theorem checkedEvents (job : Nat) (j : Job) (tx : ScriptDigest.TxView)
    (input : Nat) (profile : ScriptLocal.Profile) (ordinal : Nat) (events signing : List VM.Event)
    (c : NU8HistoricalVMService.TraceCells)
    (success : (ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input ordinal events signing c.batches).1 = .ok ()) :
    (ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input ordinal events signing c.batches).2 =
      (record job j tx input profile ordinal events c).batches := by
  induction events generalizing ordinal signing c with
  | nil => cases signing <;> rfl
  | cons e rest ih =>
    rw [record]
    cases e with
    | attempt => exact ih _ _ _ success
    | hash site alg bytes output =>
      have eq : (recordEvent job j tx input profile ordinal (.hash site alg bytes output) c).batches = c.batches := by
        simp only [recordEvent, NU8HistoricalVMService.retainHash]
        split <;> rfl
      have tail := ih (ordinal+1) signing (recordEvent job j tx input profile ordinal (.hash site alg bytes output) c)
        (by simpa only [eq, ScriptDigest.checkFromM] using success)
      simpa only [eq, ScriptDigest.checkFromM] using tail
    | verify trial digest accepted =>
      let stage := ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial c.batches
      let tail (res : Except ScriptDigest.Error ScriptDigest.Demand) : StateM ReplyStream (Except ScriptDigest.Error Unit) :=
        match res with
        | .error e => pure (.error e)
        | .ok demand => match ScriptDigest.consume trial digest signing demand with
          | .error e => pure (.error e)
          | .ok more => ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input (ordinal+1) rest more
      have unrolled :
          ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input ordinal
              (.verify trial digest accepted :: rest) signing c.batches =
            tail stage.1 stage.2 := by rw [ScriptDigest.checkFromM]; rfl
      rw [unrolled] at success ⊢
      cases res : stage.1 with
      | error => simp only [tail, res] at success; cases success
      | ok demand =>
        cases consumed : ScriptDigest.consume trial digest signing demand with
        | error => simp only [tail, res, consumed] at success; cases success
        | ok more =>
          simp only [tail, res, consumed] at success ⊢
          have eq := recordStepBatches job j tx input profile ordinal c trial digest accepted
          have done := ih (ordinal+1) more (recordEvent job j tx input profile ordinal (.verify trial digest accepted) c)
            (by simpa only [eq] using success)
          simpa only [eq] using done

private def receiptWork (projection : MixedBlockProjection.Projection) (prepared : Prepared) (r : Receipt) :
    List ScriptExecution.Work :=
  match ScriptExecution.selected projection prepared r.job, r.scriptExecution with
  | some tx, some t => t.inputs.map (ScriptExecution.workFor tx r.job)
  | _, _ => []

private theorem workOfCollect {projection prepared receipts work}
    (passed : ScriptExecution.collect projection prepared receipts = .ok work) :
    work = receipts.flatMap (receiptWork projection prepared) := by
  induction receipts generalizing work with
  | nil => cases passed; rfl
  | cons r rs ih =>
    cases one : ScriptExecution.inspect projection prepared r with
    | error e => simp only [ScriptExecution.collect, one] at passed; split at passed <;> cases passed
    | ok inputs =>
      cases tail : ScriptExecution.collect projection prepared rs with
      | error e => simp [ScriptExecution.collect, one, tail, bind, Except.bind] at passed
      | ok rest =>
        have merged : work = inputs ++ rest := by
          simpa [ScriptExecution.collect, one, tail, bind, Except.bind, pure, Except.pure] using passed.symm
        rw [merged, ih tail]
        congr 1
        unfold ScriptExecution.inspect at one
        unfold receiptWork
        split at one
        · rename_i selected clean
          simp only [selected, clean]
          split at one <;> cases one <;> rfl
        · rename_i tx t selected someTrace
          simp only [selected, someTrace]
          split at one
          · cases one
          · split at one
            · split at one <;> cases one <;> rfl
            · cases one
        · cases one

/-- Isolate the head check's raw state and the recursive check's result. -/
private theorem messagesStep (job : Nat) (w : ScriptExecution.Work) (rest : List ScriptExecution.Work)
    (prior : ReplyStream) :
    ScriptExecution.messagesM recordBlake job (w :: rest) prior =
      let head := ScriptDigest.checkM recordBlake job w.job.txIndex w.tx w.job.previousOutputs w.input w.events w.signing prior
      match head.1 with
      | .error e => (.error (.signing e), head.2)
      | .ok _ => ScriptExecution.messagesM recordBlake job rest head.2 := by
  rw [ScriptExecution.messagesM]
  change (let (result, state) :=
    ScriptDigest.checkM recordBlake job w.job.txIndex w.tx w.job.previousOutputs w.input w.events w.signing prior;
    (match result with
    | .error e => (pure (.error (.signing e)) : StateM ReplyStream (Except ScriptExecution.Error Unit))
    | .ok _ => ScriptExecution.messagesM recordBlake job rest) state) = _
  generalize ScriptDigest.checkM recordBlake job w.job.txIndex w.tx w.job.previousOutputs w.input w.events w.signing prior = head
  rcases head with ⟨error | value, state⟩ <;> rfl

private theorem checkSplit (job : Nat) (first last : List ScriptExecution.Work) (prior : ReplyStream)
    (passed : (ScriptExecution.messagesM recordBlake job (first ++ last) prior).1 = .ok ()) :
    let mid := ScriptExecution.messagesM recordBlake job first prior
    mid.1 = .ok () ∧ ScriptExecution.messagesM recordBlake job (first ++ last) prior =
      ScriptExecution.messagesM recordBlake job last mid.2 := by
  induction first generalizing prior with
  | nil => exact ⟨rfl, rfl⟩
  | cons w rest ih =>
    simp only [List.cons_append, messagesStep] at passed ⊢
    cases checked : (ScriptDigest.checkM recordBlake job w.job.txIndex w.tx w.job.previousOutputs
        w.input w.events w.signing prior).1 with
    | error => simp only [checked] at passed; cases passed
    | ok token =>
      simp only [checked] at passed ⊢
      exact ih _ passed

private theorem InputInventory.checkedStream
    (inventory : InputInventory (VMFact sha raw projection prepared prim job profile)
      j tx i wires coins rows replies hashes failed) (prior : ReplyStream)
    (success : (ScriptExecution.messagesM recordBlake job (rows.map (ScriptExecution.workFor tx j)) prior).1 = .ok ()) :
    (ScriptExecution.messagesM recordBlake job (rows.map (ScriptExecution.workFor tx j)) prior).2 = prior ++ replies := by
  induction inventory generalizing prior with
  | nil => simp only [Array.append_empty]; rfl
  | @next i wire coin out wires coins rows replies hashes failed fact _ _ ih =>
    obtain ⟨events, verdict, _, rfl⟩ := fact
    simp only [List.map_cons, messagesStep, ScriptExecution.workFor, DriveOutput.ofEvents] at success ⊢
    cases checked : (ScriptDigest.checkM recordBlake job j.txIndex tx j.previousOutputs i events
        (record job j tx i profile 0 events ⟨#[], #[], #[]⟩).signing.toList prior).1 with
    | error => simp only [checked] at success; cases success
    | ok token =>
      cases token
      simp only [checked] at success ⊢
      have row := (checkedEvents job j tx i profile 0 _ _ ⟨prior, #[], #[]⟩ checked).trans
        (congrArg NU8HistoricalVMService.TraceCells.batches
          (NU8HistoricalVMService.record_append job j tx i profile 0 events prior #[] #[]))
      change (ScriptDigest.checkM recordBlake job j.txIndex tx j.previousOutputs i events _ prior).2 =
        prior ++ (record job j tx i profile 0 events ⟨#[], #[], #[]⟩).batches at row
      rw [row] at success ⊢
      simpa only [Array.append_assoc] using ih _ success
  | @stop i wire coin out cause wires coins fact _ =>
    obtain ⟨events, verdict, _, rfl⟩ := fact
    simp only [List.map_cons, messagesStep, ScriptExecution.workFor, DriveOutput.ofEvents] at success ⊢
    cases checked : (ScriptDigest.checkM recordBlake job j.txIndex tx j.previousOutputs i events
        (record job j tx i profile 0 events ⟨#[], #[], #[]⟩).signing.toList prior).1 with
    | error => simp only [checked] at success; cases success
    | ok token =>
      cases token
      exact (checkedEvents job j tx i profile 0 _ _ ⟨prior, #[], #[]⟩ checked).trans
        (congrArg NU8HistoricalVMService.TraceCells.batches
          (NU8HistoricalVMService.record_append job j tx i profile 0 events prior #[] #[]))

private theorem ReceiptInventory.checkedStream
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared failed original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none) (prior : ReplyStream)
    (success : (ScriptExecution.messagesM recordBlake job (receipts.flatMap (receiptWork projection prepared)) prior).1 = .ok ()) :
    (ScriptExecution.messagesM recordBlake job (receipts.flatMap (receiptWork projection prepared)) prior).2 = prior ++ replies := by
  induction inventory generalizing prior with
  | nil => simp only [Array.append_empty]; rfl
  | @skipped receipts enriched replies hashes r _ ih | @unselected receipts enriched replies hashes r _ _ ih =>
    have empty : receiptWork projection prepared r = [] := by
      simp [receiptWork, clean r (by simp)]
    simp only [List.flatMap_cons, empty, List.nil_append] at success ⊢
    exact ih (fun r mem => clean r (by simp [mem])) prior success
  | selected chosen _ inputs _ ih =>
    simp only [List.flatMap_cons, receiptWork, chosen] at success ⊢
    obtain ⟨head, joined⟩ := checkSplit _ _ _ _ success
    rw [joined] at success ⊢
    rw [inputs.checkedStream prior head] at success ⊢
    rw [← Array.append_assoc]
    exact ih (fun r mem => clean r (by simp [mem])) _ success

/-- A successful ideal Script check determines which branches reach the
consumer. Its actual exchange reads precisely the ordered captured stream. -/
theorem ReceiptInventory.replay
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared false original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none) (cells : HistoricalCaptureCells live)
    (capture : ScriptTrace.Capture) (rowEq : capture.receipts = receipts) (replyEq : capture.replies = replies)
    (concrete : capture.concrete = true) (other : List Request → BranchProbe.Transport (List Reply))
    (success : ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job projection prepared capture.receipts = .ok ())
    (entry : cells.Indexed capture 0 s) :
    HistoricalAt (cells.Indexed capture capture.replies.size) s
      (ScriptExecution.checkM (capture.exchange other) job projection prepared capture.receipts) (.ok ()) := by
  rw [rowEq] at success ⊢
  unfold ScriptExecution.checkM at success ⊢
  cases collected : ScriptExecution.collect projection prepared receipts with
  | error e =>
    rw [collected] at success
    cases e <;> try cases success
    case script tx i cause =>
      change (match ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job
        (ScriptExecution.failedPrefix projection prepared receipts) with
        | .error e => Except.error e
        | .ok _ => Except.error (.script tx i cause)) = .ok () at success
      split at success <;> cases success
  | ok work =>
    simp only [collected] at success ⊢
    have checked : (ScriptExecution.messagesM recordBlake job work #[]).1 = .ok () :=
      (checkMessages eraseLaws (fun _ _ _ => rfl) job work #[]).trans success
    have stream : (ScriptExecution.messagesM recordBlake job work #[]).2 = capture.replies := by
      rw [workOfCollect collected] at checked ⊢
      simpa only [Array.empty_append, replyEq] using inventory.checkedStream clean #[] checked
    have covered : Prefix (ScriptExecution.messagesM recordBlake job work #[]).2 capture.replies :=
      stream ▸ Prefix.refl capture.replies
    have ran := (checkMessages (replayLaws cells capture) (replayBatch cells concrete other) job work #[]).2 s entry covered
    simpa only [stream, checked] using ran

end Zcash.Runtime.NU8HistoricalCapture
