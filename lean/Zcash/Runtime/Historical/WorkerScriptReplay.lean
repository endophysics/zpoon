module

public import Zcash.Runtime.Historical.WorkerScriptVM
public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.Historical.BranchState
public import Zcash.Validation.Historical.ScriptExecutionProofs
import all Init.System.ST
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.ScriptBackend

@[expose] public section

namespace Zcash.Runtime.Historical.WorkerScriptReplay

open BranchProbe (Transport)
open BranchProbe.WorkerReplay (At World)
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 Zcash.Pools.Transparent.Script
open Batch (Request Reply)
open WorkerScriptCapture WorkerScriptVM

abbrev ReplayAt (live : World → Prop) (s : World) (act : Transport α) (expected : α) : Prop :=
  ∃ t, act.run s = .ok (.ok expected) t ∧ live t

private theorem ReplayAt.pure {live : World → Prop} {s : World} (ready : live s) (a : α) :
    ReplayAt live s (pure a) a := ⟨s, rfl, ready⟩

private theorem bindIO {act : IO α} {next : α → IO β} {s t a}
    {out : EST.Out IO.Error IO.RealWorld β}
    (first : act s = .ok a t) (after : next a t = out) : (act >>= next) s = out := by
  change EST.bind act next s = _
  simp only [EST.bind, first, after]

private theorem bindTransport {act : Transport α} {next : α → Transport β} {s t a}
    {out : EST.Out IO.Error IO.RealWorld (Except Zcash.Chain.Historical.Branch.Failure β)}
    (first : act.run s = .ok (.ok a) t) (after : (next a).run t = out) :
    (act >>= next).run s = out := by
  change EST.bind act.run (ExceptT.bindCont next) s = _
  simp only [EST.bind, first, ExceptT.bindCont]
  exact after

abbrev ReplyStream := Array (List Reply)

def Indexed (cells : HistoricalCaptureCells live)
    (capture : ScriptTrace.Capture) (position : Nat) (s : World) : Prop :=
  cells.Holds .cursor capture.position position s ∧ cells.Holds .mismatch capture.mismatch false s ∧ live s

private theorem equalReplies (rows : List Reply) : (rows == rows) = true := by
  simp

private theorem exchange_indexed (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (other : List Request → BranchProbe.Transport (List Reply))
    {requests : List Request} {i : Nat} {s : World} (tag : Retained requests)
    (entry : Indexed cells capture i s)
    (row : capture.replies[i]? = some (ConcreteBlake.exchange requests)) :
    ReplayAt (Indexed cells capture (i+1)) s (capture.exchange other requests) (ConcreteBlake.exchange requests) := by
  obtain ⟨pos, clean, ready⟩ := entry
  obtain ⟨value, t, read, same, ht, frame⟩ := cells.read .cursor capture.position i s pos ready
  subst value
  obtain ⟨_, u, write, next, hu, untouched⟩ :=
    cells.write .cursor capture.position i (i+1) t (frame _ _ _ pos) ht
  refine ⟨u, ?_, next, untouched .mismatch _ _ (Or.inl (by decide)) (frame _ _ _ clean), hu⟩
  unfold ScriptTrace.Capture.exchange
  have notOther := Nat.not_lt_of_ge tag
  simp only [notOther, ↓reduceIte]
  refine bindTransport (act := liftM (capture.position.get : IO Nat)) (bindIO read rfl)
    (bindTransport (act := liftM (capture.position.set (i+1) : IO Unit)) (bindIO write rfl) ?_)
  cases concrete : capture.concrete
  · simp only [Bool.false_eq_true, ↓reduceIte, row, Option.getD_some]
    rfl
  simp only [↓reduceIte, ScriptBackend.Backend.localBlake, row, Option.getD_some]
  refine bindTransport (act := liftM (pure (ConcreteBlake.exchange requests) : IO (List Reply))) rfl ?_
  change ((if (ConcreteBlake.exchange requests != ConcreteBlake.exchange requests) then
    (do liftM (capture.mismatch.set true : IO Unit); pure [])
    else pure (ConcreteBlake.exchange requests) : BranchProbe.Transport (List Reply)).run) u = _
  simp only [bne, equalReplies, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Inspection reads the actual false flag and cursor at the exhausted stream. -/
theorem inspect (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (entry : Indexed cells capture capture.replies.size s) :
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

@[no_expose] def selectedInspector (p : BranchProbe.Providers)
    (fallback : List Request → Transport (List Reply)) (capture : ScriptTrace.Capture)
    (rounds : IO.Ref (Array Lean.Json)) (noteJob : Nat) (rows : List Receipt) :=
  (BranchProbe.authorizeExchanges p fallback capture rounds noteJob rows).inspect

/-- The selected authorizer's real postflight reads these same replay cells
and accepts an otherwise successful check without retiring a good stream. -/
theorem inspectAccepted (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (entry : Indexed cells capture capture.replies.size s) :
    ReplayAt live s (selectedInspector p fallback capture rounds noteJob rows (.ok accepted)) () := by
  obtain ⟨bad, t, readFlag, rfl, _, checked⟩ := inspect cells entry
  obtain ⟨exhausted, u, readCursor, rfl, ready⟩ := checked
  refine ⟨u, ?_, ready⟩
  unfold selectedInspector BranchProbe.authorizeExchanges
  refine bindTransport (act := liftM capture.replayMismatch) (bindIO readFlag rfl) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine bindTransport (act := liftM capture.exhausted) (bindIO readCursor rfl) ?_
  rfl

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
    ∀ s, Indexed cells capture prior.size s → Prefix (model prior).2 capture.replies →
      ReplayAt (Indexed cells capture (model prior).2.size) s act (model prior).1

private theorem replayLaws (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture) :
    RecordLaws (Replays cells capture) where
  pure := fun a prior => ⟨Prefix.refl prior, fun _ ready _ => ReplayAt.pure ready a⟩
  bind := by
    intro α β act model next tail first later prior
    let mid := model prior
    obtain ⟨step, run⟩ := first prior
    obtain ⟨last, done⟩ := later mid.1 mid.2
    refine ⟨step.trans last, fun s hs covered => ?_⟩
    obtain ⟨t, ran, ht⟩ := run s hs (last.trans covered)
    obtain ⟨u, finished, hu⟩ := done t ht covered
    exact ⟨u, bindTransport ran finished, hu⟩

private theorem replayBatch (cells : HistoricalCaptureCells live) {capture : ScriptTrace.Capture}
    (other : List Request → BranchProbe.Transport (List Reply))
    (requests : List Request) (tag : Retained requests) :
    Replays cells capture (capture.exchange other requests) (recordBlake requests) := by
  intro prior
  refine ⟨⟨#[ConcreteBlake.exchange requests], Array.push_eq_append⟩, ?_⟩
  intro s entry planned
  obtain ⟨rest, eq⟩ := planned
  have row : capture.replies[prior.size]? = some (ConcreteBlake.exchange requests) := by
    rw [eq]
    simp [recordBlake, Array.getElem?_append]
  simpa only [recordBlake, Array.size_push] using exchange_indexed cells other tag entry row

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
    (input : Nat) (profile : ScriptLocal.Profile) (localSha : Bool) (ordinal : Nat) (events : List VM.Event)
    (prior : ReplyStream) (p : VM.Primitives) (wire : tx.Wire)
    (source : ∀ t d b, VM.Event.verify t d b ∈ events →
      ScriptDigest.DigestSpec Model.hash p tx j.previousOutputs input t d) :
    let finish := record job j tx input profile localSha ordinal events ⟨prior, #[], #[]⟩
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
      simp only [record, recordEvent, WorkerScriptVM.retainHash]
      split
      · have restOk := ih (ordinal + 1) prior later
        rw [WorkerScriptVM.record_append job j tx input profile localSha (ordinal + 1) rest prior #[] _]
        rw [WorkerScriptVM.record_append job j tx input profile localSha (ordinal + 1) rest prior #[] #[]] at restOk
        exact restOk
      · exact ih (ordinal + 1) prior later
    | verify trial digest accepted =>
      obtain ⟨demand, made, value⟩ := (ScriptDigest.message_iff wire).mpr
        (source trial digest accepted List.mem_cons_self)
      let stage := ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial prior
      have head : stage.1 = .ok demand := (recordedMessage job j.txIndex input ordinal tx
        j.previousOutputs trial prior).trans made
      have restOk := ih (ordinal + 1) stage.2 later
      let finish := record job j tx input profile localSha (ordinal + 1) rest
        (WorkerScriptVM.verifyRecord trial digest ⟨prior, #[], #[]⟩ stage)
      simp only [ScriptDigest.checkFromM]
      change (let (ans, state) := stage;
        (match ans with
        | .error e => (pure (Except.error e) : StateM ReplyStream (Except ScriptDigest.Error Unit))
        | .ok computed =>
          match ScriptDigest.consume trial digest finish.signing.toList computed with
          | .error e => (pure (Except.error e) : StateM ReplyStream (Except ScriptDigest.Error Unit))
          | .ok remaining => ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs input
            (ordinal + 1) rest remaining) state) = (Except.ok (), finish.batches)
      dsimp only [finish, WorkerScriptVM.verifyRecord]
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
        rw [WorkerScriptVM.record_append job j tx input profile localSha (ordinal + 1) rest batches
          (#[].push (.hash trial.candidate.site .hash256 bytes digest)) #[]]
        rw [WorkerScriptVM.record_append job j tx input profile localSha (ordinal + 1) rest batches #[] #[]] at restOk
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

theorem ProfileAgreement.combined : ProfileAgreement ScriptLocal.combined ScriptLocal.primitives := by
  constructor
  · intro owned h algorithm input
    change some ScriptHashes.hash = some owned at h
    cases Option.some.inj h
    rfl
  · intro _ h
    cases h
  · intro _ h
    cases h
  · intro owned h key der digest
    change some ScriptEcdsa.verify = some owned at h
    cases Option.some.inj h
    rfl

theorem ProfileAgreement.ecdsa (foreign : ScriptLocal.ForeignHashes) :
    ProfileAgreement ScriptLocal.ecdsa foreign.meaning := by
  constructor
  · intro _ h
    cases h
  · intros
    rfl
  · intros
    rfl
  · intro owned h key der digest
    change some ScriptEcdsa.verify = some owned at h
    cases Option.some.inj h
    rfl

theorem ProfileAgreement.hashes (verify : ScriptLocal.Verify) :
    ProfileAgreement ScriptLocal.hashes (ScriptHashes.primitives verify) := by
  constructor
  · intro owned h algorithm input
    change some ScriptHashes.hash = some owned at h
    cases Option.some.inj h
    rfl
  · intro _ h
    cases h
  · intro _ h
    cases h
  · intro _ h
    cases h

theorem ProfileAgreement.native (p : VM.Primitives) : ProfileAgreement {} p := by
  constructor <;> (intros; contradiction)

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
    (job : Nat) (j : Job) (input : Nat) (profile : ScriptLocal.Profile) (localSha : Bool) (ordinal : Nat)
    (events : List VM.Event) (cells : WorkerScriptVM.TraceCells)
    (truth : ∀ e ∈ cells.signing.toList, EventMeaning p e)
    (source : ∀ t d b, VM.Event.verify t d b ∈ events →
      ScriptDigest.DigestSpec Model.hash p tx j.previousOutputs input t d) :
    ∀ e ∈ (record job j tx input profile localSha ordinal events cells).signing.toList, EventMeaning p e := by
  induction events generalizing ordinal cells with
  | nil => exact truth
  | cons event rest ih =>
    rw [record]
    apply ih
    · cases event with
      | attempt => exact truth
      | hash site alg input output =>
        simp only [recordEvent, WorkerScriptVM.retainHash]
        split <;> exact truth
      | verify t d b =>
        obtain ⟨demand, made, value⟩ := (ScriptDigest.message_iff wire).mpr
          (source t d b List.mem_cons_self)
        simp only [recordEvent, WorkerScriptVM.verifyRecord,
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

private theorem inputsTruthful
    (inventory : InputInventory (VMFact sha raw projection prepared p job profile localSha) j tx i wires coins rows
      replies hashes failed) :
    ∀ row ∈ rows, (∀ e ∈ row.events, EventMeaning p e) ∧ (∀ e ∈ row.signing, EventMeaning p e) := by
  have one (i wire coin out) (fact : VMFact sha raw projection prepared p job profile localSha j tx i wire coin out) :
      (∀ e ∈ out.events, EventMeaning p e) ∧ (∀ e ∈ out.signing.toList, EventMeaning p e) := by
    obtain ⟨events, verdict, source, rfl⟩ := fact
    have wire := (ScriptSigningCapacity.selected_extent source.block source.shape source.selected).1
    refine ⟨fun e mem => ⟨source.primitive e mem, ?_⟩,
      record_signing wire job j i profile localSha 0 events ⟨#[], #[], #[]⟩ (by simp) source.message⟩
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

private theorem inventoryTruthful
    (inventory : ReceiptInventory (VMFact sha raw projection prepared p job profile localSha)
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
      exact inputsTruthful inputs
    · exact ih (fun r mem => clean r (by simp [mem])) r later t trace

/-- The per-profile final gate is derived from source primitive meanings of
all reached events, including the separately recorded Sprout signing rows. -/
theorem profileChecked
    (inventory : ReceiptInventory (VMFact sha raw projection prepared p job profile localSha)
      projection prepared failed original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (source : ProfileAgreement profile p) : profile.check receipts = true := by
  have traces := inventoryTruthful inventory clean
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

private theorem inputsSuccessful
    (inventory : InputInventory fact j tx i wires coins rows replies hashes failed)
    (legal : ∀ i wire coin out, fact j tx i wire coin out → out.verdict = .ok ()) :
    failed = false := by
  induction inventory with
  | nil => rfl
  | next _ _ _ ih => exact ih
  | stop vm failed => cases failed.symm.trans (legal _ _ _ _ vm)

private theorem inputsChecked {j tx i wires coins rows replies hashes failed}
    (inventory : InputInventory (VMFact sha raw projection prepared prim job profile localSha)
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
    have checked := checkedEvents job j tx i profile localSha 0 events prior prim txWire source.message
    rw [WorkerScriptVM.record_append job j tx i profile localSha 0 events prior #[] #[]] at checked
    simp only [Array.empty_append] at checked
    simp only [DriveOutput.ofEvents, List.map_cons, List.cons_append, ScriptExecution.messagesM,
      ScriptExecution.workFor, ScriptDigest.checkM]
    change (let (ans, state) := (ScriptDigest.checkFromM recordBlake job j.txIndex tx j.previousOutputs i 0 events
        (record job j tx i profile localSha 0 events ⟨#[], #[], #[]⟩).signing.toList prior);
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

private theorem inventoryChecked {failed}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared failed original receipts replies hashes)
    (successful : failed = false)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (sites : ScriptSites projection original)
    (legal : SuccessfulDrives (VMFact sha raw projection prepared prim job profile localSha) original) :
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
    have failure := inputsSuccessful inputs (legal r (by simp) tx)
    obtain ⟨replayed, first⟩ := inputsChecked inputs failure
    obtain ⟨collected, recorded⟩ := ih failure (fun r mem => clean r (by simp [mem]))
      (fun r mem => sites r (by simp [mem])) (fun r mem => legal r (by simp [mem]))
    refine ⟨?_, fun tail prior => ?_⟩
    · simp [ScriptExecution.collect, ScriptExecution.inspect, receiptWork, chosen, allowed,
        replayed, collected, bind, Except.bind, pure, Except.pure]
    · simp only [List.flatMap_cons, receiptWork, chosen, List.append_assoc]
      rw [first, recorded, Array.append_assoc]

def scriptRelevant (r : Receipt) : Bool :=
  decide (r.job.kind = .scripts) || r.scriptExecution.isSome

/-- State-local rows without Script jobs or transcripts are immaterial.
All Script jobs and attached transcripts themselves remain in order. -/
def SameScriptRows (before after : List Receipt) : Prop :=
  before.filter scriptRelevant = after.filter scriptRelevant

theorem SameScriptRows.refl (rows : List Receipt) : SameScriptRows rows rows := rfl

private theorem scriptRelevant_false {r : Receipt} (quiet : scriptRelevant r = false) :
    r.job.kind ≠ .scripts ∧ r.scriptExecution = none := by
  cases trace : r.scriptExecution with
  | none => exact ⟨by simpa [scriptRelevant, trace] using quiet, rfl⟩
  | some => simp [scriptRelevant, trace] at quiet

private theorem profile_check_filter (profile : ScriptLocal.Profile) (rows : List Receipt) :
    profile.check (rows.filter scriptRelevant) = profile.check rows := by
  cases mode : profile.enabled with
  | false => simp [ScriptLocal.Profile.check, mode]
  | true =>
    simp only [ScriptLocal.Profile.check, mode, Bool.not_true, Bool.false_or]
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      cases kept : scriptRelevant r with
      | false =>
        obtain ⟨_, trace⟩ := scriptRelevant_false kept
        simp [kept, trace, ih]
      | true => simp [kept, ih]

theorem SameScriptRows.profileCheck (same : SameScriptRows before after) (profile : ScriptLocal.Profile) :
    profile.check before = profile.check after := by
  unfold SameScriptRows at same
  rw [← profile_check_filter profile before, ← profile_check_filter profile after, same]

private theorem any_transcript_filter (rows : List Receipt) :
    (rows.filter scriptRelevant).any (·.scriptExecution.isSome) = rows.any (·.scriptExecution.isSome) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases kept : scriptRelevant r with
    | false =>
      obtain ⟨_, trace⟩ := scriptRelevant_false kept
      simp [kept, trace, ih]
    | true => simp [kept, ih]

private theorem collect_script_filter (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (rows : List Receipt) : ScriptExecution.collect projection prepared (rows.filter scriptRelevant) =
      ScriptExecution.collect projection prepared rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases kept : scriptRelevant r with
    | false =>
      obtain ⟨job, trace⟩ := scriptRelevant_false kept
      simp [kept, ih, ScriptExecution.collect, ScriptExecution.inspect, ScriptExecution.selected, job, trace,
        bind, Except.bind, pure, Except.pure]
      cases ScriptExecution.collect projection prepared rs <;> rfl
    | true =>
      simp only [List.filter_cons, kept, ite_true, ScriptExecution.collect, ih, any_transcript_filter]

/-- In either hash mode the Script stage reads exactly the captured
rows' signing schedule and leaves the real cells exhausted and clear. The
additional state-local rows allowed by `sameRows` cannot request Script work.
No digest fallback deliveries are needed for this stage. -/
theorem replay {hash : Interpretation}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared false original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (sites : ScriptSites projection original)
    (legal : SuccessfulDrives (VMFact sha raw projection prepared prim job profile localSha) original)
    (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (rowEq : capture.receipts = receipts) (replyEq : capture.replies = replies)
    (sameRows : SameScriptRows capture.receipts scopeRows)
    (hashEq : hash = Model.hash) (fallback : List Request → Transport (List Reply))
    (entry : Indexed cells capture 0 s) :
    ReplayAt (Indexed cells capture capture.replies.size) s
      (ScriptExecution.checkM (capture.exchange fallback) job projection prepared scopeRows)
      (ScriptExecution.checkM (m := Id) (Batch.ideal hash) job projection prepared scopeRows) := by
  obtain ⟨collected, recorded⟩ := inventoryChecked inventory rfl clean sites legal
  have sourceCollect : ScriptExecution.collect projection prepared capture.receipts =
      .ok (receipts.flatMap (receiptWork projection prepared)) := rowEq ▸ collected
  have targetCollect : ScriptExecution.collect projection prepared scopeRows =
      .ok (receipts.flatMap (receiptWork projection prepared)) := by
    unfold SameScriptRows at sameRows
    rw [← collect_script_filter projection prepared scopeRows, ← sameRows,
      collect_script_filter, sourceCollect]
  have exchangeEq : Batch.ideal hash = ConcreteBlake.exchange := by
    unfold Batch.ideal ConcreteBlake.exchange
    rw [hashEq, ConcreteBlake.hash_model]
  have check := recorded [] #[]
  simp only [List.append_nil, Array.empty_append, ScriptExecution.messagesM] at check
  have pureReplay : ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job
      (receipts.flatMap (receiptWork projection prepared)) = .ok () :=
    (checkMessages eraseLaws (exchange := ConcreteBlake.exchange) (fun _ _ _ => rfl) job _ #[]).symm.trans
      (congrArg Prod.fst check)
  simp only [ScriptExecution.checkM, targetCollect, exchangeEq, pureReplay]
  have turn := (checkMessages (replayLaws cells capture) (replayBatch cells (capture := capture) fallback) job
    (receipts.flatMap (receiptWork projection prepared)) #[]).2
  rw [check, ← replyEq] at turn
  exact turn s entry (Prefix.refl _)

private def Stateless (act : Transport α) (model : StateM ReplyStream α) : Prop :=
  ∀ prior s, act.run s = .ok (.ok (model prior).1) s

private theorem statelessLaws : RecordLaws Stateless where
  pure := fun _ _ _ => rfl
  bind := by
    intro _ _ act model next tail ran done prior s
    exact bindTransport (ran prior s) (done (model prior).1 (model prior).2 s)

/-- Every reached Script digest request lies in the local signing lane.
Executing the synthesized trace neither calls the fallback nor advances the
residual capture, on successful and unsuccessful VM paths alike. -/
theorem localReplay {hash : Interpretation} (exactHash : hash = Model.hash)
    (other : List Request → Transport (List Reply))
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared) (rows : List Receipt) (s : World) :
    (ScriptExecution.checkM (BranchProbe.localScriptBlake other) job projection prepared rows).run s =
      .ok (.ok (ScriptExecution.checkM (m := Id) (Batch.ideal hash) job projection prepared rows)) s := by
  have exchangeEq : Batch.ideal hash = ConcreteBlake.exchange := by
    unfold Batch.ideal ConcreteBlake.exchange
    rw [exactHash, ConcreteBlake.hash_model]
  rw [exchangeEq]
  have messages (work : List ScriptExecution.Work) :
      (ScriptExecution.messagesM (BranchProbe.localScriptBlake other) job work).run s =
        .ok (.ok (ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job work)) s := by
    have ran := checkMessages statelessLaws (exchange := BranchProbe.localScriptBlake other)
      (fun requests tag prior world => by
        simpa only [BranchProbe.localScriptBlake, show 4 ≤ _ from tag, ↓reduceIte] using
          (show (pure (ConcreteBlake.exchange requests) : Transport (List Reply)).run world =
            .ok (.ok (recordBlake requests prior).1) world from rfl))
      job work #[] s
    rw [ran, checkMessages eraseLaws (exchange := ConcreteBlake.exchange) (fun _ _ _ => rfl) job work #[]]
  unfold ScriptExecution.checkM
  split
  · rename_i err pos cause _
    exact bindTransport (messages _) (by
      cases ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job
        (ScriptExecution.failedPrefix projection prepared rows) <;> rfl)
  · rfl
  · exact messages _

end Zcash.Runtime.Historical.WorkerScriptReplay
