module

import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.NU8HistoricalScriptCapacity
public import Zcash.Runtime.NU8HistoricalScriptCapacity
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.Historical.ScriptSigningCapacity
public import Zcash.Pools.Transparent.Script.VM.Proofs
public import Zcash.Chain.Historical.UtxoSpendable

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalVMService

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Runtime.Historical Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Transaction.Digest.V5.Staged
open NU8Capacity NU8HistoricalScriptCapacity
open Zcash.Transaction.Transparent.Wire (InputView)

structure TraceCells where
  batches : Array (List Reply)
  signing : Array VM.Event
  hash160 : Array VM.Event

/-- The caller chooses a frame, e.g. ownership of the three trace cells and
all unrelated live resources. Writes touch only the indicated cell. -/
structure Writes (cells : TraceCells → World → Prop) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) : Prop where
  batch : ∀ c rows s, cells c s → At (batches.modify (·.push rows)) s
    (fun _ t => cells {c with batches := c.batches.push rows} t)
  sign : ∀ c e s, cells c s → At (signing.modify (·.push e)) s
    (fun _ t => cells {c with signing := c.signing.push e} t)
  hash : ∀ c e s, cells c s → At (hash160.modify (·.push e)) s
    (fun _ t => cells {c with hash160 := c.hash160.push e} t)

/-- Only associated native payload delivery, conditional on the actual
frame bound. The checked Script primitive is not an assumption. -/
def NativeHash (live : World → Prop) (backend : ScriptBackend.Backend) (ctx : Json)
    (site : VM.Site) (alg : VM.Algorithm) (input output : ByteArray) : Prop :=
  let pending := VM.Event.hash site alg input .empty
  ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] →
  ∀ s, live s → At (ScriptBackend.nativeEventExchange backend ctx pending) s
    (fun rows t => (∃ result, rows = #[result] ∧
      ScriptBackend.decodeResult alg.width result = .ok output) ∧ live t)

def HashDelivery (live : World → Prop) (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (ctx : Json) (site : VM.Site) (alg : VM.Algorithm) (input output : ByteArray) : Prop :=
  let pending := VM.Event.hash site alg input .empty
  let answered := VM.Event.hash site alg input output
  if profile.hash.isSome then profile.answer pending = some answered
  else if profile.enabled then
    match ScriptSha.localAnswer pending with
    | some result => result = answered
    | none => ∀ s a b, ScriptSha.providerRequest pending = some (.hash s a b .empty) →
        NativeHash live backend ctx s a b output
  else NativeHash live backend ctx site alg input output

def VerifyDelivery (live : World → Prop) (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (ctx : Json) (trial : VM.Trial) (digest : ByteArray) (accepted : Bool) : Prop :=
  let pending := VM.Event.verify trial digest false
  if profile.verify.isSome then profile.answer pending = some (.verify trial digest accepted)
  else ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] →
    Service live (ScriptBackend.nativeEventExchange backend ctx pending) #[.bool accepted]

private theorem native_hash {live backend ctx site alg input output}
    (deliver : NativeHash live backend ctx site alg input output)
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty)) :
    Service live (backend.call ctx (.hash site alg input .empty)) (.hash site alg input output) := by
  intro s hs
  obtain ⟨_, t, ran, ⟨result, rfl, decoded⟩, ht⟩ := deliver (ScriptBackend.event_fits_frames fit) s hs
  exact ⟨_, t, ScriptBackend.call_hash_complete fit ran decoded, rfl, ht⟩

private theorem sha_owned {backend : ScriptBackend.Backend} {ctx site alg input reply}
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (localAnswer : ScriptSha.localAnswer (.hash site alg input .empty) = some reply) (s : World) :
    backend.callSha ctx (.hash site alg input .empty) s = .ok reply s := by
  unfold ScriptBackend.Backend.callSha ScriptBackend.checkLocalFrame
  rw [ScriptBackend.checkEvent_fits fit, localAnswer]
  rfl

private theorem sha_residual {backend : ScriptBackend.Backend} {ctx site alg input request reply s t}
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (noLocal : ScriptSha.localAnswer (.hash site alg input .empty) = none)
    (requested : ScriptSha.providerRequest (.hash site alg input .empty) = some request)
    (ran : backend.call ctx request s = .ok reply t) :
    backend.callSha ctx (.hash site alg input .empty) s =
      .ok (ScriptSha.associate (.hash site alg input .empty) reply) t := by
  unfold ScriptBackend.Backend.callSha ScriptBackend.checkLocalFrame
  rw [ScriptBackend.checkEvent_fits fit, noLocal, requested]
  simp only [bind, pure, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    instMonadEIO._aux_13, instMonadEIO._aux_5, instMonadExceptOfEIO._aux_3,
    ExceptT.mk, EarlyReturnT.return, EarlyReturn.runK, throw, throwThe, MonadExceptOf.throw,
    EST.bind, EST.tryCatch, EST.pure, ran]

private theorem hash_service {live backend profile ctx site alg input output}
    (deliver : HashDelivery live backend profile ctx site alg input output)
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (residual : ∀ q, ScriptSha.providerRequest (.hash site alg input .empty) = some q →
      ScriptBackend.EventFits ctx q) :
    Service live (hashTurn backend profile false ctx (.hash site alg input .empty))
      (.hash site alg input output) := by
  intro s hs
  by_cases owned : profile.hash.isSome = true
  · simp only [HashDelivery, owned, ite_true] at deliver
    exact ⟨_, s, by simpa only [hashTurn, owned, ite_true] using
      ScriptBackend.ownedFor_complete fit deliver s, rfl, hs⟩
  by_cases sha : profile.enabled = true
  · simp only [HashDelivery, ite_eq_right owned, ite_eq_left sha] at deliver
    rw [hashTurn, ite_eq_right owned, Bool.false_or, ite_eq_left sha]
    cases ans : ScriptSha.localAnswer (.hash site alg input .empty) with
    | some value =>
      rw [ans] at deliver
      exact ⟨_, s, sha_owned fit (ans.trans (congrArg some deliver)) s, rfl, hs⟩
    | none =>
      rw [ans] at deliver
      have send (a : VM.Algorithm) (b : ByteArray)
          (request : ScriptSha.providerRequest (.hash site alg input .empty) = some (.hash site a b .empty))
          (associate : ScriptSha.associate (.hash site alg input .empty) (.hash site a b output) =
            .hash site alg input output) :
          At (backend.callSha ctx (.hash site alg input .empty)) s
            (fun v t => v = .hash site alg input output ∧ live t) := by
        obtain ⟨_, t, sent, rfl, ht⟩ := native_hash (deliver site a b request) (residual _ request) s hs
        exact ⟨_, t, sha_residual fit ans request sent, associate, ht⟩
      cases alg with
      | sha256 | hash256 => cases ans
      | ripemd160 => exact send .ripemd160 input rfl rfl
      | sha1 => exact send .sha1 input rfl rfl
      | hash160 => exact send .ripemd160 (Zcash.Primitives.Sha256.hash input).val rfl rfl
  · simp only [HashDelivery, ite_eq_right owned, ite_eq_right sha] at deliver
    rw [hashTurn, ite_eq_right owned, Bool.false_or, ite_eq_right sha]
    exact native_hash deliver fit s hs

private theorem verify_service {live backend profile ctx trial digest accepted}
    (deliver : VerifyDelivery live backend profile ctx trial digest accepted)
    (fit : ScriptBackend.EventFits ctx (.verify trial digest false))
    (frame : ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial digest false)]) :
    Service live (verifyTurn backend profile ctx trial digest) (.verify trial digest accepted) := by
  intro s hs
  by_cases owned : profile.verify.isSome = true
  · simp only [VerifyDelivery, owned, ite_true] at deliver
    exact ⟨_, s, by simpa only [verifyTurn, owned, ite_true] using
      ScriptBackend.ownedFor_complete fit deliver s, rfl, hs⟩
  · simp only [VerifyDelivery, ite_eq_right owned] at deliver
    obtain ⟨_, t, sent, rfl, ht⟩ := deliver frame s hs
    exact ⟨_, t, by simpa only [verifyTurn, ite_eq_right owned] using
      ScriptBackend.call_verify_complete fit sent, rfl, ht⟩

/-- Recording runs the identical typed signing scheduler, but interprets each
local exchange as one append of its concrete ordered replies. -/
def recordBlake (requests : List Request) : StateM (Array (List Reply)) (List Reply) :=
  fun prior =>
    let rows := ConcreteBlake.exchange requests
    (rows, prior.push rows)

private def Records {α : Type} (live : Array (List Reply) → World → Prop)
    (action : IO α) (model : StateM (Array (List Reply)) α) : Prop :=
  ∀ b s, live b s → At action s (fun a t => a = (model b).1 ∧ live (model b).2 t)

private theorem Records.pure (live : Array (List Reply) → World → Prop) (a : α) :
    Records live (pure a : IO α) (pure a) := fun _ _ h => At.pure ⟨rfl, h⟩

private theorem Records.bind {live : Array (List Reply) → World → Prop} {act : IO α}
    {model : StateM (Array (List Reply)) α} {next : α → IO β}
    {sim : α → StateM (Array (List Reply)) β}
    (first : Records live act model) (rest : ∀ a, Records live (next a) (sim a)) :
    Records live (act >>= next) (model >>= sim) := by
  intro b s hs
  change At (act >>= next) s (fun a t => a = (sim (model b).1 (model b).2).1 ∧
    live (sim (model b).1 (model b).2).2 t)
  apply (first b s hs).bind
  intro a t h
  rcases h with ⟨rfl, ht⟩
  exact rest _ _ _ ht

structure RecordLaws {m : Type → Type} [Monad m]
    (Rel : {α : Type} → m α → StateM (Array (List Reply)) α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Rel (pure a) (pure a)
  bind : ∀ {α β : Type} {a : m α} {b : StateM (Array (List Reply)) α}
    {f : α → m β} {g : α → StateM (Array (List Reply)) β},
    Rel a b → (∀ v, Rel (f v) (g v)) → Rel (a >>= f) (b >>= g)

/-- The runtime's replay discriminator, evaluated on the first echoed request. -/
def Retained (requests : List Request) : Prop :=
  4 ≤ (requests.head?.bind (·.signingRequest)).getD 0

mutual
private theorem layer_request {scope : Scope} {r : Request} {work : Work}
    (mem : r ∈ (work.layer scope).requests) : r.signingRequest = scope.signingRequest := by
  cases work with
  | done => simp [Work.layer, Layer.pure] at mem
  | hash stage person leading children suffix =>
    rw [Work.layer] at mem
    split at mem
    · simp [Layer.map, Layer.ask] at mem
      subst r
      rfl
    · exact layer_children_request mem
termination_by structural work

private theorem layer_children_request {scope : Scope} {r : Request} {works : List Work}
    (mem : r ∈ (Work.layerChildren scope works).requests) :
    r.signingRequest = scope.signingRequest := by
  cases works with
  | nil => simp [Work.layerChildren, Layer.pure] at mem
  | cons work rest =>
    simp only [Work.layerChildren, Layer.cons, List.mem_append] at mem
    rcases mem with mem | mem
    · exact layer_request mem
    · exact layer_children_request mem
termination_by structural works
end

private theorem records_work {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (scope : Scope) (tag : 4 ≤ scope.signingRequest.getD 0) (limit fuel : Nat) (work : Work) :
    rel (runWorkM exchange scope limit fuel work) (runWorkM recordBlake scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> exact law.pure _
  | succ fuel ih =>
    cases work with
    | done => exact law.pure _
    | hash stage person leading children suffix =>
      rw [runWorkM, runWorkM]
      dsimp only
      generalize eq : (Work.hash stage person leading children suffix).layer scope = layer
      cases planned : Batch.planWithin layer.requests limit with
      | error => exact law.pure _
      | ok requests =>
        cases requests with
        | nil => exact law.pure _
        | cons head tail =>
          have same : layer.requests = head :: tail := by
            unfold Batch.planWithin at planned
            split at planned
            · exact Except.ok.inj planned
            · cases planned
          have hit : head ∈ (Work.layer scope (.hash stage person leading children suffix)).requests := by
            rw [eq, same]
            exact List.mem_cons_self
          have retained : Retained (head :: tail) := by
            change 4 ≤ head.signingRequest.getD 0
            rwa [layer_request hit]
          apply law.bind (turn (head :: tail) retained)
          intro replies
          cases Batch.check (head :: tail) replies with
          | error => exact law.pure _
          | ok digests =>
            dsimp only
            cases layer.fill digests with
            | none => exact law.pure _
            | some fill =>
              obtain ⟨remainder, leftover⟩ := fill
              cases leftover with
              | nil => exact ih remainder
              | cons => exact law.pure _

private theorem records_zip {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job occurrence ordinal : Nat) (tag : 4 ≤ ordinal) (view : ScriptZip.View) (ctx : Context) :
    rel (ScriptZip.digestM exchange job occurrence ordinal view ctx)
      (ScriptZip.digestM recordBlake job occurrence ordinal view ctx) := by
  unfold ScriptZip.digestM
  split
  · exact law.pure _
  · rename_i plan planned
    unfold ScriptZip.runPlanM
    dsimp only
    generalize eq : ScriptZip.componentRequests job occurrence ordinal view ctx plan = rs
    have components : rel (Staged.exchangeNonemptyM exchange rs)
        (Staged.exchangeNonemptyM recordBlake rs) := by
      cases rs with
      | nil => exact law.pure _
      | cons head tail =>
        have hit : head ∈ ScriptZip.componentRequests job occurrence ordinal view ctx plan := by
          rw [eq]
          exact List.mem_cons_self
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hit
        exact turn _ tag
    apply law.bind components
    intro replies
    cases Batch.check rs replies with
    | error => exact law.pure _
    | ok digests =>
      dsimp only
      cases plan.finalMessage digests with
      | none => exact law.pure _
      | some msg =>
        apply law.bind (turn [ScriptZip.finalRequest job occurrence ordinal view ctx plan msg] tag)
        intro reply
        cases Batch.check [ScriptZip.finalRequest job occurrence ordinal view ctx plan msg] reply with
        | error => exact law.pure _
        | ok ds =>
          cases ds with
          | nil => exact law.pure _
          | cons d more => cases more <;> exact law.pure _

theorem records_message {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job occurrence : Nat) (tx : ScriptDigest.TxView) (previous : List Output)
    (input ordinal : Nat) (trial : VM.Trial) :
    rel (ScriptDigest.messageM exchange job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  unfold ScriptDigest.messageM
  split
  · exact law.pure _
  · exact law.pure _
  · exact law.bind (records_zip law turn job occurrence (ScriptDigest.signingRequest input ordinal)
      (by unfold ScriptDigest.signingRequest; omega) _ _) (fun _ => law.pure _)
  · apply law.bind (records_work law turn _ ?_ _ _ _) (fun _ => law.pure _)
    change 4 ≤ ScriptDigest.signingRequest input ordinal
    unfold ScriptDigest.signingRequest
    omega

private def AppendRecord {α : Type} (first second : StateM (Array (List Reply)) α) : Prop :=
  ∀ prior b, first (prior ++ b) = ((second b).1, prior ++ (second b).2)

private theorem appendRecord_laws : RecordLaws AppendRecord := by
  constructor
  · intro _ _ _ _
    rfl
  · intro α β a b f g first rest p s
    change f (a (p ++ s)).1 (a (p ++ s)).2 =
      ((g (b s).1 (b s).2).1, p ++ (g (b s).1 (b s).2).2)
    rw [first p s]
    exact rest _ _ _

private theorem appendRecord_message (job occurrence input ordinal : Nat) (tx : ScriptDigest.TxView)
    (previous : List Output) (trial : VM.Trial) :
    AppendRecord (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  apply records_message appendRecord_laws
  intro requests _ prior b
  simp only [recordBlake, Array.push_eq_append, Array.append_assoc]

private theorem records_local {cells batches signing hash160} (writes : Writes cells batches signing hash160)
    (c : TraceCells) (job occurrence : Nat) (tx : ScriptDigest.TxView) (previous : List Output)
    (input ordinal : Nat) (trial : VM.Trial) :
    Records (fun b => cells {c with batches := b})
      (ScriptDigest.messageM (captureLocal batches) job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  apply records_message (rel := Records (fun b => cells {c with batches := b}))
    ⟨Records.pure _, Records.bind⟩
  intro requests _ b s hs
  unfold captureLocal ScriptBackend.Backend.localBlake
  apply (writes.batch {c with batches := b} (ConcreteBlake.exchange requests) s hs).bind
  intro _ t ht
  exact At.pure ⟨rfl, ht⟩

def context (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input ordinal : Nat) : Json :=
  NU8HistoricalScriptContexts.eventContext (NU8HistoricalScriptContexts.origin j) job j.txIndex
    (ScriptExecution.version tx) tx.branch input ordinal

private def pendingAnswer (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (job : Nat) (j : Job) (tx : ScriptDigest.TxView)
    (input : Nat) (profile : ScriptLocal.Profile) (ordinal : Nat) (event : VM.Event) : IO VM.Event :=
  ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
    (NU8HistoricalScriptContexts.origin j) ordinal event true false (some hash160) profile

def retainHash (profile : ScriptLocal.Profile) (e : VM.Event) (c : TraceCells) : TraceCells :=
  match e with
  | .hash _ alg .. => if profile.enabled && alg == .hash160 then {c with hash160 := c.hash160.push e} else c
  | _ => c

def verifyRecord (trial : VM.Trial) (digest : ByteArray) (c : TraceCells)
    (stage : Except ScriptDigest.Error ScriptDigest.Demand × Array (List Reply)) : TraceCells :=
  let c := {c with batches := stage.2}
  match stage.1 with
  | .ok (.sha256d bytes) => {c with signing := c.signing.push (.hash trial.candidate.site .hash256 bytes digest)}
  | _ => c

def recordEvent (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (ordinal : Nat) (e : VM.Event) (c : TraceCells) : TraceCells :=
  match e with
  | .attempt _ => c
  | .hash .. => retainHash profile e c
  | .verify trial digest _ =>
    verifyRecord trial digest c
      (ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial c.batches)

/-- Exact append-order of all three trace cells. Signing hashes are not VM
events, and HASH160 diagnostics are retained only in the selected SHA route. -/
def record (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) : Nat → List VM.Event → TraceCells → TraceCells
  | _, [], c => c
  | ordinal, e :: tail, c =>
    record job j tx input profile (ordinal + 1) tail (recordEvent job j tx input profile ordinal e c)

private def TraceCells.append (prior rest : TraceCells) : TraceCells :=
  ⟨prior.batches ++ rest.batches, prior.signing ++ rest.signing, prior.hash160 ++ rest.hash160⟩

private theorem recordEvent_append (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (i : Nat) (e : VM.Event) (prior rest : TraceCells) :
    recordEvent job j tx input profile i e (prior.append rest) =
      prior.append (recordEvent job j tx input profile i e rest) := by
  cases e with
  | attempt => rfl
  | hash site algorithm bytes output =>
    simp only [recordEvent, retainHash]
    split <;> simp only [TraceCells.append, Array.push_eq_append, Array.append_assoc]
  | verify trial digest accepted =>
    unfold recordEvent
    dsimp only [TraceCells.append]
    rw [appendRecord_message job j.txIndex input i tx j.previousOutputs trial prior.batches rest.batches]
    generalize ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input i trial rest.batches = stage
    dsimp only [verifyRecord]
    split <;> simp only [Array.push_eq_append, Array.append_assoc]

private theorem record_append_state (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (i : Nat) (events : List VM.Event) (prior rest : TraceCells) :
    record job j tx input profile i events (prior.append rest) =
      prior.append (record job j tx input profile i events rest) := by
  induction events generalizing i rest with
  | nil => rfl
  | cons e events ih =>
    rw [record, record, recordEvent_append]
    exact ih _ _

/-- Prefixing capture state does not change any requests or replies;
the input appends exactly the suffix it produces on empty cells. -/
theorem record_append (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (i : Nat) (events : List VM.Event)
    (rs : Array (List Reply)) (ss hs : Array VM.Event) :
    record job j tx input profile i events ⟨rs, ss, hs⟩ =
      let empty := record job j tx input profile i events ⟨#[], #[], #[]⟩
      ⟨rs ++ empty.batches, ss ++ empty.signing, hs ++ empty.hash160⟩ := by
  simpa only [TraceCells.append, Array.append_empty] using
    record_append_state job j tx input profile i events ⟨rs, ss, hs⟩ ⟨#[], #[], #[]⟩

/-- Pure source evidence: the VM path is independent of native transport or
successful execution of any ScriptTrace action. -/
structure Source (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (events : List VM.Event) (verdict : Except VM.Failure Unit) : Prop where
  block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection
  shape : SourceBlockShape projection.block
  selected : ScriptExecution.selected projection prepared j = some tx
  inputSite : tx.supported.inputs[input]? = some wire
  spent : j.previousOutputs[input]? = some coin
  evaluation : VM.Evaluation (ScriptExecution.context tx input wire)
    (wire.scriptSig.extract tx.bytes) coin.scriptPubKey events verdict
  primitive : ∀ event ∈ events, VM.Meaning prim event
  message : ∀ trial digest accepted, VM.Event.verify trial digest accepted ∈ events →
    ScriptDigest.DigestSpec Model.hash prim tx j.previousOutputs input trial digest
  resolution : ∃ initial, UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared ∧
    ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output
  resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs
  jobBound : job < 2 ^ 64
  heightBound : j.height < 2 ^ 64
  profileOwner : ∃ profile : Zcash.Primitives.Sha256.Digest,
    j.profileSha256 = Protocol.hexOfBytes profile.val

theorem Source.previous {sha raw projection prepared prim job j tx input wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict) :
    ∀ o ∈ j.previousOutputs, o.scriptPubKey.size ≤ 10000 := by
  obtain ⟨_, resolved, spendable⟩ := source.resolution
  exact ScriptSigningCapacity.selected_previous_scripts resolved source.resolvedContext spendable

theorem Source.ofHistory {sha raw projection prepared prim job j tx input wire coin events verdict}
    {primitives blocks parent receivedAt}
    (history : CheckedHistory.ExecutionHistory Model.hash primitives blocks parent)
    (preparedOk : prepareBlock parent projection.block receivedAt = .ok prepared)
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (inputSite : tx.supported.inputs[input]? = some wire)
    (spent : j.previousOutputs[input]? = some coin)
    (evaluation : VM.Evaluation (ScriptExecution.context tx input wire)
      (wire.scriptSig.extract tx.bytes) coin.scriptPubKey events verdict)
    (primitive : ∀ event ∈ events, VM.Meaning prim event)
    (message : ∀ trial digest accepted, VM.Event.verify trial digest accepted ∈ events →
      ScriptDigest.DigestSpec Model.hash prim tx j.previousOutputs input trial digest)
    (resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (jobBound : job < 2 ^ 64) (heightBound : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    Source sha raw projection prepared prim job j tx input wire coin events verdict := by
  have inherited : prepared.before = parent := by
    exact (prepareBlock_success_binding parent projection.block receivedAt prepared preparedOk).1
  have resolved := UtxoProvenance.checked_prepared_spendable history preparedOk
  rw [← inherited] at resolved
  exact ⟨block, shape, selected, inputSite, spent, evaluation, primitive, message, resolved,
    resolvedContext, jobBound, heightBound, profile, profileOwner⟩

theorem Source.ofInputSource {sha raw projection prepared prim job j tx input wire coin events}
    {primitives blocks parent receivedAt}
    (history : CheckedHistory.ExecutionHistory Model.hash primitives blocks parent)
    (preparedOk : prepareBlock parent projection.block receivedAt = .ok prepared)
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (execution : ScriptExecution.InputSource Model.hash prim tx j.previousOutputs input wire coin events)
    (resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (jobBound : job < 2 ^ 64) (heightBound : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    Source sha raw projection prepared prim job j tx input wire coin events (.ok ()) :=
  Source.ofHistory history preparedOk block shape selected execution.selected execution.spent
    execution.evaluated execution.primitive execution.message resolvedContext jobBound heightBound profile profileOwner

/-- All services are on pending primitives, not on the reached callback.
In particular, the extra Sprout SHA exchange is neither a VM event nor a
BLAKE stage, and the rest of the verify turn is not assumed to complete. -/
structure Turns (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (events : List VM.Event) : Prop where
  hash : ∀ i site algorithm bytes output, events[i]? = some (.hash site algorithm bytes output) →
    ∀ c, HashDelivery (cells c) backend profile (context job j tx input i) site algorithm bytes output
  verify : ∀ i trial digest accepted, events[i]? = some (.verify trial digest accepted) →
    ∀ c, VerifyDelivery (cells c) backend profile (context job j tx input i) trial digest accepted
  sign : ∀ i trial digest accepted bytes, events[i]? = some (.verify trial digest accepted) →
    ScriptDigest.plan tx j.previousOutputs input trial = .ok (.sprout bytes) →
    ∀ c, HashDelivery (cells c) backend profile
      ((context job j tx input i).setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate)))
      trial.candidate.site .hash256 bytes digest

/-- The selected input's service packages original-source facts, physical
primitive delivery and local writes; no field supplies VM/callback success. -/
structure HistoricalRunService (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event)) (job : Nat) (j : Job)
    (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile)
    (events : List VM.Event) (verdict : Except VM.Failure Unit) : Prop where
  source : ∃ sha raw projection prepared prim, Source sha raw projection prepared prim job j tx input wire coin events verdict
  turns : Turns cells backend job j tx input profile events
  writes : Writes cells batches signing hash160

abbrev HistoricalVMService (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event)) (job : Nat) (j : Job)
    (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile) (events : List VM.Event) :=
  HistoricalRunService cells backend batches signing job j tx input wire coin hash160 profile events (.ok ())

private theorem hash_step {cells backend batches signing hash160 job j tx input profile}
    {sha raw projection prepared prim wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (turns : Turns cells backend job j tx input profile events)
    (writes : Writes cells batches signing hash160)
    {i site alg bytes output} (hit : events[i]? = some (.hash site alg bytes output))
    (c : TraceCells) {s} (hs : cells c s) :
    At (pendingAnswer backend batches signing hash160 job j tx input profile i (.hash site alg bytes .empty))
      s (fun a t => a = .hash site alg bytes output ∧
        cells (recordEvent job j tx input profile i (.hash site alg bytes output) c) t) := by
  obtain ⟨p, hp⟩ := source.profileOwner
  obtain ⟨_, _, callback⟩ := prefix_hash_callback source.block source.selected source.inputSite source.evaluation
    hit job source.jobBound source.heightBound p hp backend batches signing false (some hash160) profile
  obtain ⟨fit, residual⟩ := prefix_ordinary_site source.block source.selected source.inputSite
    source.evaluation hit job source.jobBound source.heightBound p hp
  unfold pendingAnswer
  rw [callback]
  apply (hash_service (turns.hash i site alg bytes output hit c) fit residual s hs).bind
  rintro _ u ⟨rfl, hu⟩
  simp only [Bool.false_or, recordEvent, retainHash]
  by_cases keep : (profile.enabled && alg == .hash160) = true
  · rw [ite_eq_left keep, ite_eq_left keep]
    exact (writes.hash c _ u hu).bind (fun _ _ h => At.pure ⟨rfl, h⟩)
  · rw [ite_eq_right keep, ite_eq_right keep]
    exact At.pure ⟨rfl, hu⟩

private theorem sprout_plan_only {tx : ScriptDigest.TxView} {previous input trial bytes}
    (demand : ScriptDigest.message Model.hash tx previous input trial = .ok (.sha256d bytes)) :
    ScriptDigest.plan tx previous input trial = .ok (.sprout bytes) := by
  cases planned : ScriptDigest.plan tx previous input trial with
  | error => simp [ScriptDigest.message, planned, bind, Except.bind] at demand
  | ok plan =>
    cases plan with
    | sprout found => simpa [ScriptDigest.message, planned, bind, Except.bind, pure, Except.pure] using demand
    | zip v ctx =>
      cases h : ScriptZip.digest Model.hash v ctx <;>
        simp [ScriptDigest.message, planned, h, bind, Except.bind, pure, Except.pure, Except.mapError] at demand
    | modern node =>
      simp [ScriptDigest.message, planned, bind, Except.bind, pure, Except.pure] at demand

private theorem sprout_view {tx : ScriptDigest.TxView} {previous input trial bytes}
    (plan : ScriptDigest.plan tx previous input trial = .ok (.sprout bytes)) :
    ∃ v, tx = .sprout v := by
  unfold ScriptDigest.plan at plan
  split at plan
  · contradiction
  · split at plan
    · exact ⟨_, rfl⟩
    · split at plan <;> cases plan
    · rename_i v
      cases h : V5.tree v (ScriptDigest.context previous input trial) <;>
        simp [h, Except.map, Except.mapError] at plan
    · rename_i v
      cases h : V6.tree v (ScriptDigest.context previous input trial) <;>
        simp [h, Except.map, Except.mapError] at plan

private theorem verify_step {cells backend batches signing hash160 job j tx input profile}
    {sha raw projection prepared prim wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (turns : Turns cells backend job j tx input profile events)
    (writes : Writes cells batches signing hash160)
    {i trial digest accepted} (hit : events[i]? = some (.verify trial digest accepted))
    (c : TraceCells) {s} (hs : cells c s) :
    At (pendingAnswer backend batches signing hash160 job j tx input profile i (.verify trial .empty false))
      s (fun a t => a = .verify trial digest accepted ∧
        cells (recordEvent job j tx input profile i (.verify trial digest accepted) c) t) := by
  obtain ⟨p, hp⟩ := source.profileOwner
  have fit : ScriptBackend.EventFits (context job j tx input i) (.verify trial digest false) :=
    prefix_ordinary_site source.block source.selected source.inputSite source.evaluation hit job
      source.jobBound source.heightBound p hp
  obtain ⟨wireSpec, rawSize, occ⟩ := ScriptSigningCapacity.selected_extent source.block source.shape source.selected
  have meaning := source.message trial digest accepted (List.mem_of_getElem? hit)
  obtain ⟨demand, pureDemand, sameDigest⟩ := NU8ScriptDigestCapacity.historical_trial wireSpec meaning job j.txIndex i
  let staged := ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input i trial c.batches
  have tracked := records_local writes c job j.txIndex tx j.previousOutputs input i trial c.batches s hs
  have localService : ScriptBlakeSchedule.ExchangeReady ConcreteBlake.exchange (captureLocal batches)
      (fun w => ∃ c, cells c w) := by
    intro requests _ w ready
    obtain ⟨c, hc⟩ := ready
    obtain ⟨_, t, pushed, ht⟩ := writes.batch c (ConcreteBlake.exchange requests) w hc
    exact ⟨t, bind_run rfl (bind_run pushed rfl), _, ht⟩
  obtain ⟨u, computed, _⟩ := ScriptSigningCapacity.message_reached Model.hash ConcreteBlake.exchange
    ConcreteBlake.exchange_truth (captureLocal batches) localService wireSpec rawSize source.inputSite
    source.evaluation hit source.previous source.jobBound occ (show ∃ c, cells c s from ⟨c, hs⟩)
  rw [pureDemand] at computed
  obtain ⟨a, t, ran, equal, ht⟩ := tracked
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (ran.symm.trans computed)
  have recorded : Except.ok demand = staged.1 := equal
  cases demand with
  | ready typed =>
    have eq : typed.val = digest := sameDigest
    obtain ⟨frames, callback⟩ := prefix_ready_verify_callback source.block source.selected source.inputSite
      source.evaluation hit job source.jobBound source.heightBound p hp backend batches signing false (some hash160) profile
    unfold pendingAnswer
    unfold At
    rw [show (ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
      (NU8HistoricalScriptContexts.origin j) i (.verify trial .empty false) true false (some hash160) profile) s =
        verifyTurn backend profile (context job j tx input i) trial typed.val t from callback typed s t computed]
    have delivered := verify_service (turns.verify i trial digest accepted hit {c with batches := staged.2}) fit
      (eq ▸ frames typed) t ht
    rw [eq]
    change ∃ a v, verifyTurn backend profile (context job j tx input i) trial digest t = .ok a v ∧
      a = .verify trial digest accepted ∧ cells (verifyRecord trial digest c staged) v
    simpa only [At, verifyRecord, ← recorded] using delivered
  | sha256d bytes =>
    have plan := sprout_plan_only (by simpa only [NU8ScriptDigestCapacity.historical_local_plan] using pureDemand)
    have bounds := source.evaluation.verify_shape (List.mem_of_getElem? hit)
    have occurrence := selected_occurrence_bounded source.block source.selected
    have ⟨txWire, branch⟩ := selected_wire_branch source.block source.selected
    have signingContext := NU8HistoricalScriptContexts.signing_context bounds
      (NU8HistoricalScriptContexts.origin_bound j source.heightBound p.property hp)
      source.jobBound occurrence (version_bound tx) branch (input_bounded txWire source.inputSite)
      (Zcash.Experimental.NU8.Resources.ScriptCoordinates.event_ordinal source.evaluation hit)
    let ctx := context job j tx input i
    let signingCtx := ctx.setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate))
    have signingFit : ScriptBackend.EventFits signingCtx (.hash trial.candidate.site .hash256 bytes .empty) := by
      obtain ⟨v, h⟩ := sprout_view plan
      subst tx
      obtain ⟨b, exactDemand, fitted⟩ := signing_sha signingContext wireSpec rawSize meaning source.evaluation
        (List.mem_of_getElem? hit) job j.txIndex i
      have eq := ScriptDigest.Demand.sha256d.inj (Except.ok.inj (pureDemand.symm.trans exactDemand))
      exact eq ▸ fitted
    have sign := hash_service (turns.sign i trial digest accepted bytes hit plan {c with batches := staged.2})
      signingFit (fun _ impossible => by cases impossible)
    have verifyFrame : ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial digest false)] := by
      cases verdict with
      | error => exact ScriptBackend.event_fits_frames fit
      | ok result =>
        cases result
        obtain ⟨v, eq⟩ := sprout_view plan
        subst tx
        have execution : ScriptExecution.InputSource Model.hash prim (.sprout v) j.previousOutputs input wire coin events :=
          ⟨source.inputSite, source.spent, source.evaluation, source.primitive, source.message⟩
        obtain ⟨_, _, frames, _⟩ := prefix_sprout_callback source.block source.shape source.selected execution
          hit job source.jobBound source.heightBound p hp backend batches signing false (some hash160) profile
        exact frames ⟨digest, fit.2.2.2.2.1⟩
    have callback : pendingAnswer backend batches signing hash160 job j tx input profile i (.verify trial .empty false) s =
        (do
          let reply ← hashTurn backend profile false signingCtx (.hash trial.candidate.site .hash256 bytes .empty)
          let .hash _ _ _ msg := reply | throw (IO.userError "script-backend protocol: signing hash")
          signing.modify (·.push reply)
          verifyTurn backend profile ctx trial msg) t := by
      unfold pendingAnswer ScriptTrace.answer
      change EST.bind (ScriptDigest.messageM (captureLocal batches) job j.txIndex tx j.previousOutputs input i trial) _ s = _
      apply bind_run computed
      unfold verifyTurn hashTurn signingCtx ctx context NU8HistoricalScriptContexts.eventContext
      by_cases owned : profile.hash.isSome = true
      · simp only [owned, ite_true]
        rfl
      · by_cases shaRoute : (false || profile.enabled) = true
        · simp only [ite_eq_right owned, ite_eq_left shaRoute]
          rfl
        · simp only [ite_eq_right owned, ite_eq_right shaRoute]
          rfl
    unfold At
    rw [callback]
    obtain ⟨reply, n, delivered, equal, hn⟩ := sign t ht
    subst reply
    obtain ⟨_, v, written, hv⟩ := writes.sign {c with batches := staged.2}
      (.hash trial.candidate.site .hash256 bytes digest) n hn
    obtain ⟨out, last, verified, eq, done⟩ := verify_service
      (turns.verify i trial digest accepted hit
        {c with batches := staged.2, signing := c.signing.push (.hash trial.candidate.site .hash256 bytes digest)})
      fit verifyFrame v hv
    refine ⟨out, last, bind_run delivered (bind_run written verified), eq, ?_⟩
    change cells (verifyRecord trial digest c staged) last
    simpa only [verifyRecord, ← recorded] using done

private def DriveReplies (cells : TraceCells → World → Prop) (call : Nat → VM.Event → IO VM.Event)
    (step : Nat → VM.Event → TraceCells → TraceCells) (i : Nat) (e : VM.Event) : Prop :=
  match e with
  | .attempt _ => ∀ c, step i e c = c
  | .hash site alg input _ => ∀ c s, cells c s →
      At (call i (.hash site alg input .empty)) s
        (fun a t => a = e ∧ cells (step i e c) t)
  | .verify trial _ _ => ∀ c s, cells c s →
      At (call i (.verify trial .empty false)) s
        (fun a t => a = e ∧ cells (step i e c) t)

private theorem drive_reached {cells call step plan events result} (path : VM.Runs plan events result)
    (prior : Array VM.Event) (c : TraceCells) {s} (hs : cells c s)
    (replies : ∀ i e, events[i]? = some e → DriveReplies cells call step (prior.size + i) e) :
    At (ScriptTrace.drive call plan prior) s
      (fun a t => a = (prior.toList ++ events, result) ∧
        cells ((events.zipIdx prior.size).foldl (fun c e => step e.2 e.1 c) c) t) := by
  induction path generalizing prior c s with
  | done => exact At.pure ⟨by simp, hs⟩
  | attempt rest ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [List.zipIdx_cons, List.foldl_cons, DriveReplies, Nat.add_zero] at *
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append, head] using
      ih (prior.push _) c hs (fun i e hit => by
        simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)
  | hash _ _ ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [DriveReplies, Nat.add_zero] at head
    apply (head c s hs).bind
    rintro _ u ⟨rfl, hu⟩
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append,
      List.zipIdx_cons, List.foldl_cons] using ih (prior.push _) _ hu (fun i e hit => by
      simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)
  | verify _ _ ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [DriveReplies, Nat.add_zero] at head
    apply (head c s hs).bind
    rintro _ u ⟨rfl, hu⟩
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append,
      List.zipIdx_cons, List.foldl_cons] using ih (prior.push _) _ hu (fun i e hit => by
      simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)

private theorem record_zipIdx (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (i : Nat) (events : List VM.Event) (c : TraceCells) :
    (events.zipIdx i).foldl (fun c e => recordEvent job j tx input profile e.2 e.1 c) c =
      record job j tx input profile i events c := by
  induction events generalizing i c with
  | nil => rfl
  | cons e events ih =>
    simpa only [List.zipIdx_cons, List.foldl_cons, record] using
      ih (i + 1) (recordEvent job j tx input profile i e c)

theorem HistoricalRunService.runAt {cells backend batches signing job j tx input wire coin hash160 profile events verdict}
    (service : HistoricalRunService cells backend batches signing job j tx input wire coin hash160 profile events verdict)
    (c : TraceCells) {s} (start : cells c s) :
    At (ScriptTrace.drive (fun ordinal event =>
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
        (NU8HistoricalScriptContexts.origin j) ordinal event true false (some hash160) profile)
      (ScriptExecution.program tx input wire coin)) s
      (fun a t => a = (events, verdict) ∧ cells (record job j tx input profile 0 events c) t) := by
  obtain ⟨_, _, _, _, _, source⟩ := service.source
  have path : VM.Runs (ScriptExecution.program tx input wire coin) events verdict :=
    (VM.execute_iff _ _ _ _ _).mpr source.evaluation
  have turns (i e) (hit : events[i]? = some e) :
      DriveReplies cells (pendingAnswer backend batches signing hash160 job j tx input profile)
        (recordEvent job j tx input profile) i e := by
    cases e with
    | attempt => exact fun _ => rfl
    | hash => exact fun c _ hs => hash_step source service.turns service.writes hit c hs
    | verify => exact fun c _ hs => verify_step source service.turns service.writes hit c hs
  rw [← record_zipIdx job j tx input profile 0 events c]
  have reached := drive_reached (call := pendingAnswer backend batches signing hash160 job j tx input profile)
    path #[] c start (fun i e hit => by simpa only [Array.size_empty, Nat.zero_add] using turns i e hit)
  unfold pendingAnswer at reached
  simpa only [Array.size_empty, Array.toList_empty, List.nil_append] using reached

theorem HistoricalRunService.runVerdict {cells backend batches signing job j tx input wire coin hash160 profile events verdict}
    (service : HistoricalRunService cells backend batches signing job j tx input wire coin hash160 profile events verdict) :
    Service (fun s => ∃ c, cells c s) (ScriptTrace.drive (fun ordinal event =>
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
        (NU8HistoricalScriptContexts.origin j) ordinal event true false (some hash160) profile)
      (ScriptExecution.program tx input wire coin)) (events, verdict) := by
  rintro s ⟨c, hc⟩
  exact (service.runAt c hc).weaken (fun _ _ ⟨equal, hc⟩ => ⟨equal, _, hc⟩)

theorem HistoricalVMService.run {cells backend batches signing job j tx input wire coin hash160 profile events}
    (service : HistoricalVMService cells backend batches signing job j tx input wire coin hash160 profile events) :
    Service (fun s => ∃ c, cells c s) (ScriptTrace.drive (fun ordinal event =>
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
        (NU8HistoricalScriptContexts.origin j) ordinal event true false (some hash160) profile)
      (ScriptExecution.program tx input wire coin)) (events, .ok ()) :=
  service.runVerdict

end Zcash.Runtime.NU8HistoricalVMService
