import Zcash.Runtime.Historical.LocalHistoryRetained
import Zcash.Runtime.Historical.BranchBudget
import Zcash.Runtime.Historical.TypedSelectionProofs

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerDocument WorkerAttempt WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)
open Zcash.Validation.Historical.Ironwood

local macro "attemptIdentity" : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Runtime.Historical.WorkerPublication 0) ++
    `Zcash.Runtime.Historical.BranchProbe.WorkerPublication.attemptIdentity)

private theorem io_bind_apply (act : IO α) (next : α → IO β) (s : World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem io_pure_apply (a : α) (s : World) :
    (pure a : IO α) s = .ok a s := rfl

/-- The interruption is at the next original occurrence after this many
acknowledged, successful checks. A quota stop has no checker allocation at
that occurrence; a spool stop can follow a successful check of it. -/
inductive PrivateInterruption where
  | quota (ordinal : Nat)
  | spool (ordinal : Nat)

def PrivateInterruption.ordinal : PrivateInterruption → Nat
  | .quota n | .spool n => n

def PrivateInterruption.budget : PrivateInterruption → Option Nat
  | .quota n => some n
  | .spool _ => none

def PrivateInterruption.cause : PrivateInterruption → Failure
  | .quota _ => .attemptBudget
  | .spool _ => .spool

def PrivateInterruption.saved : PrivateInterruption → Bool
  | .quota _ => true
  | .spool _ => false

def PrivateInterruption.limitAt (stop : PrivateInterruption) (generation remaining limit : Nat) : Prop :=
  match stop with
  | .quota _ => generation + remaining = limit
  | .spool _ => generation + remaining < limit

/-- The actual diagnostic written when an attempt cannot be acknowledged.
It describes the failed storage occurrence, not a replayable accepted row. -/
def deniedAttemptDocument (context : AttemptContext) (c : Controller) (x : Candidate)
    (answer : Except Failure (Checked c x)) : Document :=
  object ((attemptIdentity context c x).map (fun r => (r.1,r.2.document)) ++
    [("incomplete", value "spool"), ("sourceBytes", value x.source.raw.size),
     ("reason", value (match answer with | .error e => code e | .ok _ => "checked"))])

/-- Physical operations at the failed mandatory attempt. The later read
sees its failure marker; the decision will not issue another append. -/
def AttemptDenied (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (c : Controller) (x : Candidate) (answer : Except Failure (Checked c x)) (s : World) : Prop :=
  ∃ read attempted marked diagnosed seen,
    (failed.get : IO Bool) s = .ok false read ∧
    spool.recordMandatory (attemptDocument context c x answer) read = .ok false attempted ∧
    (failed.set true : IO Unit) attempted = .ok () marked ∧
    (context.failedAttempt.set (some (deniedAttemptDocument context c x answer)) : IO Unit) marked =
      .ok () diagnosed ∧
    (failed.get : IO Bool) diagnosed = .ok true seen

private theorem denied_return {context spool failed check c x s u} {ok : Checked c x}
    (checked : check c x s = .ok (.ok ok) u)
    (denied : AttemptDenied context spool failed c x (.ok ok) u) :
    ∃ t v, persistAttempt context spool failed check c x s = .ok (.error .spool) t ∧
      (failed.get : IO Bool) t = .ok true v := by
  obtain ⟨_,_,_,t,v,read,append,mark,diagnose,flag⟩ := denied
  refine ⟨t,v,?_,flag⟩
  simp only [persistAttempt, persistPublication, io_bind_apply, EST.bind, checked, read,
    Bool.false_eq_true, ↓reduceIte, append, mark, io_pure_apply, deniedAttemptDocument] at *
  rw [diagnose]

abbrev InterruptedReady (providers : Providers) (live : LocalPhase → ReplayState) (capacity : Nat) :=
  LocalLive (LocalDelivery.TreeFunded providers live) capacity .ready

/-- Physical supplies for the reached writes. The prefix uses the concrete
byte charge of each acknowledged row. The terminal quota row does not
require a checked phase; the denied attempt row does. -/
structure InterruptedStorage (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (ready : ReplayState) (checked : Candidate → ReplayState) (capacity origin : Nat)
    (stop : PrivateInterruption) : Prop where
  prefixRow : ∀ c x tail job bytes s (ok : Checked c x),
    c.generation < origin + stop.ordinal → checked x c tail (job + 1) bytes s →
    let trace := AttemptTrace.canonical context c x (.ok ok)
    ∃ cursor, RowPrimitives spool failed capacity s bytes (attemptDocumentBytes trace) cursor ∧
      ∀ t, persistPublication spool failed (attemptDocument context c x (.ok ok)) s = .ok true t →
        ready (install ok) tail (job + 1) (charge bytes (attemptDocumentBytes trace)) t
  quotaRow : ∀ n, stop = .quota n → ∀ c x tail job bytes s,
    c.generation = origin + n → ready c (x :: tail) job bytes s →
    let trace := AttemptTrace.canonical context c x (.error .attemptBudget)
    ∃ cursor, RowPrimitives spool failed capacity s bytes (attemptDocumentBytes trace) cursor
  deniedRow : ∀ n, stop = .spool n → ∀ c x tail job bytes s (ok : Checked c x),
    c.generation = origin + n → checked x c tail (job + 1) bytes s →
    AttemptDenied context spool failed c x (.ok ok) s

/-- The spool extent at a quota stop comes from the actual checked prefix
and the acknowledged terminal refusal row, not an arbitrary offset. -/
inductive QuotaRows (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (check : Checker IO) :
    Controller → List Candidate → Nat → World → Nat → World → Prop where
  | refusal {c x tail bytes s t}
      (gate : check c x s = .ok (.error .attemptBudget) s)
      (row : persistPublication spool failed (attemptDocument context c x (.error .attemptBudget)) s = .ok true t) :
      QuotaRows context spool failed check c (x :: tail) bytes s
        (charge bytes (attemptDocumentBytes (AttemptTrace.canonical context c x (.error .attemptBudget)))) t
  | accepted {c x tail bytes s u v endBytes t} {ok : Checked c x}
      (ran : check c x s = .ok (.ok ok) u)
      (row : persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true v)
      (rest : QuotaRows context spool failed check (install ok) tail
        (charge bytes (attemptDocumentBytes (AttemptTrace.canonical context c x (.ok ok)))) v endBytes t) :
      QuotaRows context spool failed check c (x :: tail) bytes s endBytes t

/-- Source-independent host services, parameterized by the actual local
source itinerary. The decision append is only needed on the quota arm. -/
structure InterruptedServices (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (capacity : Nat)
    (stop : PrivateInterruption) (run : SelectionProbe.Session) (key : Ticket) (base : Path)
    (blocks : List Candidate) (bytes : Nat) (start : World) where
  localHost : LocalDelivery.Host providers live
  attempts : InterruptedStorage context spool failed (InterruptedReady providers live capacity)
    (fun x => LocalLive (LocalDelivery.TreeFunded providers live) capacity (.checked x))
    capacity run.book.current.generation stop
  decision : ∀ n, stop = .quota n → ∀ endBytes s (step : SelectionProbe.Transition),
    QuotaRows context spool failed
      (attemptWith providers (run.book.current.generation + SelectionProbe.publishAllowance run.book key stop.budget)
        (configured providers false true)) ⟨base,run.book.current.generation⟩ blocks bytes start endBytes s →
    TypedSelection.execute providers context spool failed run (.publish key stop.budget) start = .ok step s →
    let outcome := historicalOutcome context.invocation context.owner context.operation
    let trace := SelectionDecisionTrace.canonical run.book.current outcome step
    ∃ cursor, RowPrimitives spool failed capacity s endBytes (fragmentBytes trace.fragments) cursor

private theorem suffix_join {base middle endPath : Path} {left right : List Edge}
    (first : Suffix base left middle) (rest : Suffix middle right endPath) :
    Suffix base (left ++ right) endPath := by
  induction rest with
  | here => simpa only [List.append_nil] using first
  | next _ ih => simpa only [List.append_assoc] using Suffix.next ih

private theorem rebuild_interrupted {p realize ready checked source limit c blocks final s job bytes context spool failed stop}
    {remaining progress : Nat}
    (route : Itinerary source c.active.state blocks final)
    (delivery : CheckedDelivery ready checked source (fun _ => True) limit (attemptWith p limit realize))
    (storage : InterruptedStorage context spool failed ready checked capacity origin stop)
    (initial : ready c blocks job bytes s)
    (clock : c.generation = origin + progress)
    (index : progress + remaining = stop.ordinal) (entered : remaining < blocks.length)
    (boundary : stop.limitAt c.generation remaining limit) :
    At (rebuildM (persistAttempt context spool failed (attemptWith p limit realize)) c progress blocks) s
      (fun result t => result = .error ⟨stop.cause,stop.ordinal,c.generation + remaining⟩ ∧
        (∃ next edges, Suffix c.active edges next ∧ edges.map Edge.source = (blocks.take remaining).map Candidate.source) ∧
        (stop.saved = true → ∃ endBytes, QuotaRows context spool failed (attemptWith p limit realize)
          c blocks bytes s endBytes t) ∧
        (stop.saved = false → ∃ u, (failed.get : IO Bool) t = .ok true u)) := by
  generalize parent : c.active.state = before at route
  induction route generalizing c s job bytes remaining progress with
  | here => simp at entered
  | @next before x after tail final permitted rest ih =>
    rw [rebuildM]
    cases remaining with
    | zero =>
      have ordinal : progress = stop.ordinal := by omega
      have clockStop : c.generation = origin + stop.ordinal := by rwa [ordinal] at clock
      cases kind : stop with
      | quota n =>
        simp only [kind, PrivateInterruption.limitAt, Nat.add_zero] at boundary ordinal ⊢
        have gate : attemptWith p limit realize c x s = .ok (.error .attemptBudget) s := by
          rw [← boundary,attemptWith_budget_zero]
          rfl
        let trace := AttemptTrace.canonical context c x (.error .attemptBudget)
        obtain ⟨_,space⟩ := storage.quotaRow n kind c x tail job bytes s
          (by simpa only [kind,PrivateInterruption.ordinal] using clockStop) initial
        obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
        apply bind_at (persistAttempt_at gate record)
        exact At.pure ⟨by simp [PrivateInterruption.cause,ordinal],⟨c.active,[],.here,rfl⟩,
          fun _ => ⟨_,.refusal gate record⟩,by simp [PrivateInterruption.saved]⟩
      | spool n =>
        obtain ⟨ok,u,actual,phase,_,_⟩ := delivery c x tail after s job bytes
          (parent.symm ▸ permitted) initial (by simpa [kind,PrivateInterruption.limitAt] using boundary)
        obtain ⟨t,v,refused,flag⟩ := denied_return actual
          (storage.deniedRow n kind c x tail job bytes u ok
            (by simpa only [kind,PrivateInterruption.ordinal] using clockStop) phase)
        apply bind_at refused
        exact At.pure ⟨by simp [kind,PrivateInterruption.cause,ordinal],⟨c.active,[],.here,rfl⟩,
          by simp [PrivateInterruption.saved],fun _ => ⟨v,flag⟩⟩
    | succ k =>
      have room : c.generation < limit := by
        cases stop <;> simp only [PrivateInterruption.limitAt] at boundary <;> omega
      obtain ⟨ok,u,actual,phase,child,_⟩ := delivery c x tail after s job bytes
        (parent.symm ▸ permitted) initial room
      let trace := AttemptTrace.canonical context c x (.ok ok)
      obtain ⟨_,space,next⟩ := storage.prefixRow c x tail job bytes u ok (by omega) phase
      obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
      apply bind_at (persistAttempt_at actual record)
      have later := ih (next t record) (s := t) (progress := progress + 1) (remaining := k)
        (by change c.generation + 1 = _; omega)
        (by omega) (by simp only [List.length_cons] at entered; omega) (by
          change stop.limitAt (c.generation + 1) k limit
          cases stop <;> simp only [PrivateInterruption.limitAt] at * <;> omega) child
      refine later.weaken ?_
      rintro result u ⟨stopped,⟨next,edges,suffix,originals⟩,rows,flag⟩
      have one : Suffix c.active [recorded ok] (install ok).active := Suffix.next Suffix.here
      refine ⟨?_,⟨next,recorded ok :: edges,by simpa using suffix_join one suffix,?_⟩,
        fun acknowledged => ?_,flag⟩
      · simpa only [show (install ok).generation + k = c.generation + (k + 1) by
          change c.generation + 1 + k = _; omega] using stopped
      · simp [recorded,originals]
      · obtain ⟨endBytes,extent⟩ := rows acknowledged
        exact ⟨endBytes,.accepted actual record extent⟩

/-- The acknowledged private prefix follows exactly the retained contender's
original order from the common ancestor. It is not the installed path. -/
def InterruptedPrefix (book : Book) (tip : Tip) (n : Nat) : Prop :=
  ∃ base next edges, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
    Suffix base edges next ∧
    edges.map Edge.source = ((replacement book tip).take n).map Candidate.source

def interruptedResult (book : Book) (stop : PrivateInterruption) : Result :=
  ⟨{book with current := ⟨book.current.active,book.current.generation + stop.ordinal + 1⟩},
    .blocked,stop.ordinal,some stop.cause⟩

private theorem sealDeniedAttempt {spool failed} {execute : IO α} {evidence : α → Option Document}
    {step row s t u}
    (ran : execute s = .ok step t) (need : evidence step = some row)
    (flag : (failed.get : IO Bool) t = .ok true u) :
    sealSelected spool failed execute evidence s = .ok (step,false) u := by
  simp only [sealSelected,persistPublication,io_bind_apply,EST.bind,ran,need,flag,↓reduceIte,io_pure_apply]

/-- Run the real selected replacement up to a quota stop or the first
unacknowledged mandatory attempt. Both retained-history preservation
laws apply to these derived returns; no detached operation is rerun.
The quota attempt also needs its refusal row and the final decision row.
A failed attempt sets the spool marker before the decision is evaluated. -/
theorem run_interrupted {sdk providers root run tip start context spool failed stop live job bytes capacity}
    (selected : LocalSource.StartupSelection sdk providers)
    (history : RetainedSource sdk providers root run.book)
    (chosen : nominate run.book = .ok tip)
    (unique : ∀ a ∈ run.book.tips, a.rank = tip.rank → a = tip)
    (short : stop.ordinal < (replacement run.book tip).length)
    (initial : let quote := retainedMeasurement context false selected history chosen
      InterruptedReady providers live capacity ⟨quote.base,run.book.current.generation⟩
        (replacement run.book tip) job bytes start)
    (services : let quote := retainedMeasurement context false selected history chosen
      InterruptedServices providers live context spool failed capacity stop run (ticket run.book tip)
        quote.base (replacement run.book tip) bytes start) :
    let key := ticket run.book tip
    At (TypedSelection.runSealed providers context spool failed run (.publish key stop.budget)) start
      (fun sealed _ => sealed = (publishTransition key (interruptedResult run.book stop), stop.saved) ∧
        InterruptedPrefix run.book tip stop.ordinal) := by
  let quote := retainedMeasurement context false selected history chosen
  let key := ticket run.book tip
  let limit := run.book.current.generation + SelectionProbe.publishAllowance run.book key stop.budget
  let checker := attemptWith providers limit (configured providers false true)
  let wrapped := persistAttempt context spool failed checker
  -- `none` is the ticket's ordinary replay allowance; no adequate-budget
  -- equality is used to establish the quota arm.
  have delivery : CheckedDelivery (InterruptedReady providers live capacity)
      (fun x => LocalLive (LocalDelivery.TreeFunded providers live) capacity (.checked x))
      _ (fun _ => True) limit checker :=
    LocalDelivery.checked_from (p := WorkerLocalExecution.interpretations)
      (check := LocalDecision.check) ⟨selected.startup,selected.script,selected.challenge,_,selected.sapling⟩
      ⟨rfl,rfl,rfl,rfl⟩ services.localHost
      (fun {parent x after} (source : LocalSource.Allowed sdk parent x.source after ∧
        replayReceipts providers x.receipts = []) => source.1.localPlanFor selected false source.2)
  have boundary : stop.limitAt run.book.current.generation stop.ordinal limit := by
    cases stop with
    | quota n => rfl
    | spool n =>
      change run.book.current.generation + n <
        run.book.current.generation + SelectionProbe.publishAllowance run.book key none
      rw [publishAllowance_default unique chosen]
      exact Nat.add_lt_add_left short _
  obtain ⟨_,u,rebuilt,equal,⟨next,edges,journal,originals⟩,rows,flag⟩ :=
    rebuild_interrupted (progress := 0) quote.route delivery services.attempts initial rfl (Nat.zero_add _)
      short boundary
  rw [equal] at rebuilt
  let branchStop : Stop := ⟨stop.cause,stop.ordinal,run.book.current.generation + stop.ordinal⟩
  let raw := settle run.book.current (replacement run.book tip).length (.error branchStop)
  have reached : rebuildM wrapped ⟨quote.base,run.book.current.generation⟩ 0
      (replacement run.book tip) start = .ok (.error branchStop) u := rebuilt
  have cut : switchM wrapped run.book.current (handles run.book tip) (replacement run.book tip) start = .ok raw u := by
    simp only [switchM, quote.restored, io_bind_apply, EST.bind, reached, io_pure_apply, raw]
  have failure : raw.failure ≠ none := by simp [raw,settle,branchStop]
  have branch := private_suffix_refused (checker := wrapped) ⟨start,u,cut⟩ failure
  let result := finish run.book tip raw
  have ran : chooseRetained providers (configured providers false false) (persistAttempt context spool failed)
      limit run.book key start = .ok result u := by
    change publishM wrapped run.book key start = _
    simp only [publishM,chosen,key,↓reduceIte,io_bind_apply,EST.bind,cut,io_pure_apply,result]
  have status : result.status = .blocked := by cases stop <;> rfl
  have kept := choose_retained_refused (equihash := false) ⟨start,u,ran⟩
    (by rw [status]; nofun)
  have active : result.book.current.active = run.book.current.active := kept.1
  have generations : result.book.current.generation = run.book.current.generation + stop.ordinal + 1 := branch.2
  have resultEq : result = interruptedResult run.book stop := by
    have current : result.book.current = ⟨run.book.current.active,run.book.current.generation + stop.ordinal + 1⟩ := by
      rw [← active, ← generations]
    have shape : result.book = {run.book with current := result.book.current} := rfl
    change Result.mk result.book result.status stop.ordinal (some stop.cause) = _
    rw [shape,current,status]
    rfl
  let step := publishTransition key result
  have executed : TypedSelection.execute providers context spool failed run (.publish key stop.budget) start =
      .ok step u := by
    rw [TypedSelection.execute_publish]
    change (chooseRetained providers (configured providers false false) (persistAttempt context spool failed)
      limit run.book key >>= fun answer => pure (publishTransition key answer)) start = _
    simp only [io_bind_apply,EST.bind,ran,io_pure_apply,step]
  have retired : run.book.current.generation < result.book.current.generation := by rw [generations]; omega
  obtain ⟨row,need⟩ := WorkerSelected.selectedEvidence_some (run := run) (key := key)
    (op := context.operation) (outcome := historicalOutcome context.invocation context.owner context.operation) retired
  have historyPrefix : InterruptedPrefix run.book tip stop.ordinal :=
    ⟨quote.base,next,edges,quote.restored,journal,originals⟩
  have sealed : ∃ t, TypedSelection.runSealed providers context spool failed run (.publish key stop.budget) start =
      .ok (step,stop.saved) t := by
    unfold TypedSelection.runSealed
    cases kind : stop with
    | quota n =>
      obtain ⟨endBytes,extent⟩ := rows (by rw [kind]; rfl)
      obtain ⟨_,space⟩ := services.decision n kind endBytes u step extent executed
      let trace := SelectionDecisionTrace.canonical run.book.current
        (historicalOutcome context.invocation context.owner context.operation) step
      obtain ⟨t,record⟩ := space.record (fun w _ => selectionEvidence_append (trace := trace) need w)
      have completed := sealSelected_at executed need record
      exact ⟨t,by simpa only [kind,PrivateInterruption.saved] using completed⟩
    | spool n =>
      obtain ⟨t,marked⟩ := flag (by rw [kind]; rfl)
      have completed := sealDeniedAttempt (spool := spool) executed need marked
      exact ⟨t,by simpa only [kind,PrivateInterruption.saved] using completed⟩
  obtain ⟨t,ran⟩ := sealed
  refine ⟨(step,stop.saved),t,ran,?_,historyPrefix⟩
  simp only [step,resultEq,key]

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
