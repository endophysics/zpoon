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

/-- Which operation reaches the terminal mandatory write, independently of
whether that write is acknowledged. -/
inductive InterruptionCase where
  | ordinary (stop : PrivateInterruption)
  | quotaRowDenied (ordinal : Nat)

def InterruptionCase.gate : InterruptionCase → PrivateInterruption
  | .ordinary stop => stop
  | .quotaRowDenied n => .quota n

def InterruptionCase.resultStop : InterruptionCase → PrivateInterruption
  | .ordinary stop => stop
  | .quotaRowDenied n => .spool n

def InterruptionCase.saved : InterruptionCase → Bool
  | .ordinary stop => stop.saved
  | .quotaRowDenied _ => false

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

private theorem denied_return {context spool failed check c x s u} {answer : Except Failure (Checked c x)}
    (checked : check c x s = .ok answer u)
    (denied : AttemptDenied context spool failed c x answer u) :
    ∃ t v, persistAttempt context spool failed check c x s = .ok (.error .spool) t ∧
      (failed.get : IO Bool) t = .ok true v := by
  obtain ⟨_,_,_,t,v,read,append,mark,diagnose,flag⟩ := denied
  refine ⟨t,v,?_,flag⟩
  cases answer <;>
    simp only [persistAttempt, persistPublication, io_bind_apply, EST.bind, checked, read,
      Bool.false_eq_true, ↓reduceIte, append, mark, io_pure_apply, deniedAttemptDocument] at * <;>
    rw [diagnose]

abbrev InterruptedReady (providers : Providers) (live : LocalPhase → ReplayState) (capacity : Nat) :=
  LocalLive (LocalDelivery.TreeFunded providers live) capacity .ready

/-- The acknowledged prefix charges the concrete bytes of each checked row. -/
abbrev InterruptedPrefixStorage (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (ready : ReplayState) (checked : Candidate → ReplayState) (capacity origin ordinal : Nat) : Prop :=
  ∀ c x tail job bytes s (ok : Checked c x),
    c.generation < origin + ordinal → checked x c tail (job + 1) bytes s →
    let trace := AttemptTrace.canonical context c x (.ok ok)
    ∃ cursor, RowPrimitives spool failed capacity s bytes (attemptDocumentBytes trace) cursor ∧
      ∀ t, persistPublication spool failed (attemptDocument context c x (.ok ok)) s = .ok true t →
        ready (install ok) tail (job + 1) (charge bytes (attemptDocumentBytes trace)) t

/-- Physical supplies for ordinary interruptions: an acknowledged quota
row from the ready phase, or a denied row from the checked phase. -/
structure InterruptedStorage (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (ready : ReplayState) (checked : Candidate → ReplayState) (capacity origin : Nat)
    (stop : PrivateInterruption) : Prop where
  prefixRow : InterruptedPrefixStorage context spool failed ready checked capacity origin stop.ordinal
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

/-- Funding is needed only before the quota. At the quota itself the
original ready phase suffices, even if the replay could not issue a job. -/
abbrev QuotaRowDeniedReady (providers : Providers) (live : LocalPhase → ReplayState)
    (capacity origin ordinal : Nat) : ReplayState :=
  fun c blocks job bytes s => live .ready c blocks job bytes s ∧
    (c.generation < origin + ordinal → InterruptedReady providers live capacity c blocks job bytes s)

def InterruptionCase.Ready (mode : InterruptionCase) (providers : Providers) (live : LocalPhase → ReplayState)
    (capacity origin : Nat) : ReplayState :=
  match mode with
  | .ordinary _ => InterruptedReady providers live capacity
  | .quotaRowDenied n => QuotaRowDeniedReady providers live capacity origin n

/-- The terminal quota row is denied in the ready phase, without entering
the checker or allocating a job at that ordinal. The marker also prevents
a subsequent decision append. -/
structure QuotaRowDeniedServices (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (capacity origin ordinal : Nat) where
  localHost : 0 < ordinal → LocalDelivery.Host providers live
  prefixRow : 0 < ordinal →
    InterruptedPrefixStorage context spool failed (QuotaRowDeniedReady providers live capacity origin ordinal)
      (fun x => LocalLive (LocalDelivery.TreeFunded providers live) capacity (.checked x))
      capacity origin ordinal
  deniedRow : ∀ c x tail job bytes s,
    c.generation = origin + ordinal → live .ready c (x :: tail) job bytes s →
    AttemptDenied context spool failed c x (.error .attemptBudget) s

def InterruptionCase.Services (mode : InterruptionCase)
    (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (capacity : Nat)
    (run : SelectionProbe.Session) (key : Ticket) (base : Path)
    (blocks : List Candidate) (bytes : Nat) (start : World) : Type :=
  match mode with
  | .ordinary stop => InterruptedServices providers live context spool failed capacity stop run key base blocks bytes start
  | .quotaRowDenied n => QuotaRowDeniedServices providers live context spool failed capacity run.book.current.generation n

private def InterruptedTerminal (mode : InterruptionCase) (context : AttemptContext) (spool : Attempts)
    (failed : IO.Ref Bool) (ready : ReplayState) (checked : Candidate → ReplayState) (capacity origin : Nat) : Prop :=
  ∀ (c : Controller) (x : Candidate) (tail : List Candidate) (job bytes : Nat) (s : World),
    c.generation = origin + mode.gate.ordinal →
    match mode with
    | .ordinary (.quota _) =>
      ready c (x :: tail) job bytes s →
      let trace := AttemptTrace.canonical context c x (.error .attemptBudget)
      ∃ cursor, RowPrimitives spool failed capacity s bytes (attemptDocumentBytes trace) cursor
    | .ordinary (.spool _) =>
      ∀ u (ok : Checked c x), checked x c tail (job + 1) bytes u →
        AttemptDenied context spool failed c x (.ok ok) u
    | .quotaRowDenied _ =>
      ready c (x :: tail) job bytes s →
      AttemptDenied context spool failed c x (.error .attemptBudget) s

private theorem suffix_join {base middle endPath : Path} {left right : List Edge}
    (first : Suffix base left middle) (rest : Suffix middle right endPath) :
    Suffix base (left ++ right) endPath := by
  induction rest with
  | here => simpa only [List.append_nil] using first
  | next _ ih => simpa only [List.append_assoc] using Suffix.next ih

private theorem rebuild_interrupted {p realize ready checked source limit c blocks final s job bytes context spool failed}
    {mode : InterruptionCase} {remaining progress : Nat}
    (route : Itinerary source c.active.state blocks final)
    (delivery : origin < limit → CheckedDelivery ready checked source (fun _ => True) limit (attemptWith p limit realize))
    (prefixRows : origin < origin + mode.gate.ordinal →
      InterruptedPrefixStorage context spool failed ready checked capacity origin mode.gate.ordinal)
    (terminal : InterruptedTerminal mode context spool failed ready checked capacity origin)
    (initial : ready c blocks job bytes s)
    (clock : c.generation = origin + progress)
    (index : progress + remaining = mode.gate.ordinal) (entered : remaining < blocks.length)
    (boundary : mode.gate.limitAt c.generation remaining limit) :
    At (rebuildM (persistAttempt context spool failed (attemptWith p limit realize)) c progress blocks) s
      (fun result t => result = .error ⟨mode.resultStop.cause,mode.gate.ordinal,c.generation + remaining⟩ ∧
        (∃ next edges, Suffix c.active edges next ∧ edges.map Edge.source = (blocks.take remaining).map Candidate.source) ∧
        (mode.saved = true → ∃ endBytes, QuotaRows context spool failed (attemptWith p limit realize)
          c blocks bytes s endBytes t) ∧
        (mode.saved = false → ∃ u, (failed.get : IO Bool) t = .ok true u)) := by
  generalize parent : c.active.state = before at route
  induction route generalizing c s job bytes remaining progress with
  | here => simp at entered
  | @next before x after tail final permitted rest ih =>
    rw [rebuildM]
    cases remaining with
    | zero =>
      have ordinal : progress = mode.gate.ordinal := by omega
      have clockStop : c.generation = origin + mode.gate.ordinal := by rwa [ordinal] at clock
      have quotaGate (atLimit : c.generation = limit) :
          attemptWith p limit realize c x s = .ok (.error .attemptBudget) s := by
        rw [← atLimit,attemptWith_budget_zero]
        rfl
      cases mode with
      | ordinary stop =>
        cases stop with
        | quota n =>
          have gate := quotaGate (by
            simpa only [InterruptionCase.gate, PrivateInterruption.limitAt, Nat.add_zero] using boundary)
          let trace := AttemptTrace.canonical context c x (.error .attemptBudget)
          obtain ⟨_,space⟩ := terminal c x tail job bytes s clockStop initial
          obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
          apply bind_at (persistAttempt_at gate record)
          exact At.pure ⟨by simp [InterruptionCase.resultStop,PrivateInterruption.cause,ordinal],
            ⟨c.active,[],.here,rfl⟩,fun _ => ⟨_,.refusal gate record⟩,
            by simp [InterruptionCase.saved,PrivateInterruption.saved]⟩
        | spool n =>
          have room : c.generation < limit := by
            simpa only [InterruptionCase.gate,PrivateInterruption.limitAt,Nat.add_zero] using boundary
          obtain ⟨ok,u,actual,phase,_,_⟩ := delivery (by omega) c x tail after s job bytes
            (parent.symm ▸ permitted) initial room
          obtain ⟨t,v,refused,flag⟩ := denied_return actual (terminal c x tail job bytes s clockStop u ok phase)
          apply bind_at refused
          exact At.pure ⟨by simp [InterruptionCase.resultStop,PrivateInterruption.cause,ordinal],
            ⟨c.active,[],.here,rfl⟩,by simp [InterruptionCase.saved,PrivateInterruption.saved],fun _ => ⟨v,flag⟩⟩
      | quotaRowDenied n =>
        have gate := quotaGate (by
          simpa only [InterruptionCase.gate, PrivateInterruption.limitAt, Nat.add_zero] using boundary)
        obtain ⟨t,v,refused,flag⟩ := denied_return gate (terminal c x tail job bytes s clockStop initial)
        apply bind_at refused
        exact At.pure ⟨by simp [InterruptionCase.resultStop,PrivateInterruption.cause,ordinal],
          ⟨c.active,[],.here,rfl⟩,by simp [InterruptionCase.saved],fun _ => ⟨v,flag⟩⟩
    | succ k =>
      have room : c.generation < limit := by
        cases gate : mode.gate <;> simp only [gate,PrivateInterruption.limitAt] at boundary <;> omega
      obtain ⟨ok,u,actual,phase,child,_⟩ := delivery (by omega) c x tail after s job bytes
        (parent.symm ▸ permitted) initial room
      let trace := AttemptTrace.canonical context c x (.ok ok)
      obtain ⟨_,space,next⟩ := prefixRows (by omega) c x tail job bytes u ok (by omega) phase
      obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
      apply bind_at (persistAttempt_at actual record)
      have later := ih (next t record) (s := t) (progress := progress + 1) (remaining := k)
        (by change c.generation + 1 = _; omega)
        (by omega) (by simp only [List.length_cons] at entered; omega) (by
          change mode.gate.limitAt (c.generation + 1) k limit
          cases gate : mode.gate <;> simp only [gate,PrivateInterruption.limitAt] at boundary ⊢ <;> omega) child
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

def InterruptionCase.result (mode : InterruptionCase) (book : Book) : Result :=
  ⟨{book with current := ⟨book.current.active,book.current.generation + mode.gate.ordinal + 1⟩},
    .blocked,mode.gate.ordinal,some mode.resultStop.cause⟩

private theorem sealDeniedAttempt {spool failed} {execute : IO α} {evidence : α → Option Document}
    {step row s t u}
    (ran : execute s = .ok step t) (need : evidence step = some row)
    (flag : (failed.get : IO Bool) t = .ok true u) :
    sealSelected spool failed execute evidence s = .ok (step,false) u := by
  simp only [sealSelected,persistPublication,io_bind_apply,EST.bind,ran,need,flag,↓reduceIte,io_pure_apply]

/-- Run the real selected replacement to its reached interruption. A denied
mandatory row sets the spool marker before sealing, even when the row
records a quota refusal rather than a checker result. -/
theorem run_reached_interruption {sdk providers root run tip start context spool failed live job bytes capacity}
    {mode : InterruptionCase}
    (selected : LocalSource.StartupSelection sdk providers)
    (history : RetainedSource sdk providers root run.book)
    (chosen : nominate run.book = .ok tip)
    (unique : ∀ a ∈ run.book.tips, a.rank = tip.rank → a = tip)
    (short : mode.gate.ordinal < (replacement run.book tip).length)
    (initial : let quote := retainedMeasurement context false selected history chosen
      mode.Ready providers live capacity run.book.current.generation ⟨quote.base,run.book.current.generation⟩
        (replacement run.book tip) job bytes start)
    (services : let quote := retainedMeasurement context false selected history chosen
      mode.Services providers live context spool failed capacity run (ticket run.book tip)
        quote.base (replacement run.book tip) bytes start) :
    let key := ticket run.book tip
    At (TypedSelection.runSealed providers context spool failed run (.publish key mode.gate.budget)) start
      (fun sealed _ => sealed = (publishTransition key (mode.result run.book), mode.saved) ∧
        InterruptedPrefix run.book tip mode.gate.ordinal) := by
  let quote := retainedMeasurement context false selected history chosen
  let key := ticket run.book tip
  let limit := run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.gate.budget
  let checker := attemptWith providers limit (configured providers false true)
  let wrapped := persistAttempt context spool failed checker
  let origin := run.book.current.generation
  let ready := mode.Ready providers live capacity origin
  let checked := fun x => LocalLive (LocalDelivery.TreeFunded providers live) capacity (.checked x)
  have host (dispatch : origin < limit) : LocalDelivery.Host providers live := by
    cases mode with
    | ordinary stop => exact (show InterruptedServices .. from services).localHost
    | quotaRowDenied n =>
      change origin < origin + n at dispatch
      exact (show QuotaRowDeniedServices .. from services).localHost (by omega)
  have prefixRows (nonzero : origin < origin + mode.gate.ordinal) :
      InterruptedPrefixStorage context spool failed ready checked capacity origin mode.gate.ordinal := by
    cases mode with
    | ordinary stop => exact (show InterruptedServices .. from services).attempts.prefixRow
    | quotaRowDenied n =>
      change origin < origin + n at nonzero
      exact (show QuotaRowDeniedServices .. from services).prefixRow (by omega)
  have terminal : InterruptedTerminal mode context spool failed ready checked capacity run.book.current.generation := by
    intro c x tail job bytes s reached
    cases mode with
    | ordinary stop =>
      cases stop with
      | quota n => exact (show InterruptedServices .. from services).attempts.quotaRow n rfl c x tail job bytes s reached
      | spool n =>
        intro u ok phase
        exact (show InterruptedServices .. from services).attempts.deniedRow n rfl c x tail job bytes u ok reached phase
    | quotaRowDenied n =>
      intro atQuota
      exact (show QuotaRowDeniedServices .. from services).deniedRow c x tail job bytes s reached atQuota.1
  have delivery (dispatch : origin < limit) : CheckedDelivery ready checked
      (fun parent x after => LocalSource.Allowed sdk parent x.source after ∧ replayReceipts providers x.receipts = [])
      (fun _ => True) limit checker := by
    intro c x tail after s job bytes permitted entered room
    have funded : InterruptedReady providers live capacity c (x :: tail) job bytes s := by
      cases mode with
      | ordinary _ => exact entered
      | quotaRowDenied n =>
        change c.generation < origin + n at room
        exact (show QuotaRowDeniedReady providers live capacity origin n c (x :: tail) job bytes s from entered).2 room
    exact LocalDelivery.checked_from (p := WorkerLocalExecution.interpretations)
      (check := LocalDecision.check) (equihash := false) (replay := true) (limit := limit)
      ⟨selected.startup,selected.script,selected.challenge,_,selected.sapling⟩
      ⟨rfl,rfl,rfl,rfl⟩ (host dispatch)
      (fun {parent x after} (source : LocalSource.Allowed sdk parent x.source after ∧
        replayReceipts providers x.receipts = []) => source.1.localPlanFor selected false source.2)
      c x tail after s job bytes permitted funded room
  have allowance (stop : PrivateInterruption) (reached : stop.ordinal < (replacement run.book tip).length) :
      stop.limitAt run.book.current.generation stop.ordinal
        (run.book.current.generation + SelectionProbe.publishAllowance run.book key stop.budget) := by
    cases stop with
    | quota n => rfl
    | spool n =>
      change run.book.current.generation + n <
        run.book.current.generation + SelectionProbe.publishAllowance run.book key none
      rw [publishAllowance_default unique chosen]
      exact Nat.add_lt_add_left reached _
  obtain ⟨_,u,rebuilt,equal,⟨next,edges,journal,originals⟩,rows,flag⟩ :=
    rebuild_interrupted (progress := 0) quote.route delivery prefixRows terminal initial rfl (Nat.zero_add _)
      short (allowance mode.gate short)
  rw [equal] at rebuilt
  let branchStop : Stop := ⟨mode.resultStop.cause,mode.gate.ordinal,run.book.current.generation + mode.gate.ordinal⟩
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
  have status : result.status = .blocked := by
    cases mode with
    | ordinary stop => cases stop <;> rfl
    | quotaRowDenied _ => rfl
  have kept := choose_retained_refused (equihash := false) ⟨start,u,ran⟩
    (by rw [status]; nofun)
  have active : result.book.current.active = run.book.current.active := kept.1
  have generations : result.book.current.generation = run.book.current.generation + mode.gate.ordinal + 1 := branch.2
  have resultEq : result = mode.result run.book := by
    have current : result.book.current =
        ⟨run.book.current.active,run.book.current.generation + mode.gate.ordinal + 1⟩ := by
      rw [← active, ← generations]
    have shape : result.book = {run.book with current := result.book.current} := rfl
    change Result.mk result.book result.status mode.gate.ordinal (some mode.resultStop.cause) = _
    rw [shape,current,status]
    rfl
  let step := publishTransition key result
  have executed : TypedSelection.execute providers context spool failed run (.publish key mode.gate.budget) start =
      .ok step u := by
    rw [TypedSelection.execute_publish]
    change (chooseRetained providers (configured providers false false) (persistAttempt context spool failed)
      limit run.book key >>= fun answer => pure (publishTransition key answer)) start = _
    simp only [io_bind_apply,EST.bind,ran,io_pure_apply,step]
  have retired : run.book.current.generation < result.book.current.generation := by rw [generations]; omega
  obtain ⟨row,need⟩ := WorkerSelected.selectedEvidence_some (run := run) (key := key)
    (op := context.operation) (outcome := historicalOutcome context.invocation context.owner context.operation) retired
  have historyPrefix : InterruptedPrefix run.book tip mode.gate.ordinal :=
    ⟨quote.base,next,edges,quote.restored,journal,originals⟩
  have sealed : ∃ t, TypedSelection.runSealed providers context spool failed run (.publish key mode.gate.budget) start =
      .ok (step,mode.saved) t := by
    unfold TypedSelection.runSealed
    cases saving : mode.saved with
    | false =>
      obtain ⟨t,marked⟩ := flag saving
      exact ⟨t,sealDeniedAttempt (spool := spool) executed need marked⟩
    | true =>
      obtain ⟨endBytes,extent⟩ := rows saving
      have space : ∃ cursor, RowPrimitives spool failed capacity u endBytes
          (fragmentBytes (SelectionDecisionTrace.canonical run.book.current
            (historicalOutcome context.invocation context.owner context.operation) step).fragments) cursor := by
        cases mode with
        | ordinary stop =>
          cases stop with
          | quota n => exact (show InterruptedServices .. from services).decision n rfl endBytes u step extent executed
          | spool _ => cases saving
        | quotaRowDenied _ => cases saving
      obtain ⟨_,primitives⟩ := space
      obtain ⟨t,record⟩ := primitives.record (fun w _ => selectionEvidence_append need w)
      exact ⟨t,sealSelected_at executed need record⟩
  obtain ⟨t,ran⟩ := sealed
  refine ⟨(step,mode.saved),t,ran,?_,historyPrefix⟩
  simp only [step,resultEq,key]

/-- Ordinary interruption: quota seals the terminal attempt and decision
rows; a denied checked row stops sealing at the marker. -/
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
        InterruptedPrefix run.book tip stop.ordinal) :=
  run_reached_interruption (mode := .ordinary stop) selected history chosen unique short initial services

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
