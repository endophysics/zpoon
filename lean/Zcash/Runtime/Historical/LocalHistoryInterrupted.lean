import Zcash.Runtime.Historical.LocalHistoryRetained
import Zcash.Runtime.Historical.BranchBudget
import Zcash.Runtime.Historical.TypedSelectionProofs
import Zcash.Runtime.Historical.LocalSourceFailure

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerDocument WorkerAttempt WorkerAuthorization WorkerPreparation
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical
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

/-- The first failed mandatory append, if any. An attempt denial prevents
even issuing a final decision append. -/
inductive InterruptionWrites where
  | sealed
  | attemptDenied
  | decisionDenied
  deriving DecidableEq

inductive ReplayAllocatorFailure where
  | exhausted
  | mismatch

def ReplayAllocatorFailure.cause : ReplayAllocatorFailure → Failure
  | .exhausted => .resource
  | .mismatch => .provider

/-- An attempt allowance is independent of mandatory writes and both tree
allocators. Stops after dispatch require positive remaining allowance. -/
inductive InterruptionCase where
  | ordinary (stop : PrivateInterruption)
  | quotaRowDenied (ordinal : Nat)
  | quotaDecisionDenied (ordinal : Nat)
  | treeJob (ordinal allowance : Nat) (writes : InterruptionWrites)
  | checkedRowDenied (ordinal : Nat) (allowance : Option Nat)
  | treeAllocator (ordinal : Nat) (allowance : Option Nat)
      (stop : ReplayAllocatorFailure) (writes : InterruptionWrites)

def InterruptionCase.ordinal : InterruptionCase → Nat
  | .ordinary stop => stop.ordinal
  | .quotaRowDenied n | .quotaDecisionDenied n | .treeJob n _ _
  | .checkedRowDenied n _ | .treeAllocator n _ _ _ => n

def InterruptionCase.budget : InterruptionCase → Option Nat
  | .ordinary stop => stop.budget
  | .quotaRowDenied n | .quotaDecisionDenied n => some n
  | .treeJob _ allowance _ => some allowance
  | .checkedRowDenied _ allowance | .treeAllocator _ allowance _ _ => allowance

def InterruptionCase.writes : InterruptionCase → InterruptionWrites
  | .ordinary (.quota _) => .sealed
  | .ordinary (.spool _) | .quotaRowDenied _ | .checkedRowDenied .. => .attemptDenied
  | .quotaDecisionDenied _ => .decisionDenied
  | .treeJob _ _ writes | .treeAllocator _ _ _ writes => writes

def InterruptionCase.saved (mode : InterruptionCase) : Bool :=
  decide (mode.writes = .sealed)

def InterruptionCase.checkTerminal : InterruptionCase → Bool
  | .ordinary (.spool _) | .checkedRowDenied .. => true
  | _ => false

def InterruptionCase.fuel (mode : InterruptionCase) : Nat :=
  mode.ordinal + mode.checkTerminal.toNat

def InterruptionCase.gateCause : InterruptionCase → Failure
  | .treeJob .. => .resource
  | .treeAllocator _ _ stop _ => stop.cause
  | .ordinary (.spool _) | .checkedRowDenied .. => .spool
  | _ => .attemptBudget

def InterruptionCase.atAllocator (mode : InterruptionCase) : Prop :=
  mode.gateCause = .resource ∨ mode.gateCause = .provider

def InterruptionCase.cause (mode : InterruptionCase) : Failure :=
  if mode.writes = .attemptDenied then .spool else mode.gateCause

def InterruptionCase.limitAt (mode : InterruptionCase) (generation remaining limit : Nat) : Prop :=
  if mode.gateCause = .attemptBudget then generation + remaining = limit else generation + remaining < limit

def InterruptionCase.hasAllowance : InterruptionCase → Prop
  | .treeJob n allowance _ | .checkedRowDenied n (some allowance)
  | .treeAllocator n (some allowance) _ _ => n < allowance
  | _ => True

/-- The actual diagnostic written when an attempt cannot be acknowledged.
It describes the failed storage occurrence, not a replayable accepted row. -/
noncomputable def deniedAttemptDocument (context : AttemptContext) (c : Controller) (x : Candidate)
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

/-- A ready phase may issue one complete check only at a reached checked
occurrence. No resources are reserved for later discarded occurrences.
In particular, at zero quota this is just the original ready phase. -/
abbrev InterruptedReady (providers : Providers) (live : LocalPhase → ReplayState)
    (origin fuel : Nat) : ReplayState :=
  fun c blocks job bytes s => live .ready c blocks job bytes s ∧
    (c.generation < origin + fuel →
      job + 1 < HistoryStaged.jobBound ∧
      ∃ next, LocalDelivery.TreeClock providers next s ∧ next < NoteTree.Wire.jobBound)

abbrev InterruptedChecked (providers : Providers) (live : LocalPhase → ReplayState)
    (x : Candidate) : ReplayState :=
  fun c tail job bytes s => live (.checked x) c tail job bytes s ∧ ∃ next, LocalDelivery.TreeClock providers next s

/-- Only the answer returned by the checker from this ready cut may
consume space and move the replay to the next ready cut. -/
abbrev InterruptedPrefixStorage (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (checker : Checker IO) (ready : ReplayState) (checked : Candidate → ReplayState)
    (capacity origin ordinal : Nat) : Prop :=
  ∀ c x tail job bytes s u (ok : Checked c x),
    c.generation < origin + ordinal → ready c (x :: tail) job bytes s →
    checker c x s = .ok (.ok ok) u → checked x c tail (job + 1) bytes u →
    let trace := AttemptTrace.canonical context c x (.ok ok)
    ∃ cursor, RowPrimitives spool failed capacity u bytes (attemptDocumentBytes trace) cursor ∧
      ∀ t, persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true t →
        ready (install ok) tail (job + 1) (charge bytes (attemptDocumentBytes trace)) t

/-- Unlike a quota gate, a tree-allocation refusal first issues the actual
worker job and audit reference, then encounters allocator exhaustion or a
mismatch between the two allocated identifiers. -/
def ReplayTreeStopped (providers : Providers) (job : Nat) (s : World) (cause : Failure) : Prop :=
  ∃ u v audit, advanceSequence providers s = .ok (job + 1) u ∧
    IO.mkRef ([] : List Lean.Json) u = .mk audit v ∧ TreeJobStop providers v cause

abbrev ReplayTreeExhausted (providers : Providers) (job : Nat) (s : World) : Prop :=
  ReplayTreeStopped providers job s .resource

/-- After the last legal paired identifier, sequence issuance still
succeeds. The next identifier is outside the ABI, and the actual tree
clock refuses it before a staged request can be sent. -/
theorem ReplayTreeExhausted.next {p job s u v audit}
    (last : job + 1 = NoteTree.Wire.jobBound)
    (advance : advanceSequence p s = .ok (job + 1) u)
    (allocated : IO.mkRef ([] : List Lean.Json) u = .mk audit v)
    (clock : LocalDelivery.TreeClock p (job + 1) v) :
    job < HistoryStaged.jobBound ∧ ¬ job + 1 < HistoryStaged.jobBound ∧ ReplayTreeExhausted p job s := by
  have same : NoteTree.Wire.jobBound = HistoryStaged.jobBound := rfl
  have boundary := last.trans same
  obtain ⟨w,read⟩ := clock.note
  exact ⟨by omega,by omega,u,v,audit,advance,allocated,.noteExhausted ⟨_,w,last.ge,read⟩⟩

/-- Failed final decision append, reached after the terminal attempt row
was acknowledged. The flag is still false when its append is attempted. -/
def FinalDecisionDenied (spool : Attempts) (failed : IO.Ref Bool) (row : Document) (s t : World) : Prop :=
  ∃ read attempted,
    (failed.get : IO Bool) s = .ok false read ∧
    spool.recordMandatory row read = .ok false attempted ∧
    (failed.set true : IO Unit) attempted = .ok () t

theorem FinalDecisionDenied.returned {spool failed row s t}
    (denied : FinalDecisionDenied spool failed row s t) :
    persistPublication spool failed row s = .ok false t := by
  obtain ⟨_,_,read,append,mark⟩ := denied
  simp only [persistPublication,io_bind_apply,EST.bind,read,Bool.false_eq_true,append,mark,↓reduceIte,io_pure_apply]

/-- Concrete acknowledged rows, through the final non-successful checker
result. Each extent includes the actual charged row and separator bytes. -/
inductive RefusalRows (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (check : Checker IO) (cause : Failure) : Controller → List Candidate → Nat → World → Nat → Nat → World → Prop where
  | refusal {c x tail bytes s u t}
      (gate : check c x s = .ok (.error cause) u)
      (row : persistPublication spool failed (attemptDocument context c x (.error cause)) u = .ok true t) :
      RefusalRows context spool failed check cause c (x :: tail) bytes s 0
        (charge bytes (attemptDocumentBytes (AttemptTrace.canonical context c x (.error cause)))) t
  | accepted {c x tail bytes s u v n endBytes t} {ok : Checked c x}
      (ran : check c x s = .ok (.ok ok) u)
      (row : persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true v)
      (rest : RefusalRows context spool failed check cause (install ok) tail
        (charge bytes (attemptDocumentBytes (AttemptTrace.canonical context c x (.ok ok)))) v n endBytes t) :
      RefusalRows context spool failed check cause c (x :: tail) bytes s (n + 1) endBytes t

abbrev QuotaRows (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (check : Checker IO) :=
  RefusalRows context spool failed check .attemptBudget

/-- Reached allocator-stop certificate, transported through only the
acknowledged prefix. It identifies the original input, worker issuance,
allocator failure and checker result before any spool fault. -/
inductive AllocatorStopPrefix (providers : Providers) (context : AttemptContext) (spool : Attempts)
    (failed : IO.Ref Bool) (check : Checker IO) (cause : Failure) :
    Controller → List Candidate → Nat → World → Nat → Prop where
  | stopped {c x tail job s u}
      (stop : ReplayTreeStopped providers job s cause)
      (checked : check c x s = .ok (.error cause) u) :
      AllocatorStopPrefix providers context spool failed check cause c (x :: tail) job s 0
  | accepted {c x tail job s u v n} {ok : Checked c x}
      (checked : check c x s = .ok (.ok ok) u)
      (row : persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true v)
      (rest : AllocatorStopPrefix providers context spool failed check cause (install ok) tail (job + 1) v n) :
      AllocatorStopPrefix providers context spool failed check cause c (x :: tail) job s (n + 1)

abbrev TreeStopPrefix (providers : Providers) (context : AttemptContext) (spool : Attempts)
    (failed : IO.Ref Bool) (check : Checker IO) :=
  AllocatorStopPrefix providers context spool failed check .resource

/-- Locate the refusing original occurrence and its worker issuance:
after `n` acknowledged checks, it issues `job + n + 1`. -/
theorem AllocatorStopPrefix.reached {p context spool failed check cause c blocks job s n}
    (stopped : AllocatorStopPrefix p context spool failed check cause c blocks job s n) :
    ∃ (terminal : Controller) (x : Candidate) (reached refused : World),
      blocks[n]? = some x ∧ terminal.generation = c.generation + n ∧
      ReplayTreeStopped p (job + n) reached cause ∧ check terminal x reached = .ok (.error cause) refused := by
  induction stopped with
  | stopped exhausted checked => exact ⟨_,_,_,_,rfl,rfl,exhausted,checked⟩
  | @accepted c _ _ job _ _ _ n ok _ _ _ ih =>
    obtain ⟨terminal,x,reached,refused,occurrence,clock,exhausted,checked⟩ := ih
    change terminal.generation = c.generation + 1 + n at clock
    refine ⟨terminal,x,reached,refused,occurrence,by omega,?_,checked⟩
    rwa [show job + (n + 1) = job + 1 + n by omega]

theorem TreeStopPrefix.exhausted {p context spool failed check c blocks job s n}
    (stopped : TreeStopPrefix p context spool failed check c blocks job s n) :
    ∃ (terminal : Controller) (x : Candidate) (reached refused : World),
      blocks[n]? = some x ∧ terminal.generation = c.generation + n ∧
      ReplayTreeExhausted p (job + n) reached ∧ check terminal x reached = .ok (.error .resource) refused :=
  AllocatorStopPrefix.reached stopped

/-- The private checker succeeded at the denying occurrence. Only earlier
acknowledged rows count towards public progress. -/
inductive CheckedDenialPrefix (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (check : Checker IO) : Controller → List Candidate → World → Nat → World → Prop where
  | denied {c x tail s u t} {ok : Checked c x}
      (checked : check c x s = .ok (.ok ok) u)
      (row : AttemptDenied context spool failed c x (.ok ok) u)
      (returned : persistAttempt context spool failed check c x s = .ok (.error .spool) t) :
      CheckedDenialPrefix context spool failed check c (x :: tail) s 0 t
  | accepted {c x tail s u v n t} {ok : Checked c x}
      (checked : check c x s = .ok (.ok ok) u)
      (row : persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true v)
      (rest : CheckedDenialPrefix context spool failed check (install ok) tail v n t) :
      CheckedDenialPrefix context spool failed check c (x :: tail) s (n + 1) t

theorem CheckedDenialPrefix.reached {context spool failed check c blocks s n t}
    (stopped : CheckedDenialPrefix context spool failed check c blocks s n t) :
    ∃ (terminal : Controller) (x : Candidate) (reached checked : World) (ok : Checked terminal x),
      blocks[n]? = some x ∧ terminal.generation = c.generation + n ∧
      check terminal x reached = .ok (.ok ok) checked ∧
      AttemptDenied context spool failed terminal x (.ok ok) checked ∧
      persistAttempt context spool failed check terminal x reached = .ok (.error .spool) t := by
  induction stopped with
  | denied checked row returned => exact ⟨_,_,_,_,_,rfl,rfl,checked,row,returned⟩
  | accepted _ _ _ ih =>
    obtain ⟨terminal,x,reached,checked,ok,occurrence,clock,ran,row,returned⟩ := ih
    exact ⟨terminal,x,reached,checked,ok,occurrence,by change _ = _ + 1 + _ at clock; omega,ran,row,returned⟩

/-- Services at actual reached cuts: only checked prefix rows, the first
terminal attempt, and (if it was acknowledged) the final decision. -/
structure InterruptionServices (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (capacity : Nat)
    (mode : InterruptionCase) (run : SelectionProbe.Session) (key : Ticket) (base : Path)
    (blocks : List Candidate) (bytes : Nat) (start : World) where
  localHost : 0 < mode.fuel → LocalDelivery.Host providers live
  prefixRow : 0 < mode.ordinal →
    InterruptedPrefixStorage context spool failed
      (attemptWith providers (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
        (configured providers false true))
      (InterruptedReady providers live run.book.current.generation mode.fuel)
      (InterruptedChecked providers live) capacity run.book.current.generation mode.ordinal
  treeStop : mode.atAllocator → ∀ c x tail job prior s,
    c.generation = run.book.current.generation + mode.ordinal → live .ready c (x :: tail) job prior s →
    ReplayTreeStopped providers job s mode.gateCause
  attempted : ∀ c x tail job prior s u,
    c.generation = run.book.current.generation + mode.ordinal → live .ready c (x :: tail) job prior s →
    mode.checkTerminal = false →
    attemptWith providers (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
      (configured providers false true) c x s = .ok (.error mode.gateCause) u →
    if mode.writes = .attemptDenied then AttemptDenied context spool failed c x (.error mode.gateCause) u
    else
      let trace := AttemptTrace.canonical context c x (.error mode.gateCause)
      ∃ cursor, RowPrimitives spool failed capacity u prior (attemptDocumentBytes trace) cursor
  checkedDenied : mode.checkTerminal = true → ∀ c x tail job prior s u (ok : Checked c x),
    c.generation = run.book.current.generation + mode.ordinal →
    InterruptedReady providers live run.book.current.generation mode.fuel c (x :: tail) job prior s →
    attemptWith providers (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
      (configured providers false true) c x s = .ok (.ok ok) u →
    InterruptedChecked providers live x c tail (job + 1) prior u →
    AttemptDenied context spool failed c x (.ok ok) u
  decision : mode.writes ≠ .attemptDenied → ∀ endBytes s (step : SelectionProbe.Transition),
    RefusalRows context spool failed
      (attemptWith providers (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
        (configured providers false true)) mode.gateCause ⟨base,run.book.current.generation⟩ blocks bytes start mode.ordinal endBytes s →
    TypedSelection.execute providers context spool failed run (.publish key mode.budget) start = .ok step s →
    let outcome := historicalOutcome context.invocation context.owner context.operation
    if mode.writes = .decisionDenied then
      ∀ row, selectionEvidence run.book.current (some run) context.operation outcome step = some row →
        ∃ t, FinalDecisionDenied spool failed row s t
    else
      let trace := SelectionDecisionTrace.canonical run.book.current outcome step
      ∃ cursor, RowPrimitives spool failed capacity s endBytes (fragmentBytes trace.fragments) cursor

abbrev InterruptionCase.Services (mode : InterruptionCase)
    (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (capacity : Nat)
    (run : SelectionProbe.Session) (key : Ticket) (base : Path)
    (blocks : List Candidate) (bytes : Nat) (start : World) :=
  InterruptionServices providers live context spool failed capacity mode run key base blocks bytes start

abbrev InterruptedServices (providers : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (capacity : Nat)
    (stop : PrivateInterruption) :=
  InterruptionCase.Services (.ordinary stop) providers live context spool failed capacity

abbrev InterruptionCase.Ready (mode : InterruptionCase) (providers : Providers)
    (live : LocalPhase → ReplayState) (origin : Nat) :=
  InterruptedReady providers live origin mode.fuel

private theorem suffix_join {base middle endPath : Path} {left right : List Edge}
    (first : Suffix base left middle) (rest : Suffix middle right endPath) :
    Suffix base (left ++ right) endPath := by
  induction rest with
  | here => simpa only [List.append_nil] using first
  | next _ ih => simpa only [List.append_assoc] using Suffix.next ih

/-- Use a single-issuance contract without dropping the true continuation
from the host's phase indices. -/
private def LocalDelivery.Host.withTail {p live} (host : LocalDelivery.Host p live) (tail : List Candidate) :
    LocalDelivery.Host p (fun phase c pending job bytes s => live phase c (pending ++ tail) job bytes s) where
  issue c x pending := host.issue c x (pending ++ tail)
  enter c x pending := host.enter c x (pending ++ tail)
  treeRefs c x pending := host.treeRefs c x (pending ++ tail)
  cells c x pending := host.cells c x (pending ++ tail)
  rounds c x pending := host.rounds c x (pending ++ tail)
  inspected c x pending := host.inspected c x (pending ++ tail)
  diagnostic c x ok pending := host.diagnostic c x ok (pending ++ tail)

private abbrev ReplayEdge (sdk : JoinSplitPlan.Ed25519Deployment) (p : Providers)
    (parent : State) (x : Candidate) (after : State) :=
  LocalSource.Allowed sdk parent x.source after ∧ replayReceipts p x.receipts = []

set_option maxHeartbeats 1000000 in
private theorem checked_reached {sdk p live origin fuel limit c x tail after s job bytes}
    (selected : LocalSource.StartupSelection sdk p) (host : LocalDelivery.Host p live)
    (source : ReplayEdge sdk p c.active.state x after)
    (ready : InterruptedReady p live origin fuel c (x :: tail) job bytes s)
    (reached : c.generation < origin + fuel) (room : c.generation < limit) :
    ∃ (ok : Checked c x) (t : World),
      attemptWith p limit (configured p false true) c x s = .ok (.ok ok) t ∧
      InterruptedChecked p live x c tail (job + 1) bytes t ∧ (install ok).active.state = after := by
  obtain ⟨issuance,next,clock,treeRoom⟩ := ready.2 reached
  obtain ⟨plan⟩ := source.1.localPlanFor (replay := true) selected false source.2
  let trimmed := fun phase d pending k b w => live phase d (pending ++ tail) k b w
  have initial : LocalLive (fun phase => LocalDelivery.TreeAt p trimmed phase next) bytes
      .ready c [x] job bytes s :=
    ⟨⟨ready.1,clock⟩,.inr issuance,Nat.le_refl _⟩
  obtain ⟨ok,t,ran,⟨⟨phase,advanced⟩,_,_⟩,_,state,_⟩ :=
    LocalDelivery.attempt_exact_at (p := WorkerLocalExecution.interpretations) (check := LocalDecision.check)
      (deployment := sdk) (providers := p) (equihash := false) (replay := true)
      (live := trimmed) (quota := bytes) (limit := limit) (c := c) (x := x) (tail := []) (after := after)
      (s := s) (last := job) (bytes := bytes) (next := next)
      ⟨selected.startup,selected.script,selected.challenge,selected.saplingKey,selected.sapling⟩
      ⟨rfl,rfl,rfl,rfl⟩ (LocalDelivery.Host.withTail host tail) plan initial treeRoom room
  exact ⟨ok,t,ran,⟨phase,next + 1,advanced⟩,state⟩

private theorem tree_prefix_of_allowed {sdk p parent input after}
    (selected : LocalSource.StartupSelection sdk p) (source : LocalSource.Allowed sdk parent input after) :
    ∃ scope, LocalSource.TreeJobPrefix sdk p parent input scope := by
  obtain ⟨scope,sprout,_,edge⟩ := source
  let original := edge.preparation.original
  let rows := edge.originalRows selected.phgr selected.groth16
  obtain ⟨tree,_,_⟩ := edge.toTransitionCore.trees
  refine ⟨scope,⟨edge.preparation,edge.era,sprout,edge.sproutFrontiers⟩,
    (edge.authorization selected.saplingKey).action,?_,?_⟩
  · rw [LocalOriginalRows.selectedPlan_eq selected.startup]
    exact rows.state.input original.binding.2.2.2 tree
  · apply LocalOriginalRows.schedules selected.startup original edge.era _ rows.joinSplit
    intro tx mem
    have facts := edge.preparation.transactions tx (original.binding.2.1 ▸ mem)
    exact ⟨facts.2.1,facts.2.2.1⟩

set_option maxHeartbeats 600000 in
/-- The actual replay wrapper reaches the allocator after the independently
checked proof, signature, and state inputs. It does not use a capture or
finish result, or the successful ordinary check as a premise. -/
theorem replay_tree_job_stop_at {sdk p c x scope s job limit cause}
    (selected : LocalSource.StartupSelection sdk p) (prior : LocalSource.TreeJobPrefix sdk p c.active.state x.source scope)
    (residual : replayReceipts p x.receipts = []) (room : c.generation < limit)
    (host : ReplayTreeStopped p job s cause) :
    ∃ t, attemptWith p limit (configured p false true) c x s = .ok (.error cause) t := by
  obtain ⟨_,u,_,advance,audit,stop⟩ := host
  obtain ⟨b,issued,_⟩ := backend_issue_at advance audit
  have opened : Returned (backend p) b := ⟨s,u,issued⟩
  have laws := (issuedLocalDigests (p := WorkerLocalExecution.interpretations)
    selected.startup.localHash rfl rfl opened).configured p false true
  have prepared := prepare_at_local (p := WorkerLocalExecution.interpretations) (b := configured p false true b)
    (s := u) (c := c) (x := x.source) prior.reached.preparation.prepare prior.reached.preparation.rawSize laws
  have era := prior.reached.eraCheck selected
  obtain ⟨_,sprouted⟩ := prior.reached.sproutCheck
  obtain ⟨_,authorized⟩ := LocalSource.action_at selected prior.reached prior.action
  obtain ⟨schedule⟩ := prior.schedule
  have enabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
  have configuredAt : p.config.isNone = false := by simp [selected.startup.selected]
  obtain ⟨t,refused⟩ := configured_tree_stop opened configuredAt enabled era
    (LocalState.Plan.produce_complete prior.state) (proofRows_from_source schedule.proofSchedule)
    schedule.signatureSchedule.complete stop
  have replayed : ((configured p false true b).authorize scope x.receipts).run u = .ok (.error cause) t := by
    rw [configuredCall]
    change ((configured p false false b).authorize scope (replayReceipts p x.receipts)).run u = _
    rw [residual]
    exact refused
  have checked := selected_authorizer_refusal_at (x := x) selected.startup.action selected.startup.sprout
    prepared sprouted authorized replayed
  exact ⟨t,local_refusal_at room (selected_era_from_preparation prior.reached.preparation.prepare era) issued (.inl checked)⟩

theorem replay_tree_job_exhausted_at {sdk p c x scope s job limit}
    (selected : LocalSource.StartupSelection sdk p) (prior : LocalSource.TreeJobPrefix sdk p c.active.state x.source scope)
    (residual : replayReceipts p x.receipts = []) (room : c.generation < limit)
    (host : ReplayTreeExhausted p job s) :
    ∃ t, attemptWith p limit (configured p false true) c x s = .ok (.error .resource) t :=
  replay_tree_job_stop_at selected prior residual room host

/-- Exercise the next issuance symbolically after the last legal worker
identifier. The replay still reaches the tree refusal even though this
issuance itself is out of range for successful staging. -/
theorem replay_next_tree_job_exhausted_at {sdk p c x scope s u v job audit limit}
    (selected : LocalSource.StartupSelection sdk p) (prior : LocalSource.TreeJobPrefix sdk p c.active.state x.source scope)
    (residual : replayReceipts p x.receipts = []) (room : c.generation < limit)
    (last : job + 1 = NoteTree.Wire.jobBound)
    (advance : advanceSequence p s = .ok (job + 1) u)
    (allocated : IO.mkRef ([] : List Lean.Json) u = .mk audit v)
    (clock : LocalDelivery.TreeClock p (job + 1) v) :
    ¬ job + 1 < HistoryStaged.jobBound ∧
      ∃ t, attemptWith p limit (configured p false true) c x s = .ok (.error .resource) t := by
  obtain ⟨_,outOfRange,stop⟩ := ReplayTreeExhausted.next last advance allocated clock
  exact ⟨outOfRange,replay_tree_job_exhausted_at selected prior residual room stop⟩

private def TerminalFootprint (p : Providers) (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (checker : Checker IO) (mode : InterruptionCase) (c : Controller) (blocks : List Candidate)
    (job bytes : Nat) (s t : World) (remaining : Nat) : Prop :=
  (mode.writes ≠ .attemptDenied →
    ∃ endBytes, RefusalRows context spool failed checker mode.gateCause c blocks bytes s remaining endBytes t) ∧
  (mode.writes = .attemptDenied → ∃ u, (failed.get : IO Bool) t = .ok true u) ∧
  (mode.atAllocator → AllocatorStopPrefix p context spool failed checker mode.gateCause c blocks job s remaining) ∧
  (mode.checkTerminal = true → CheckedDenialPrefix context spool failed checker c blocks s remaining t)

private theorem checked_stop (mode : InterruptionCase) (h : mode.checkTerminal = true) :
    mode.writes = .attemptDenied ∧ mode.gateCause = .spool := by
  cases mode with
  | ordinary stop =>
    cases stop
    · cases h
    · exact ⟨rfl,rfl⟩
  | checkedRowDenied _ _ => exact ⟨rfl,rfl⟩
  | quotaRowDenied _ | quotaDecisionDenied _ | treeJob _ _ _ | treeAllocator _ _ _ _ => cases h

private theorem gate_range {mode : InterruptionCase} (h : mode.checkTerminal = false) :
    mode.gateCause = .attemptBudget ∨ mode.atAllocator := by
  cases mode with
  | ordinary stop =>
    cases stop
    · exact .inl rfl
    · cases h
  | quotaRowDenied _ | quotaDecisionDenied _ => exact .inl rfl
  | treeJob _ _ _ => exact .inr (.inl rfl)
  | treeAllocator _ _ stop _ =>
    cases stop
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  | checkedRowDenied _ _ => cases h

private theorem interrupted_terminal {sdk p live context spool failed capacity mode run key base blocks bytes start}
    (selected : LocalSource.StartupSelection sdk p)
    (services : mode.Services p live context spool failed capacity run key base blocks bytes start)
    {c x tail after job prior s}
    (source : ReplayEdge sdk p c.active.state x after)
    (reached : c.generation = run.book.current.generation + mode.ordinal)
    (bound : mode.limitAt c.generation 0 (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget))
    (ready : mode.Ready p live run.book.current.generation c (x :: tail) job prior s) :
    let checker := attemptWith p (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
      (configured p false true)
    ∃ t, persistAttempt context spool failed checker c x s = .ok (.error mode.cause) t ∧
      TerminalFootprint p context spool failed checker mode c (x :: tail) job prior s t 0 := by
  dsimp only
  let limit := run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget
  let checker := attemptWith p limit (configured p false true)
  cases terminal : mode.checkTerminal with
  | true =>
    obtain ⟨denied,cause⟩ := checked_stop mode terminal
    have positive : 0 < mode.fuel := by simp [InterruptionCase.fuel, terminal]
    have room : c.generation < limit := by
      simpa [InterruptionCase.limitAt,cause] using bound
    have funded : c.generation < run.book.current.generation + mode.fuel := by
      rw [reached,InterruptionCase.fuel,terminal]; simp
    obtain ⟨ok,u,ran,phase,_⟩ := checked_reached selected (services.localHost positive) source ready funded room
    have deniedRow := services.checkedDenied terminal c x tail job prior s u ok reached ready ran phase
    obtain ⟨t,v,refused,flag⟩ := denied_return ran deniedRow
    refine ⟨t,?_,fun h => (h denied).elim,fun _ => ⟨v,flag⟩,?_,fun _ => .denied ran deniedRow refused⟩
    · simpa only [InterruptionCase.cause,denied,↓reduceIte] using refused
    · simp [InterruptionCase.atAllocator,cause]
  | false =>
    have actual :
        ∃ u, checker c x s = .ok (.error mode.gateCause) u ∧
          (mode.atAllocator → AllocatorStopPrefix p context spool failed checker mode.gateCause c (x :: tail) job s 0) := by
      rcases gate_range terminal with quota | allocator
      · have atLimit : c.generation = limit := by simpa [InterruptionCase.limitAt,quota] using bound
        refine ⟨s,?_,?_⟩
        · simp only [checker,quota,← atLimit,attemptWith_budget_zero]
          rfl
        · simp [InterruptionCase.atAllocator,quota]
      · have room : c.generation < limit := by
          rcases allocator with resource | provider
          · simpa [InterruptionCase.limitAt,resource] using bound
          · simpa [InterruptionCase.limitAt,provider] using bound
        have stopped := services.treeStop allocator c x tail job prior s reached ready.1
        obtain ⟨scope,priorSource⟩ := tree_prefix_of_allowed selected source.1
        obtain ⟨u,ran⟩ := replay_tree_job_stop_at selected priorSource source.2 room stopped
        exact ⟨u,ran,fun _ => .stopped stopped ran⟩
    obtain ⟨u,ran,tree⟩ := actual
    have storage := services.attempted c x tail job prior s u reached ready.1 terminal ran
    by_cases deny : mode.writes = .attemptDenied
    · simp only [deny,↓reduceIte] at storage
      obtain ⟨t,v,refused,flag⟩ := denied_return ran storage
      refine ⟨t,?_,fun h => (h deny).elim,fun _ => ⟨v,flag⟩,tree,fun h => by rw [terminal] at h; cases h⟩
      simpa only [InterruptionCase.cause,deny,↓reduceIte] using refused
    · simp only [deny,↓reduceIte] at storage
      obtain ⟨_,space⟩ := storage
      obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append
        (trace := AttemptTrace.canonical context c x (.error mode.gateCause)) w)
      refine ⟨t,?_,fun _ => ⟨_,.refusal ran record⟩,fun h => (deny h).elim,tree,fun h => by rw [terminal] at h; cases h⟩
      simpa only [InterruptionCase.cause,deny,↓reduceIte] using persistAttempt_at ran record

private theorem rebuild_interrupted {p ready checked source checker limit c blocks final s job bytes context spool failed}
    {mode : InterruptionCase} {remaining progress : Nat}
    (route : Itinerary source c.active.state blocks final)
    (delivery : ∀ c x tail after s job bytes, source c.active.state x after →
      ready c (x :: tail) job bytes s → origin ≤ c.generation →
      c.generation < origin + mode.fuel → c.generation < limit →
      ∃ (ok : Checked c x) (u : World), checker c x s = .ok (.ok ok) u ∧
        checked x c tail (job + 1) bytes u ∧ (install ok).active.state = after)
    (prefixRows : 0 < mode.ordinal → InterruptedPrefixStorage context spool failed checker ready checked capacity origin mode.ordinal)
    (terminal : ∀ c x tail after s job bytes, source c.active.state x after →
      c.generation = origin + mode.ordinal → mode.limitAt c.generation 0 limit →
      ready c (x :: tail) job bytes s →
      ∃ t, persistAttempt context spool failed checker c x s = .ok (.error mode.cause) t ∧
        TerminalFootprint p context spool failed checker mode c (x :: tail) job bytes s t 0)
    (initial : ready c blocks job bytes s)
    (clock : c.generation = origin + progress)
    (index : progress + remaining = mode.ordinal) (entered : remaining < blocks.length)
    (boundary : mode.limitAt c.generation remaining limit) :
    At (rebuildM (persistAttempt context spool failed checker) c progress blocks) s
      (fun result t => result = .error ⟨mode.cause,mode.ordinal,c.generation + remaining⟩ ∧
        (∃ next edges, Suffix c.active edges next ∧ edges.map Edge.source = (blocks.take remaining).map Candidate.source) ∧
        TerminalFootprint p context spool failed checker mode c blocks job bytes s t remaining) := by
  generalize parent : c.active.state = before at route
  induction route generalizing c s job bytes remaining progress with
  | here => simp at entered
  | @next before x after tail final permitted rest ih =>
    rw [rebuildM]
    cases remaining with
    | zero =>
      have ordinal : progress = mode.ordinal := by omega
      obtain ⟨t,refused,storage⟩ := terminal c x tail after s job bytes (parent.symm ▸ permitted)
        (by omega) boundary initial
      apply bind_at refused
      exact At.pure ⟨by simp [ordinal],⟨c.active,[],.here,rfl⟩,storage⟩
    | succ k =>
      have room : c.generation < limit := by
        unfold InterruptionCase.limitAt at boundary
        split at boundary <;> omega
      have funded : c.generation < origin + mode.fuel := by
        unfold InterruptionCase.fuel
        omega
      obtain ⟨ok,u,actual,phase,child⟩ := delivery c x tail after s job bytes
        (parent.symm ▸ permitted) initial (by omega) funded room
      let trace := AttemptTrace.canonical context c x (.ok ok)
      obtain ⟨_,space,next⟩ := prefixRows (by omega) c x tail job bytes s u ok (by omega) initial actual phase
      obtain ⟨t,record⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
      apply bind_at (persistAttempt_at actual record)
      have later := ih (next t record) (s := t) (progress := progress + 1) (remaining := k)
        (by change c.generation + 1 = _; omega)
        (by omega) (by simp only [List.length_cons] at entered; omega) (by
          change mode.limitAt (c.generation + 1) k limit
          simpa only [InterruptionCase.limitAt, Nat.add_assoc, Nat.add_comm 1 k] using boundary) child
      refine later.weaken ?_
      rintro result u ⟨stopped,⟨next,edges,suffix,originals⟩,rows,flag,tree,checkedDenial⟩
      have one : Suffix c.active [recorded ok] (install ok).active := Suffix.next Suffix.here
      refine ⟨?_,⟨next,recorded ok :: edges,by simpa using suffix_join one suffix,?_⟩,
        fun acknowledged => ?_,flag,fun stop => .accepted actual record (tree stop),
        fun checked => .accepted actual record (checkedDenial checked)⟩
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
  ⟨{book with current := ⟨book.current.active,book.current.generation + mode.ordinal + 1⟩},
    .blocked,mode.ordinal,some mode.cause⟩

/-- Evidence after an acknowledged terminal attempt, before the final
decision is either saved or separately denied. -/
def AcknowledgedInterruption (p : Providers) (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (run : SelectionProbe.Session) (tip : Tip) (mode : InterruptionCase)
    (base : Path) (bytes : Nat) (start finish : World) : Prop :=
  mode.writes ≠ .attemptDenied → ∃ endBytes reached,
    let key := ticket run.book tip
    let step := publishTransition key (mode.result run.book)
    let outcome := historicalOutcome context.invocation context.owner context.operation
    RefusalRows context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget)
        (configured p false true)) mode.gateCause
      ⟨base,run.book.current.generation⟩ (replacement run.book tip) bytes start mode.ordinal endBytes reached ∧
    TypedSelection.execute p context spool failed run (.publish key mode.budget) start = .ok step reached ∧
    (mode.writes = .decisionDenied → ∃ row,
      selectionEvidence run.book.current (some run) context.operation outcome step = some row ∧
      FinalDecisionDenied spool failed row reached finish) ∧
    (mode.writes = .sealed → ∃ row,
      selectionEvidence run.book.current (some run) context.operation outcome step = some row ∧
      persistPublication spool failed row reached = .ok true finish)

/-- The concrete reached checker and two mandatory-write positions. In the
late-denial case this certifies both the acknowledged terminal attempt and
the separately issued, denied decision. -/
structure InterruptionExecution (p : Providers) (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (run : SelectionProbe.Session) (tip : Tip) (mode : InterruptionCase)
    (base : Path) (job bytes : Nat) (start finish : World) : Prop where
  sealed : TypedSelection.runSealed p context spool failed run (.publish (ticket run.book tip) mode.budget) start =
    .ok (publishTransition (ticket run.book tip) (mode.result run.book),mode.saved) finish
  allocator : mode.atAllocator →
    AllocatorStopPrefix p context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.publishAllowance run.book (ticket run.book tip) mode.budget)
        (configured p false true)) mode.gateCause
      ⟨base,run.book.current.generation⟩ (replacement run.book tip) job start mode.ordinal
  acknowledged : AcknowledgedInterruption p context spool failed run tip mode base bytes start finish
  decisionSkipped : mode.writes = .attemptDenied → ∃ reached,
    TypedSelection.execute p context spool failed run (.publish (ticket run.book tip) mode.budget) start =
      .ok (publishTransition (ticket run.book tip) (mode.result run.book)) reached ∧
    (failed.get : IO Bool) reached = .ok true finish
  checkedRowDenied : mode.checkTerminal = true → ∃ reached,
    TypedSelection.execute p context spool failed run (.publish (ticket run.book tip) mode.budget) start =
      .ok (publishTransition (ticket run.book tip) (mode.result run.book)) reached ∧
    CheckedDenialPrefix context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.publishAllowance run.book (ticket run.book tip) mode.budget)
        (configured p false true))
      ⟨base,run.book.current.generation⟩ (replacement run.book tip) start mode.ordinal reached

theorem InterruptionExecution.tree {p context spool failed run tip mode base job bytes start finish}
    (execution : InterruptionExecution p context spool failed run tip mode base job bytes start finish)
    (resource : mode.gateCause = .resource) :
    TreeStopPrefix p context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.publishAllowance run.book (ticket run.book tip) mode.budget)
        (configured p false true))
      ⟨base,run.book.current.generation⟩ (replacement run.book tip) job start mode.ordinal := by
  simpa only [resource] using execution.allocator (.inl resource)

private theorem sealDeniedAttempt {spool failed} {execute : IO α} {evidence : α → Option Document}
    {step row s t u}
    (ran : execute s = .ok step t) (need : evidence step = some row)
    (flag : (failed.get : IO Bool) t = .ok true u) :
    sealSelected spool failed execute evidence s = .ok (step,false) u := by
  simp only [sealSelected,persistPublication,io_bind_apply,EST.bind,ran,need,flag,↓reduceIte,io_pure_apply]

set_option maxHeartbeats 1000000 in
/-- Follow the retained original itinerary only up to the reached stop,
then seal (or deny) exactly the reached mandatory writes. -/
theorem run_reached_interruption {sdk providers root run tip start context spool failed live job bytes capacity}
    {mode : InterruptionCase}
    (selected : LocalSource.StartupSelection sdk providers)
    (history : RetainedSource sdk providers root run.book)
    (chosen : nominate run.book = .ok tip)
    (unique : ∀ a ∈ run.book.tips, a.rank = tip.rank → a = tip)
    (short : mode.ordinal < (replacement run.book tip).length)
    (allowed : mode.hasAllowance)
    (initial : let quote := retainedMeasurement context false selected history chosen
      mode.Ready providers live run.book.current.generation ⟨quote.base,run.book.current.generation⟩
        (replacement run.book tip) job bytes start)
    (services : let quote := retainedMeasurement context false selected history chosen
      mode.Services providers live context spool failed capacity run (ticket run.book tip)
        quote.base (replacement run.book tip) bytes start) :
    let key := ticket run.book tip
    At (TypedSelection.runSealed providers context spool failed run (.publish key mode.budget)) start
      (fun sealed t => sealed = (publishTransition key (mode.result run.book), mode.saved) ∧
        InterruptedPrefix run.book tip mode.ordinal ∧
        ∃ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base ∧
          InterruptionExecution providers context spool failed run tip mode base job bytes start t) := by
  let quote := retainedMeasurement context false selected history chosen
  let key := ticket run.book tip
  let limit := run.book.current.generation + SelectionProbe.publishAllowance run.book key mode.budget
  let checker := attemptWith providers limit (configured providers false true)
  let wrapped := persistAttempt context spool failed checker
  let origin := run.book.current.generation
  let ready := mode.Ready providers live origin
  let checked := InterruptedChecked providers live
  have delivery : ∀ c x tail after s job bytes, ReplayEdge sdk providers c.active.state x after →
      ready c (x :: tail) job bytes s → origin ≤ c.generation →
      c.generation < origin + mode.fuel → c.generation < limit →
      ∃ (ok : Checked c x) (u : World), checker c x s = .ok (.ok ok) u ∧
        checked x c tail (job + 1) bytes u ∧ (install ok).active.state = after := by
    intro c x tail after s job bytes permitted entered before reached room
    have work : 0 < mode.fuel := by omega
    exact checked_reached selected (services.localHost work) permitted entered reached room
  have prefixRows : 0 < mode.ordinal → InterruptedPrefixStorage context spool failed
      checker ready checked capacity origin mode.ordinal := services.prefixRow
  have allowance : mode.limitAt origin mode.ordinal limit := by
    cases mode with
    | ordinary stop =>
      cases stop with
      | quota _ => rfl
      | spool n =>
        change origin + n < origin + SelectionProbe.publishAllowance run.book key none
        rw [publishAllowance_default unique chosen]
        exact Nat.add_lt_add_left short _
    | quotaRowDenied _ | quotaDecisionDenied _ => rfl
    | treeJob n a _ =>
      change origin + n < origin + a
      exact Nat.add_lt_add_left allowed _
    | checkedRowDenied n a =>
      cases a with
      | none =>
        change origin + n < origin + SelectionProbe.publishAllowance run.book key none
        rw [publishAllowance_default unique chosen]
        exact Nat.add_lt_add_left short _
      | some a => exact Nat.add_lt_add_left allowed _
    | treeAllocator n a stop writes =>
      have room : origin + n < origin + SelectionProbe.publishAllowance run.book key a := by
        cases a with
        | none =>
          rw [publishAllowance_default unique chosen]
          exact Nat.add_lt_add_left short _
        | some a => exact Nat.add_lt_add_left allowed _
      cases stop <;> exact room
  obtain ⟨_,u,rebuilt,equal,⟨next,edges,journal,originals⟩,rows,flag,tree,checkedDenial⟩ :=
    rebuild_interrupted (progress := 0) quote.route delivery prefixRows
      (fun _ _ _ _ _ _ _ => interrupted_terminal selected services) initial rfl (Nat.zero_add _)
      short allowance
  rw [equal] at rebuilt
  let branchStop : Stop := ⟨mode.cause,mode.ordinal,origin + mode.ordinal⟩
  let raw := settle run.book.current (replacement run.book tip).length (.error branchStop)
  have reached : rebuildM wrapped ⟨quote.base,run.book.current.generation⟩ 0
      (replacement run.book tip) start = .ok (.error branchStop) u := rebuilt
  have cut : switchM wrapped run.book.current (handles run.book tip) (replacement run.book tip) start = .ok raw u := by
    simp only [switchM, quote.restored, io_bind_apply, EST.bind, reached, io_pure_apply, raw]
  have status : classify mode.cause = .blocked := by
    unfold InterruptionCase.cause
    split
    · rfl
    · cases mode with
      | ordinary stop => cases stop <;> rfl
      | quotaRowDenied _ | quotaDecisionDenied _ | treeJob _ _ _ | checkedRowDenied _ _ => rfl
      | treeAllocator _ _ stop _ => cases stop <;> rfl
  have generations : (mode.result run.book).book.current.generation = origin + mode.ordinal + 1 := rfl
  have exactResult : finish run.book tip raw = mode.result run.book := by
    simp only [finish,raw,settle,branchStop,status,InterruptionCase.result,origin]
  let step := publishTransition key (mode.result run.book)
  have ran : chooseRetained providers (configured providers false false) (persistAttempt context spool failed)
      limit run.book key start = .ok (mode.result run.book) u := by
    change publishM wrapped run.book key start = _
    simp only [publishM,chosen,key,↓reduceIte,io_bind_apply,EST.bind,cut,io_pure_apply,exactResult]
  have executed : TypedSelection.execute providers context spool failed run (.publish key mode.budget) start = .ok step u := by
    rw [TypedSelection.execute_publish]
    change (chooseRetained providers (configured providers false false) (persistAttempt context spool failed)
      limit run.book key >>= fun answer => pure (publishTransition key answer)) start = _
    simp only [io_bind_apply,EST.bind,ran,io_pure_apply,step]
  have retired : origin < (mode.result run.book).book.current.generation := by rw [generations]; omega
  obtain ⟨row,required⟩ := WorkerSelected.selectedEvidence_some (run := run) (key := key) (result := mode.result run.book)
    (op := context.operation) (outcome := historicalOutcome context.invocation context.owner context.operation) retired
  have need : selectionEvidence run.book.current (some run) context.operation
      (historicalOutcome context.invocation context.owner context.operation) step = some row := required
  have historyPrefix : InterruptedPrefix run.book tip mode.ordinal :=
    ⟨quote.base,next,edges,quote.restored,journal,originals⟩
  have complete (t : World) (sealed : TypedSelection.runSealed providers context spool failed run
      (.publish key mode.budget) start = .ok (step,mode.saved) t)
      (acknowledged : AcknowledgedInterruption providers context spool failed run tip mode quote.base bytes start t)
      (skipped : mode.writes = .attemptDenied → (failed.get : IO Bool) u = .ok true t) :
      At (TypedSelection.runSealed providers context spool failed run (.publish key mode.budget)) start
        (fun sealed t => sealed = (step,mode.saved) ∧ InterruptedPrefix run.book tip mode.ordinal ∧
          ∃ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base ∧
            InterruptionExecution providers context spool failed run tip mode base job bytes start t) := by
    exact ⟨_,t,sealed,rfl,historyPrefix,quote.base,quote.restored,
      ⟨sealed,tree,acknowledged,fun h => ⟨u,executed,skipped h⟩,fun h => ⟨u,executed,checkedDenial h⟩⟩⟩
  by_cases denyAttempt : mode.writes = .attemptDenied
  · obtain ⟨t,marked⟩ := flag denyAttempt
    have sealed := sealDeniedAttempt (spool := spool) executed need marked
    apply complete t
    · simpa [TypedSelection.runSealed,InterruptionCase.saved,denyAttempt] using sealed
    · exact fun h => (h denyAttempt).elim
    · exact fun _ => marked
  · obtain ⟨endBytes,extent⟩ := rows denyAttempt
    have decision := services.decision denyAttempt endBytes u step extent executed
    by_cases denyDecision : mode.writes = .decisionDenied
    · simp only [denyDecision,↓reduceIte] at decision
      obtain ⟨t,denied⟩ := decision row need
      have sealed : TypedSelection.runSealed providers context spool failed run (.publish key mode.budget) start =
          .ok (step,false) t := by
        simp only [TypedSelection.runSealed,sealSelected,io_bind_apply,EST.bind,executed,need,denied.returned,io_pure_apply]
      apply complete t
      · simpa [InterruptionCase.saved,denyDecision] using sealed
      · refine fun _ => ⟨endBytes,u,extent,executed,fun _ => ⟨row,need,denied⟩,?_⟩
        intro h
        rw [denyDecision] at h
        cases h
      · exact fun h => (denyAttempt h).elim
    · simp only [denyDecision,↓reduceIte] at decision
      obtain ⟨_,space⟩ := decision
      obtain ⟨t,record⟩ := space.record (fun w _ => selectionEvidence_append need w)
      have sealed := sealSelected_at executed need record
      have save : mode.saved = true := by
        unfold InterruptionCase.saved
        cases binding : mode.writes <;> simp_all
      apply complete t
      · simpa only [TypedSelection.runSealed,save] using sealed
      · exact fun _ => ⟨endBytes,u,extent,executed,fun h => (denyDecision h).elim,fun _ => ⟨row,need,record⟩⟩
      · exact fun h => (denyAttempt h).elim

/-- The spool primitives for `some 1` on exactly two original blocks.
Only the returned first result is serialized. The other attempt row is
the quota refusal, and the final row is its uncommitted decision. -/
def TwoBlockQuotaRows (p : Providers) (live : LocalPhase → ReplayState)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (run : SelectionProbe.Session)
    (key : Ticket) (c : Controller) (x y : Candidate) (job : Nat) (s : World) : Prop :=
  ∀ (ok : Checked c x) u,
    attemptWith p (run.book.current.generation + 1) (configured p false true) c x s = .ok (.ok ok) u →
    let first := AttemptTrace.canonical context c x (.ok ok)
    let firstBytes := charge 0 (attemptDocumentBytes first)
    let quota := AttemptTrace.canonical context (install ok) y (.error .attemptBudget)
    let quotaBytes := charge firstBytes (attemptDocumentBytes quota)
    let step := publishTransition key ((InterruptionCase.ordinary (.quota 1)).result run.book)
    let decision := SelectionDecisionTrace.canonical run.book.current
      (historicalOutcome context.invocation context.owner context.operation) step
    (∃ cursor, RowHost spool failed u 0 (attemptDocumentBytes first) cursor) ∧
    ∀ t, persistPublication spool failed (attemptDocument context c x (.ok ok)) u = .ok true t →
      live .ready (install ok) [y] (job + 1) firstBytes t ∧
      (∃ cursor, RowHost spool failed t firstBytes (attemptDocumentBytes quota) cursor) ∧
      ∀ v, persistPublication spool failed (attemptDocument context (install ok) y (.error .attemptBudget)) t = .ok true v →
        ∃ cursor, RowHost spool failed v quotaBytes (fragmentBytes decision.fragments) cursor

private inductive TwoBlockQuotaCut {c : Controller} {x : Candidate}
    (y : Candidate) (job : Nat) (s : World) (ok : Checked c x) (nextBytes : Nat) (t : World) :
    Controller → List Candidate → Nat → Nat → World → Prop where
  | start : TwoBlockQuotaCut y job s ok nextBytes t c [x,y] job 0 s
  | acknowledged : TwoBlockQuotaCut y job s ok nextBytes t (install ok) [y] (job + 1) nextBytes t

private theorem two_block_quota_execute {p context spool failed run tip base x y s u t v}
    {ok : Checked ⟨base,run.book.current.generation⟩ x}
    (chosen : nominate run.book = .ok tip)
    (rewound : rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base)
    (two : replacement run.book tip = [x,y])
    (ran : attemptWith p (run.book.current.generation + 1) (configured p false true)
      ⟨base,run.book.current.generation⟩ x s = .ok (.ok ok) u)
    (first : persistPublication spool failed
      (attemptDocument context ⟨base,run.book.current.generation⟩ x (.ok ok)) u = .ok true t)
    (quota : persistPublication spool failed (attemptDocument context (install ok) y (.error .attemptBudget)) t =
      .ok true v) :
    TypedSelection.execute p context spool failed run (.publish (ticket run.book tip) (some 1)) s =
      .ok (publishTransition (ticket run.book tip) ((InterruptionCase.ordinary (.quota 1)).result run.book)) v := by
  let limit := run.book.current.generation + 1
  let checker := attemptWith p limit (configured p false true)
  have atLimit : (install ok).generation = limit := rfl
  have stop : checker (install ok) y t = .ok (.error .attemptBudget) t := by
    simp only [checker, ← atLimit, attemptWith_budget_zero]
    rfl
  have rebuilt : rebuildM (persistAttempt context spool failed checker) ⟨base,run.book.current.generation⟩
      0 [x,y] s = .ok (.error ⟨.attemptBudget,1,limit⟩) v := by
    have ranFirst := persistAttempt_at ran first
    change persistAttempt context spool failed checker _ _ s = _ at ranFirst
    simp only [rebuildM,io_bind_apply,EST.bind,ranFirst,persistAttempt_at stop quota,Nat.zero_add,atLimit,io_pure_apply]
  rw [TypedSelection.execute_publish]
  change ((publishM (persistAttempt context spool failed checker) run.book (ticket run.book tip)) >>= _) s = _
  simp only [publishM,chosen,↓reduceIte,switchM,rewound,two,io_bind_apply,EST.bind,rebuilt,io_pure_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- Construct the generic interruption services for the two-block quota
control. The capacity is exactly the three reached charges, independent of
the discarded second block's possible successful serialization. -/
theorem two_block_quota_services {sdk p root run tip context spool failed live x y job s}
    (selected : LocalSource.StartupSelection sdk p) (history : RetainedSource sdk p root run.book)
    (chosen : nominate run.book = .ok tip) (two : replacement run.book tip = [x,y])
    (worker : LocalDelivery.Host p live)
    (first : let quote := retainedMeasurement context false selected history chosen
      (InterruptionCase.ordinary (.quota 1)).Ready p live run.book.current.generation
        ⟨quote.base,run.book.current.generation⟩ [x,y] job 0 s)
    (rows : let quote := retainedMeasurement context false selected history chosen
      TwoBlockQuotaRows p live context spool failed run (ticket run.book tip)
        ⟨quote.base,run.book.current.generation⟩ x y job s) :
    let quote := retainedMeasurement context false selected history chosen
    ∃ (cuts : LocalPhase → ReplayState) (capacity : Nat)
      (_ : (InterruptionCase.ordinary (.quota 1)).Services p cuts context spool failed capacity run
        (ticket run.book tip) quote.base (replacement run.book tip) 0 s),
      (InterruptionCase.ordinary (.quota 1)).Ready p cuts run.book.current.generation
        ⟨quote.base,run.book.current.generation⟩ (replacement run.book tip) job 0 s := by
  dsimp only
  let quote := retainedMeasurement context false selected history chosen
  let origin := run.book.current.generation
  let c : Controller := ⟨quote.base,origin⟩
  let mode := InterruptionCase.ordinary (.quota 1)
  let checker := attemptWith p (origin + 1) (configured p false true)
  have route : Itinerary (ReplayEdge sdk p) c.active.state [x,y] tip.path.state := two ▸ quote.route
  obtain ⟨after,permitted⟩ : ∃ after, ReplayEdge sdk p c.active.state x after := by
    cases route with
    | next source _ => exact ⟨_,source⟩
  obtain ⟨ok,u,ran,_,_⟩ := checked_reached selected worker permitted first (Nat.lt_succ_self origin) (Nat.lt_succ_self origin)
  let firstTrace := AttemptTrace.canonical context c x (.ok ok)
  let firstBytes := charge 0 (attemptDocumentBytes firstTrace)
  let quotaTrace := AttemptTrace.canonical context (install ok) y (.error .attemptBudget)
  let quotaBytes := charge firstBytes (attemptDocumentBytes quotaTrace)
  let step := publishTransition (ticket run.book tip) (mode.result run.book)
  let decisionTrace := SelectionDecisionTrace.canonical run.book.current
    (historicalOutcome context.invocation context.owner context.operation) step
  let capacity := charge quotaBytes (fragmentBytes decisionTrace.fragments)
  have quotaFits : quotaBytes ≤ capacity := Nat.le_add_right _ _
  have firstFits : firstBytes ≤ capacity := (Nat.le_add_right firstBytes _).trans quotaFits
  obtain ⟨⟨firstCursor,firstHost⟩,atQuota⟩ := rows ok u ran
  have firstSpace : RowPrimitives spool failed capacity u 0 (attemptDocumentBytes firstTrace) firstCursor :=
    ⟨firstFits,firstHost⟩
  obtain ⟨t,ack⟩ := firstSpace.record (fun w _ => attemptDocument_append (trace := firstTrace) w)
  obtain ⟨second,⟨quotaCursor,quotaHost⟩,atDecision⟩ := atQuota t ack
  have quotaSpace : RowPrimitives spool failed capacity t firstBytes (attemptDocumentBytes quotaTrace) quotaCursor :=
    ⟨quotaFits,quotaHost⟩
  obtain ⟨v,quotaAck⟩ := quotaSpace.record (fun w _ => attemptDocument_append (trace := quotaTrace) w)
  obtain ⟨decisionCursor,decisionHost⟩ := atDecision v quotaAck
  have decisionSpace : RowPrimitives spool failed capacity v quotaBytes (fragmentBytes decisionTrace.fragments) decisionCursor :=
    ⟨Nat.le_refl _,decisionHost⟩
  have executed := two_block_quota_execute chosen quote.restored two ran ack quotaAck
  let cuts : LocalPhase → ReplayState
    | .ready => fun before blocks k bytes w =>
        live .ready before blocks k bytes w ∧ TwoBlockQuotaCut y job s ok firstBytes t before blocks k bytes w
    | phase => live phase
  let localWorker : LocalDelivery.Host p cuts := {
    issue := fun before input pending k bytes next w ready room =>
      worker.issue before input pending k bytes next w ⟨ready.1.1,ready.2⟩ room
    enter := worker.enter
    treeRefs := worker.treeRefs
    cells := worker.cells
    rounds := worker.rounds
    inspected := worker.inspected
    diagnostic := worker.diagnostic }
  refine ⟨cuts,capacity,?_,?_⟩
  · have services : mode.Services p cuts context spool failed capacity run (ticket run.book tip)
        quote.base (replacement run.book tip) 0 s := by
      have noAllocator : ¬ mode.atAllocator := by
        rintro (eq | eq) <;> cases eq
      have noTerminal : mode.checkTerminal ≠ true := by decide
      refine ⟨fun _ => localWorker,?_,fun h => (noAllocator h).elim,
        ?_,fun h => (noTerminal h).elim,?_⟩
      · intro _ before input pending k bytes w reached actual early ready returned _
        have cut := ready.1.2
        cases cut with
        | start =>
          obtain ⟨answerEq,worldEq⟩ := EST.Out.ok.inj (returned.symm.trans ran)
          cases Except.ok.inj answerEq
          subst reached
          refine ⟨firstCursor,firstSpace,?_⟩
          intro next saved
          have eq := (EST.Out.ok.inj (saved.symm.trans ack)).2
          subst next
          exact ⟨⟨second,.acknowledged⟩,fun h => (Nat.lt_irrefl _ h).elim⟩
        | acknowledged => exact (Nat.lt_irrefl _ early).elim
      · intro before input pending k bytes w reached clock ready _ returned
        have cut := ready.2
        cases cut with
        | start => exact (Nat.ne_of_lt (Nat.lt_succ_self _) clock).elim
        | acknowledged =>
          have gate : checker (install ok) y t = .ok (.error .attemptBudget) t := by
            simp only [checker, ← show (install ok).generation = origin + 1 from rfl, attemptWith_budget_zero]
            rfl
          have eq := (EST.Out.ok.inj (returned.symm.trans gate)).2
          subst reached
          exact ⟨quotaCursor,quotaSpace⟩
      · intro _ endBytes reached actual extent ranStep
        obtain ⟨stepEq,worldEq⟩ := EST.Out.ok.inj (ranStep.symm.trans executed)
        subst actual
        subst reached
        have charged : endBytes = quotaBytes := by
          rw [two] at extent
          cases extent with
          | accepted checked saved rest =>
            obtain ⟨answerEq,worldEq⟩ := EST.Out.ok.inj (checked.symm.trans ran)
            cases Except.ok.inj answerEq
            subst_vars
            have worldEq := (EST.Out.ok.inj (saved.symm.trans ack)).2
            subst_vars
            cases rest
            rfl
        subst endBytes
        exact ⟨decisionCursor,decisionSpace⟩
    exact services
  · rw [two]
    exact ⟨⟨first.1,.start⟩,first.2⟩

/-- Ordinary interruption: quota seals the terminal attempt and decision
rows; a denied checked row stops sealing at the marker. -/
theorem run_interrupted {sdk providers root run tip start context spool failed stop live job bytes capacity}
    (selected : LocalSource.StartupSelection sdk providers)
    (history : RetainedSource sdk providers root run.book)
    (chosen : nominate run.book = .ok tip)
    (unique : ∀ a ∈ run.book.tips, a.rank = tip.rank → a = tip)
    (short : stop.ordinal < (replacement run.book tip).length)
    (initial : let quote := retainedMeasurement context false selected history chosen
      (InterruptionCase.ordinary stop).Ready providers live run.book.current.generation ⟨quote.base,run.book.current.generation⟩
        (replacement run.book tip) job bytes start)
    (services : let quote := retainedMeasurement context false selected history chosen
      InterruptedServices providers live context spool failed capacity stop run (ticket run.book tip)
        quote.base (replacement run.book tip) bytes start) :
    let key := ticket run.book tip
    At (TypedSelection.runSealed providers context spool failed run (.publish key stop.budget)) start
      (fun sealed _ => sealed = (publishTransition key (interruptedResult run.book stop), stop.saved) ∧
        InterruptedPrefix run.book tip stop.ordinal) := by
  refine (run_reached_interruption (mode := .ordinary stop) selected history chosen unique short trivial initial services).weaken ?_
  rintro sealed t ⟨step,accepted,_⟩
  refine ⟨?_,accepted⟩
  cases stop <;> exact step

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
