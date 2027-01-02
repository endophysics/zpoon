import Zcash.Validator.Historical.PublicationOutcomes
import Zcash.Runtime.Historical.LocalHistoryInterrupted

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication WorkerAttempt LocalHistory
open Zcash.Runtime.Report

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

def interruptionCommand (i : Index) (winner : Selection.Tip) (stop : PrivateInterruption) : SelectionProbe.Command :=
  .publish (Selection.ticket i.book winner) stop.budget

def reachedInterruptionCommand (i : Index) (winner : Selection.Tip) (mode : InterruptionCase) :
    SelectionProbe.Command :=
  .publish (Selection.ticket i.book winner) mode.budget

def quotaRowDeniedCommand (i : Index) (winner : Selection.Tip) (n : Nat) : SelectionProbe.Command :=
  interruptionCommand i winner (.quota n)

def quotaDecisionDeniedCommand (i : Index) (winner : Selection.Tip) (n : Nat) : SelectionProbe.Command :=
  interruptionCommand i winner (.quota n)

def treeJobInterruptedCommand (i : Index) (winner : Selection.Tip) (allowance : Nat) :
    SelectionProbe.Command :=
  .publish (Selection.ticket i.book winner) (some allowance)

/-- The retained registry fixes the source itinerary. The host supplies
only the reached worker, issuance, and storage operations at the locked
command, not a fully funded replay of the discarded suffix. -/
abbrev ReachedInterruptionHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (mode : InterruptionCase) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (reachedInterruptionCommand i winner mode) spool failed ctx t →
    ∀ selected : LocalSource.StartupSelection sdk i.provider,
    let quote := retainedMeasurement ctx false selected (retainedSource history) chosen
    ∃ (live : LocalPhase → ReplayState) (job capacity : Nat)
      (_ : mode.Services i.provider live ctx spool failed capacity i.run
        (Selection.ticket i.book winner) quote.base (Selection.replacement i.book winner) 0 t),
      mode.Ready i.provider live i.generation ⟨quote.base,i.generation⟩
        (Selection.replacement i.book winner) job 0 t

def InterruptedHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (stop : PrivateInterruption) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ReachedInterruptionHost memory entry sdk root h i winner (.ordinary stop) history chosen

/-- Deny the reached quota attempt itself. No checker dispatch or final
decision is requested at that ordinal. -/
def QuotaRowDeniedHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (n : Nat) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ReachedInterruptionHost memory entry sdk root h i winner (.quotaRowDenied n) history chosen

/-- Acknowledge the quota attempt, then deny the independently issued
decision append. At zero allowance no private worker or tree job is needed. -/
def QuotaDecisionDeniedHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (n : Nat) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ReachedInterruptionHost memory entry sdk root h i winner (.quotaDecisionDenied n) history chosen

/-- Supply actual tree allocator exhaustion at the next reached occurrence,
separately from source authorization and the attempt allowance. The write
mode concerns only mandatory writes reachable after that stop. -/
def TreeJobInterruptedHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (n allowance : Nat) (writes : InterruptionWrites)
    (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ReachedInterruptionHost memory entry sdk root h i winner (.treeJob n allowance writes) history chosen

def interruptionError (i : Index) (winner : Selection.Tip) : PrivateInterruption → Error
  | .quota n => .quota ⟨.replacementBudget, some (Selection.replacement i.book winner).length, some n, some n⟩
  | .spool _ => .operational .spool "mandatory spool"

def reachedInterruptionError (i : Index) (winner : Selection.Tip) : InterruptionCase → Error
  | .ordinary stop => interruptionError i winner stop
  | .treeJob _ _ .sealed | .treeAllocator _ _ .exhausted .sealed => .quota {resource := .checkerBudget}
  | .treeAllocator _ _ .mismatch .sealed => .operational .provider "historical provider"
  | _ => .operational .spool "mandatory spool"

/-- Withholding private replacement neither validates a new contender nor
changes any selected consensus state. The accepted private prefix and the
refusing ordinal both retire, independently of report delivery. -/
structure InterruptedAt (i j : Index) (winner : Selection.Tip) (stop : PrivateInterruption)
    (result : Publication) : Prop where
  retained : Retains i j
  committed : result.committed = false
  refusal : result.refusal = some (interruptionError i winner stop)
  progress : result.progress = stop.ordinal
  reached : result.progress < (Selection.replacement i.book winner).length
  acceptedPrefix : InterruptedPrefix i.book winner result.progress
  observation : result.installed = j.observation
  report : ReportedAt i j (interruptionCommand i winner stop) false result.progress result.delivery
  retired : j.generation = i.generation + result.progress + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  noTicket : j.run.saved = none

theorem InterruptedAt.retiredGeneration {i j winner stop result} (stopped : InterruptedAt i j winner stop result) :
    i.generation < j.generation := by rw [stopped.retired]; omega

/-- An uncommitted install retains the incumbent and accounts for every
acknowledged private check and the terminal attempt. The physical certificate
identifies the reached write fault even if its public error is the same. -/
structure ReachedInterruptionAt (i j : Index) (winner : Selection.Tip) (mode : InterruptionCase)
    (result : Publication) : Prop where
  retained : Retains i j
  committed : result.committed = false
  refusal : result.refusal = some (reachedInterruptionError i winner mode)
  progress : result.progress = mode.ordinal
  reached : result.progress < (Selection.replacement i.book winner).length
  allowed : mode.hasAllowance
  acceptedPrefix : InterruptedPrefix i.book winner result.progress
  observation : result.installed = j.observation
  report : ReportedAt i j (reachedInterruptionCommand i winner mode) false result.progress result.delivery
  retired : j.generation = i.generation + result.progress + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  noTicket : j.run.saved = none
  execution : ∃ lock start finish spool failed ctx base job,
    Started lock i.provider i.invocation [i.generation,i.revision] (reachedInterruptionCommand i winner mode)
      spool failed ctx start ∧
    Branch.rewind i.generation i.book.current.active (Selection.handles i.book winner) = .ok base ∧
    InterruptionExecution i.provider ctx spool failed i.run winner mode base job 0 start finish

/-- The explicit quota was reached, but denial of its mandatory row took
precedence over the quota refusal in the public result. -/
abbrev QuotaRowDeniedAt (i j : Index) (winner : Selection.Tip) (n : Nat) (result : Publication) :=
  ReachedInterruptionAt i j winner (.quotaRowDenied n) result

/-- The quota attempt was acknowledged, but the final decision append was
denied. The resulting uncommitted refusal is operational, not a quota. -/
abbrev QuotaDecisionDeniedAt (i j : Index) (winner : Selection.Tip) (n : Nat) (result : Publication) :=
  ReachedInterruptionAt i j winner (.quotaDecisionDenied n) result

/-- Replay issues a checker under positive remaining attempt allowance but
one of its allocators is exhausted. An earlier unacknowledged mandatory
write takes public precedence over the underlying checker-budget quota. -/
abbrev TreeJobInterruptedAt (i j : Index) (winner : Selection.Tip) (n allowance : Nat)
    (writes : InterruptionWrites) (result : Publication) :=
  ReachedInterruptionAt i j winner (.treeJob n allowance writes) result

set_option maxHeartbeats 800000 in
theorem install_reached_interruption {memory sdk root h i s ticket winner} {mode : InterruptionCase}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : mode.ordinal < (Selection.replacement i.book winner).length) (allowed : mode.hasAllowance)
    (host : ReachedInterruptionHost memory s sdk root h i winner mode current.registry nomination.chosen)
    (finalize : Finalize memory s h i (reachedInterruptionCommand i winner mode)) :
    At (install h ticket mode.budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ ReachedInterruptionAt i j winner mode result) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  have nominationId : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  let key := Selection.ticket i.book winner
  let cmd := reachedInterruptionCommand i winner mode
  let post := fun (out : Except Error Publication) (t : World) => ∃ result j,
    out = .ok result ∧ LiveAt memory sdk root h j t ∧ ReachedInterruptionAt i j winner mode result
  change At _ s post
  unfold install
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    obtain ⟨v,keyAt,transfer⟩ := memory.sameKey (handleKey h) ready
    have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true v := by
      rw [nomination.owner]; exact lifted keyAt
    simp only [nomination.saved]
    apply bind_at ptr
    simp only [nomination.invocation,nominationId,nomination.generation,nomination.revision,nomination.rank,
      Selection.ticket,Index.generation,Index.revision,beq_self_eq_true,Bool.and_self,↓reduceIte]
    unfoldHistorical publish
    let meaning := fun (pair : RawLive × Except Error Publication) =>
      ∃ j result, pair.2 = .ok result ∧ SelectedAt j pair.1 ∧ ReachedInterruptionAt i j winner mode result
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      controller (command := cmd)
      (answer := fun after next step saved delivery =>
        .ok ((historical% publicationResult) cmd after next step saved delivery))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,result,ret,index,stopped⟩
      have kept := stopped.retained
      exact ⟨held,fun _ stored _ => ⟨result,j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
        (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),stopped⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared keyAt transfer
      obtain ⟨livePhases,job,capacity,services,initial⟩ := host v spool failed ctx t atLock physical selected
      have member := (Selection.eligible_iff.mp (Selection.choose_best (work := Selection.score)
        (rank := Selection.Tip.rank) (xs := Selection.eligible i.book) (Selection.nomination nomination.chosen).1).1).1
      have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
        fun a ha rank => current.registry.unique a ha winner member rank
      obtain ⟨_,w,sealed,equal,accepted,base,rewound,execution⟩ :=
        run_reached_interruption (mode := mode) selected (retainedSource current.registry)
          nomination.chosen unique short allowed initial services
      rw [equal] at sealed
      let step := publishTransition key (mode.result i.book)
      let saved := mode.saved
      let next : SelectionProbe.Session := ⟨(mode.result i.book).book,none⟩
      have stepAt : TypedSelection.runSealed i.provider ctx spool failed i.run cmd t = .ok (step,saved) w := sealed
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell old lock keyAt transfer) physical (step,saved) w stepAt
      have alreadyRetired : rollback i.book.current next.book.current = next.book.current := by
        have mx : max (i.generation + 1) (i.generation + mode.ordinal + 1) =
            i.generation + mode.ordinal + 1 := Nat.max_eq_right (by omega)
        change Controller.mk i.book.current.active
          (max (i.generation + 1) (i.generation + mode.ordinal + 1)) = next.book.current
        rw [mx]
        rfl
      have side : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step saved).selection =
          some next := by
        cases flag : saved
        · simp only [selectedInstall,session,controller,Bool.false_eq_true,↓reduceIte,
            step,publishTransition,Option.map,Option.getD]
          change some ⟨{i.book with current := rollback i.book.current next.book.current},none⟩ = some next
          rw [alreadyRetired]
          rfl
        · exact acknowledgedSelection (show step.next = some next from rfl)
      let after := finishCommand live cmd ctx step saved output
      let j := indexOf after next
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output) side
      have uncommitted : (saved && step.committed) = false := Bool.and_false _
      have rank : j.rank = i.rank := by
        have oldRank := congrArg Index.rank coordinates
        change (if (saved && step.committed) then step.rank.getD (RawLive.rank live) else RawLive.rank live) = i.rank
        rw [uncommitted]
        exact oldRank.symm
      have kept : Retains i j := ⟨provider.symm,rfl,rfl,rfl,rfl,rank⟩
      let result : Publication := ⟨false,some (reachedInterruptionError i winner mode),
        mode.ordinal,j.observation,outputDelivery output⟩
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
        (congrArg AttemptContext.invocation contextEq)
      rw [uncommitted] at report
      have allowance := publishAllowance_default unique nomination.chosen
      have nextAllowance : SelectionProbe.publishAllowance next.book (Selection.ticket i.book winner) none =
          (Selection.replacement i.book winner).length := allowance
      refine ⟨(step,saved),w,?_,output,service,next,side,j,result,?_,coords,kept,rfl,rfl,rfl,short,
        allowed,accepted,rfl,report,rfl,rfl,rfl,nominationId.symm,rfl,
        v,t,w,spool,failed,ctx,base,job,physical,rewound,execution⟩
      · simpa only [provider] using stepAt
      · change Except.ok ((historical% publicationResult) cmd after next step saved (outputDelivery output)) = .ok result
        unfoldHistorical publicationResult
        dsimp only [result,cmd,reachedInterruptionCommand,saved,step,publishTransition,InterruptionCase.result]
        cases mode with
        | ordinary stop =>
          cases stop with
          | quota n =>
            change Except.ok (ε := Error) (⟨false,some (.quota ⟨.replacementBudget,
                some (SelectionProbe.publishAllowance next.book (Selection.ticket i.book winner) none),
                some n,some n⟩),n,j.observation,outputDelivery output⟩ : Publication) = .ok result
            rw [nextAllowance]
            rfl
          | spool _ => rfl
        | quotaRowDenied _ | quotaDecisionDenied _ | checkedRowDenied _ _ => rfl
        | treeJob _ _ writes => cases writes <;> rfl
        | treeAllocator _ _ stop writes => cases stop <;> cases writes <;> rfl
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

/-- The ordinary public interruption retires the saved ticket and returns
the reported incumbent with the exact private prefix length. -/
theorem install_interrupted {memory sdk root h i s ticket winner stop}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : stop.ordinal < (Selection.replacement i.book winner).length)
    (host : InterruptedHost memory s sdk root h i winner stop current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner stop)) :
    At (install h ticket stop.budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ InterruptedAt i j winner stop result) := by
  refine (install_reached_interruption (mode := .ordinary stop) current nomination short trivial host finalize).weaken ?_
  rintro _ _ ⟨result,j,ret,live,stopped⟩
  exact ⟨result,j,ret,live,⟨stopped.retained,stopped.committed,stopped.refusal,stopped.progress,
    stopped.reached,stopped.acceptedPrefix,stopped.observation,stopped.report,stopped.retired,
    stopped.revision,stopped.refusals,stopped.nomination,stopped.noTicket⟩⟩

/-- With an explicit allowance, deny the quota row at the next original
occurrence. The actual install returns an uncommitted spool refusal, not
a quota refusal, and leaves the handle live with no saved ticket. -/
theorem install_quota_row_denied {memory sdk root h i s ticket winner n}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : n < (Selection.replacement i.book winner).length)
    (host : QuotaRowDeniedHost memory s sdk root h i winner n current.registry nomination.chosen)
    (finalize : Finalize memory s h i (quotaRowDeniedCommand i winner n)) :
    At (install h ticket (some n)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ QuotaRowDeniedAt i j winner n result) :=
  install_reached_interruption (mode := .quotaRowDenied n) current nomination short trivial host finalize

/-- An explicit allowance of zero or more reaches the quota row, which is
acknowledged before the actual final decision append is attempted and denied. -/
theorem install_quota_decision_denied {memory sdk root h i s ticket winner n}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : n < (Selection.replacement i.book winner).length)
    (host : QuotaDecisionDeniedHost memory s sdk root h i winner n current.registry nomination.chosen)
    (finalize : Finalize memory s h i (quotaDecisionDeniedCommand i winner n)) :
    At (install h ticket (some n)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ QuotaDecisionDeniedAt i j winner n result) :=
  install_reached_interruption (mode := .quotaDecisionDenied n) current nomination short trivial host finalize

/-- With no attempt allowance the terminal quota row is acknowledged
without dispatching any checker, then its final decision append is denied. -/
theorem install_zero_budget_quota_decision_denied {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (nonempty : Selection.replacement i.book winner ≠ [])
    (host : QuotaDecisionDeniedHost memory s sdk root h i winner 0 current.registry nomination.chosen)
    (finalize : Finalize memory s h i (quotaDecisionDeniedCommand i winner 0)) :
    At (install h ticket (some 0)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ QuotaDecisionDeniedAt i j winner 0 result) :=
  install_quota_decision_denied current nomination (List.length_pos_iff.mpr nonempty) host finalize

/-- Remaining attempt allowance permits the actual replay checker to run.
If mandatory writes seal, native tree job exhaustion means checker quota,
not replacement allowance, staleness, or consensus rejection. On either
reached write denial the public error is spool, without installing anything. -/
theorem install_tree_job_interrupted {memory sdk root h i s ticket winner n allowance writes}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : n < (Selection.replacement i.book winner).length) (room : n < allowance)
    (host : TreeJobInterruptedHost memory s sdk root h i winner n allowance writes current.registry nomination.chosen)
    (finalize : Finalize memory s h i (treeJobInterruptedCommand i winner allowance)) :
    At (install h ticket (some allowance)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ TreeJobInterruptedAt i j winner n allowance writes result) :=
  install_reached_interruption (mode := .treeJob n allowance writes) current nomination short room host finalize

/-- In particular, a nonempty replay at explicit allowance zero reaches the
quota write directly, without running any private checker. -/
theorem install_zero_budget_quota_row_denied {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (nonempty : Selection.replacement i.book winner ≠ [])
    (host : QuotaRowDeniedHost memory s sdk root h i winner 0 current.registry nomination.chosen)
    (finalize : Finalize memory s h i (quotaRowDeniedCommand i winner 0)) :
    At (install h ticket (some 0)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ QuotaRowDeniedAt i j winner 0 result) :=
  install_quota_row_denied current nomination (List.length_pos_iff.mpr nonempty) host finalize

theorem ReachedInterruptionAt.observe {memory sdk root h i j s winner mode result}
    (stopped : ReachedInterruptionAt i j winner mode result) (after : LiveAt memory sdk root h j s) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [stopped.observation] using observe_complete after

theorem observe_quota_row_denied {memory sdk root h i j s winner n result}
    (after : LiveAt memory sdk root h j s) (stopped : QuotaRowDeniedAt i j winner n result) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [stopped.observation] using observe_complete after

theorem observe_quota_decision_denied {memory sdk root h i j s winner n result}
    (after : LiveAt memory sdk root h j s) (stopped : QuotaDecisionDeniedAt i j winner n result) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [stopped.observation] using observe_complete after

theorem observe_tree_job_interrupted {memory sdk root h i j s winner n allowance writes result}
    (after : LiveAt memory sdk root h j s) (stopped : TreeJobInterruptedAt i j winner n allowance writes result) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [stopped.observation] using observe_complete after

/-- A reached interruption retires its ticket before the next install
tries to enter the worker. This includes the underlying resource stop
when either mandatory append was denied. -/
theorem ReachedInterruptionAt.install_stale {memory sdk root h i j s winner mode result}
    (stopped : ReachedInterruptionAt i j winner mode result) (after : LiveAt memory sdk root h j s)
    (old : Ticket) :
    At (install h old) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  install_stale_without_nomination after stopped.noTicket old

/-- A spent ticket is rejected by the actual handle before another worker
invocation; the returned actor is still available for fresh nomination. -/
theorem install_interrupted_stale {memory sdk root h i s ticket winner stop}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : stop.ordinal < (Selection.replacement i.book winner).length)
    (host : InterruptedHost memory s sdk root h i winner stop current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner stop)) :
    At (do
      let first ← install h ticket stop.budget
      let old ← install h ticket
      pure (first,old)) s (fun out t => ∃ j result,
        out = (.ok result,.error .stale) ∧ InterruptedAt i j winner stop result ∧ LiveAt memory sdk root h j t) := by
  apply (install_interrupted current nomination short host finalize).bind
  rintro _ u ⟨first,j,rfl,live,stopped⟩
  apply (install_stale_without_nomination live stopped.noTicket ticket).bind
  rintro _ _ ⟨rfl,after⟩
  exact At.pure ⟨j,first,rfl,stopped,after⟩

private def canRetryInterruption (first : Publication) : Bool :=
  match first.committed, first.refusal with
  | false, some (.quota _) | false, some (.operational .spool _) => true
  | _, _ => false

/-- Retry quota or operational storage failure only after an uncommitted
return. The next install uses the healthy default budget and a new ticket. -/
def retryAfterInterruption (h : Handle) (ticket : Ticket) (budget : Option Nat) :
    IO (Except Error (Publication × Option Publication)) := do
  match ← install h ticket budget with
  | .error e => return .error e
  | .ok first =>
    if canRetryInterruption first then
      match ← nominate h with
      | .error e => return .error e
      | .ok fresh => return (← install h fresh).map (fun final => (first,some final))
    else return .ok (first,none)

/-- A withheld replacement cannot change the election domain. The same
winner is eligible for a new nomination on the returned book. -/
theorem Retains.reelect {i j winner} (kept : Retains i j) (chosen : Selection.nominate i.book = .ok winner) :
    Selection.nominate j.book = .ok winner ∧ SelectionReady j := by
  have same : Selection.nominate j.book = Selection.nominate i.book := by
    simp only [Selection.nominate,Selection.winner,Selection.eligible,kept.limits,kept.active,kept.tips]
  have election := Selection.nomination (same.trans chosen)
  have best := Selection.choose_best (work := Selection.score) (rank := Selection.Tip.rank)
    (xs := Selection.eligible j.book) election.1
  exact ⟨same.trans chosen,election.2,winner,Selection.eligible_iff.mp best.1⟩

/-- Use the actual post-interruption live actor for fresh nomination and a
healthy replay of the same greatest-work candidate. Generations distinguish
the fresh ticket even though the retained ranking did not change. -/
theorem retryAfterInterruption_complete {memory sdk root h i s ticket winner stop}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : stop.ordinal < (Selection.replacement i.book winner).length)
    (host : InterruptedHost memory s sdk root h i winner stop current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner stop))
    (nominationSupply : ∀ j t first, LiveAt memory sdk root h j t → InterruptedAt i j winner stop first →
      DecisionStorage memory t h j .plan (nominationDecision j) ∧ Finalize memory t h j .plan)
    (retrySupply : ∀ j t newTicket (live : LiveAt memory sdk root h j t)
        (election : NominatedAt h j newTicket winner),
      PublishHost memory t sdk root h j winner live.registry election.chosen ∧
        Finalize memory t h j (publicationCommand j winner)) :
    At (retryAfterInterruption h ticket stop.budget) s (fun out t => ∃ first final j nominated k fresh,
      out = .ok (first,some final) ∧ InterruptedAt i j winner stop first ∧
        nominated.book = j.book ∧ NominatedAt h nominated fresh winner ∧ fresh ≠ ticket ∧
        InstalledAt nominated k winner final ∧ LiveAt memory sdk root h k t) := by
  unfold retryAfterInterruption
  apply (install_interrupted current nomination short host finalize).bind
  rintro _ u ⟨first,j,rfl,live,stopped⟩
  obtain ⟨resumed,policy⟩ := stopped.retained.reelect nomination.chosen
  obtain ⟨storage,cleanup⟩ := nominationSupply j u first live stopped
  have retry : canRetryInterruption first = true := by
    unfold canRetryInterruption
    rw [stopped.committed,stopped.refusal]
    cases stop <;> rfl
  simp only [retry,↓reduceIte]
  apply (nominate_complete live policy storage cleanup).bind
  rintro _ v ⟨fresh,nominated,tip,rfl,same,ready,election,_⟩
  have sameTip : tip = winner := Except.ok.inj (election.chosen.symm.trans (same.symm ▸ resumed))
  subst tip
  have freshTicket : fresh ≠ ticket := by
    intro equal
    have gen := congrArg (historical% Ticket.generation) equal
    rw [election.generation,nomination.generation] at gen
    have jGen : nominated.generation = j.generation := congrArg (·.current.generation) same
    exact (Nat.ne_of_gt stopped.retiredGeneration) (jGen ▸ gen)
  obtain ⟨supply,finish⟩ := retrySupply nominated v fresh ready election
  apply (install_complete ready election supply finish).bind
  rintro _ _ ⟨final,k,rfl,after,installed,_,_⟩
  exact At.pure ⟨first,final,j,nominated,k,fresh,rfl,stopped,same,election,freshTicket,installed,after⟩

/-- A two-block quota control provisions one funded worker issuance and
exactly three reached mandatory writes. It does not supply an interruption
host, a successful checker result, or storage for a successful second check. -/
def TwoBlockQuotaHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (interruptionCommand i winner (.quota 1))
      spool failed ctx t →
    ∀ selected : LocalSource.StartupSelection sdk i.provider,
    let quote := retainedMeasurement ctx false selected (retainedSource history) chosen
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (x y : Candidate) (_ : LocalDelivery.Host i.provider live),
      Selection.replacement i.book winner = [x,y] ∧
      (InterruptionCase.ordinary (.quota 1)).Ready i.provider live i.generation
        ⟨quote.base,i.generation⟩ [x,y] job 0 t ∧
      TwoBlockQuotaRows i.provider live ctx spool failed i.run (Selection.ticket i.book winner)
        ⟨quote.base,i.generation⟩ x y job t

theorem TwoBlockQuotaHost.interruption {memory s sdk root h i winner history chosen}
    (host : TwoBlockQuotaHost memory s sdk root h i winner history chosen) :
    InterruptedHost memory s sdk root h i winner (.quota 1) history chosen := by
  intro lock spool failed ctx t held started selected
  obtain ⟨live,job,x,y,worker,two,first,rows⟩ := host lock spool failed ctx t held started selected
  obtain ⟨cuts,capacity,services,ready⟩ :=
    two_block_quota_services selected (retainedSource history) chosen two worker first rows
  exact ⟨cuts,job,capacity,services,ready⟩

/-- Acknowledge one real checked row, then the quota refusal and its
decision. The concrete install neither dispatches the second checker nor
installs the private first block. The result carries the physical cuts. -/
theorem install_two_block_quota_from_rows {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : TwoBlockQuotaHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner (.quota 1))) :
    At (install h ticket (some 1)) s (fun out t => ∃ result j,
      out = .ok result ∧ result.progress = 1 ∧
      result.refusal = some (.quota ⟨.replacementBudget,some 2,some 1,some 1⟩) ∧
      ReachedInterruptionAt i j winner (.ordinary (.quota 1)) result ∧ LiveAt memory sdk root h j t) := by
  have short : (InterruptionCase.ordinary (.quota 1)).ordinal < (Selection.replacement i.book winner).length := by
    rw [two]; decide
  refine (install_reached_interruption (mode := .ordinary (.quota 1))
    current nomination short trivial host.interruption finalize).weaken ?_
  rintro _ _ ⟨result,j,ret,live,stopped⟩
  exact ⟨result,j,ret,stopped.progress,
    by simpa only [reachedInterruptionError,interruptionError,two] using stopped.refusal,stopped,live⟩

/-- Two-block contrast: the first block checked and spooled successfully
before the one-attempt limit blocked dispatch of the second. -/
theorem install_two_block_quota {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : InterruptedHost memory s sdk root h i winner (.quota 1) current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner (.quota 1))) :
    At (install h ticket (some 1)) s (fun out t => ∃ result j,
      out = .ok result ∧ result.progress = 1 ∧
      result.refusal = some (.quota ⟨.replacementBudget,some 2,some 1,some 1⟩) ∧
      InterruptedAt i j winner (.quota 1) result ∧ LiveAt memory sdk root h j t) := by
  have short : (PrivateInterruption.quota 1).ordinal < (Selection.replacement i.book winner).length := by
    rw [two]; decide
  refine (install_interrupted current nomination short host finalize).weaken ?_
  rintro _ _ ⟨result,j,ret,live,stopped⟩
  exact ⟨result,j,ret,stopped.progress,by simpa only [interruptionError,two] using stopped.refusal,stopped,live⟩

/-- With the same two-block replay and default budget, failure of the first
mandatory attempt write leaves progress at zero even after the checker ran. -/
theorem install_two_block_first_spool {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : InterruptedHost memory s sdk root h i winner (.spool 0) current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner (.spool 0))) :
    At (install h ticket) s (fun out t => ∃ result j,
      out = .ok result ∧ result.progress = 0 ∧ result.refusal = some (.operational .spool "mandatory spool") ∧
      InterruptedAt i j winner (.spool 0) result ∧ LiveAt memory sdk root h j t) := by
  have short : (PrivateInterruption.spool 0).ordinal < (Selection.replacement i.book winner).length := by
    rw [two]; decide
  refine (install_interrupted current nomination short host finalize).weaken ?_
  rintro _ _ ⟨result,j,ret,live,stopped⟩
  exact ⟨result,j,ret,stopped.progress,stopped.refusal,stopped,live⟩

/-- The selected replay completed privately and offered its decision row,
but the mandatory append for that very row was denied. -/
structure PublicationDecisionDeniedAt (i j : Index) (winner : Selection.Tip) (budget : Option Nat)
    (result : Publication) : Prop where
  withheld : WithheldAt i j winner result
  execution : ∃ lock start reached finish spool failed ctx step row,
    let cmd := SelectionProbe.Command.publish (Selection.ticket i.book winner) budget
    Started lock i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx start ∧
    TypedSelection.execute i.provider ctx spool failed i.run cmd start = .ok step reached ∧
    step.committed = true ∧ step.progress = result.progress ∧
    selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row ∧
    FinalDecisionDenied spool failed row reached finish ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run cmd start = .ok (step,false) finish

set_option maxHeartbeats 800000 in
/-- A sufficient actual allowance, including an explicit surplus, lets the
healthy attempt rows finish. Denial of the separately reached decision
still withholds installation and retires the ticket. -/
theorem install_decision_denied_with_allowance {memory sdk root h i s ticket winner} {budget : Option Nat}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (adequate : ticket.required ≤ budget.getD ticket.required)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (.publish (Selection.ticket i.book winner) budget)) :
    At (install h ticket budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ PublicationDecisionDeniedAt i j winner budget result) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  have nominationId : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  let key := Selection.ticket i.book winner
  let cmd := SelectionProbe.Command.publish key budget
  let post := fun (out : Except Error Publication) (t : World) => ∃ result j,
    out = .ok result ∧ LiveAt memory sdk root h j t ∧ PublicationDecisionDeniedAt i j winner budget result
  change At _ s post
  unfold install
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken
    (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
  obtain ⟨v,keyAt,transfer⟩ := memory.sameKey (handleKey h) ready
  have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true v := by
    rw [nomination.owner]; exact lifted keyAt
  simp only [nomination.saved]
  apply bind_at ptr
  simp only [nomination.invocation,nominationId,nomination.generation,nomination.revision,nomination.rank,
    Selection.ticket,Index.generation,Index.revision,beq_self_eq_true,Bool.and_self,↓reduceIte]
  unfoldHistorical publish
  let meaning := fun (pair : RawLive × Except Error Publication) =>
    ∃ j result, pair.2 = .ok result ∧ SelectedAt j pair.1 ∧ PublicationDecisionDeniedAt i j winner budget result
  have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
    controller (command := cmd)
    (answer := fun after next step saved delivery =>
      .ok ((historical% publicationResult) cmd after next step saved delivery))
    (fun spool failed ctx t started => ?_)
  · refine ran.weaken ?_
    rintro ⟨after,out⟩ _ ⟨held,j,result,ret,index,certificate⟩
    have kept := certificate.withheld.retained
    exact ⟨held,fun _ stored _ => ⟨result,j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
      (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),certificate⟩⟩
  · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
      simpa only [provider,invocation] using started
    let history := retainedSource current.registry
    let picked := nomination.chosen
    let quote := retainedMeasurement ctx false selected history picked
    obtain ⟨services,job,capacity,refs,initial,issuances,funded,storage,decision⟩ :=
      host v spool failed ctx t (lock.compared keyAt transfer) ⟨physical.allocated⟩ selected
    obtain ⟨out,z,checked,exactOut,published,retired,_,greatest,_,_,marked,_⟩ :=
      choose_retained (bytes := 0) (equihash := false) selected refs history picked initial issuances funded storage
    subst out
    have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
      fun a ha rank => current.registry.unique a ha winner greatest.1 rank
    let step := publishTransition key quote.result
    have actual : chooseRetained i.provider (WorkerAuthorization.configured i.provider false false)
        (persistAttempt ctx spool failed)
        (i.run.book.current.generation + SelectionProbe.publishAllowance i.book key budget)
        i.run.book key t = .ok quote.result z := by
      cases budget with
      | none => rwa [publishAllowance_default unique picked]
      | some allowance =>
        rw [SelectionProbe.publishAllowance, chooseRetained_budget_eq picked (nomination.suffix ▸ adequate)]
        exact checked
    have executed : TypedSelection.execute i.provider ctx spool failed i.run cmd t = .ok step z := by
      change TypedSelection.execute i.provider ctx spool failed i.run (.publish key budget) t = _
      rw [TypedSelection.execute_publish]
      simp only [bindIO,EST.bind,actual,pureIO,step]
    obtain ⟨row,required⟩ := WorkerSelected.selectedEvidence_some (run := i.run) (key := key)
      (op := ctx.operation) (outcome := historicalOutcome ctx.invocation ctx.owner ctx.operation) retired
    obtain ⟨read,attempted,w,clear,append,mark⟩ := decision z marked.1.1.1 row required
    have denied : FinalDecisionDenied spool failed row z w := ⟨read,attempted,clear,append,mark⟩
    have stepAt : TypedSelection.runSealed i.provider ctx spool failed i.run cmd t = .ok (step,false) w := by
      have deniedStep := (WorkerActor.late_refusal (actor := RawLive.actor live) (context := ctx) session executed
        (by simpa only [session,controller] using required) denied.returned).1
      simpa only [TypedSelection.runSealed,session,controller] using deniedStep
    obtain ⟨output,service⟩ := finalize v spool failed ctx t
      (SelectedLock.compared cell old lock keyAt transfer) physical (step,false) w stepAt
    let next : SelectionProbe.Session := ⟨{i.book with
      current := rollback i.book.current quote.result.book.current},none⟩
    let after := finishCommand live cmd ctx step false output
    let j := indexOf after next
    have side : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step false).selection =
        some next := by
      simp only [selectedInstall,session,controller,step,publishTransition,Bool.false_eq_true,↓reduceIte,
        Option.map,Option.getD,next]
    have coords := finishCoordinates (command := cmd) (context := ctx) (output := output) side
    have kept : Retains i j :=
      ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
    let result : Publication := ⟨false,some (.operational .spool "mandatory spool"),step.progress,
      j.observation,outputDelivery output⟩
    obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
    have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
      (congrArg AttemptContext.invocation contextEq)
    have generation : quote.result.book.current.generation =
        i.generation + max (Selection.replacement i.book winner).length 1 := rfl
    have through : i.generation + result.progress ≤ j.generation := by
      change i.generation + (Selection.replacement i.book winner).length ≤
        (rollback i.book.current quote.result.book.current).generation
      have leMax := (rollback_keeps i.book.current quote.result.book.current).2.2
      exact (Nat.add_le_add_left (Nat.le_max_left _ _) i.generation).trans (generation ▸ leMax)
    have publishedAt : quote.result.status = .published := published
    have wouldCommit : step.committed = true := by
      simp only [step,publishTransition,publishedAt]
      rfl
    refine ⟨(step,false),w,?_,output,service,next,side,j,result,?_,coords,
      ⟨⟨kept,rfl,rfl,rfl,rfl,⟨report.invocation,report.last,report.incomplete,report.sink⟩,
          (rollback_keeps i.book.current quote.result.book.current).2.1,through,rfl,rfl,rfl⟩,
        ⟨v,t,z,w,spool,failed,ctx,step,row,physical,executed,wouldCommit,rfl,required,denied,stepAt⟩⟩⟩
    · simpa only [provider] using stepAt
    · rfl

/-- After both attempts were acknowledged under an explicit two-attempt
allowance, decision denial withholds the whole publication. -/
theorem install_two_block_decision_denied {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (.publish (Selection.ticket i.book winner) (some 2))) :
    At (install h ticket (some 2)) s (fun out t => ∃ result j,
      out = .ok result ∧ result.progress = 2 ∧ LiveAt memory sdk root h j t ∧
        PublicationDecisionDeniedAt i j winner (some 2) result) := by
  have adequate : ticket.required ≤ (some 2).getD ticket.required := by rw [nomination.suffix,two]; decide
  refine (install_decision_denied_with_allowance current nomination adequate host finalize).weaken ?_
  rintro _ _ ⟨result,j,returned,live,proof⟩
  exact ⟨result,j,returned,proof.withheld.reached.trans two,live,proof⟩

/-- The first private check can succeed with one explicit attempt available,
yet its denied mandatory row still leaves public progress at zero. -/
theorem install_two_block_first_row_denied {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : ReachedInterruptionHost memory s sdk root h i winner (.checkedRowDenied 0 (some 1))
      current.registry nomination.chosen)
    (finalize : Finalize memory s h i (reachedInterruptionCommand i winner (.checkedRowDenied 0 (some 1)))) :
    At (install h ticket (some 1)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧
        ReachedInterruptionAt i j winner (.checkedRowDenied 0 (some 1)) result) :=
  install_reached_interruption (mode := .checkedRowDenied 0 (some 1)) current nomination
    (by change 0 < _; rw [two]; decide) (by change 0 < 1; decide) host finalize

/-- At the same positive allowance, mismatched allocator identifiers are
a provider error when both writes seal, rather than a budget or spool error. -/
theorem install_two_block_first_allocator_mismatch {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : ReachedInterruptionHost memory s sdk root h i winner (.treeAllocator 0 (some 1) .mismatch .sealed)
      current.registry nomination.chosen)
    (finalize : Finalize memory s h i
      (reachedInterruptionCommand i winner (.treeAllocator 0 (some 1) .mismatch .sealed))) :
    At (install h ticket (some 1)) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧
        ReachedInterruptionAt i j winner (.treeAllocator 0 (some 1) .mismatch .sealed) result) :=
  install_reached_interruption (mode := .treeAllocator 0 (some 1) .mismatch .sealed) current nomination
    (by change 0 < _; rw [two]; decide) (by change 0 < 1; decide) host finalize

end Zcash.Validator.Historical.Proofs
