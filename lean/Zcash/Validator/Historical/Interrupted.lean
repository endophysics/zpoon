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

/-- The gate and all file operations are at the actual locked, started
command. The independently checked retained registry determines the source
route; the host supplies only reached worker and storage operations. -/
def InterruptedHost (memory : Memory) (entry : World) (sdk : Deployment) (root : Zcash.Validation.Historical.State)
    (h : Handle) (i : Index) (winner : Selection.Tip) (stop : PrivateInterruption)
    (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (interruptionCommand i winner stop) spool failed ctx t →
    ∀ selected : LocalSource.StartupSelection sdk i.provider,
    let quote := retainedMeasurement ctx false selected (retainedSource history) chosen
    ∃ (live : LocalPhase → ReplayState) (job capacity : Nat)
      (_ : InterruptedServices i.provider live ctx spool failed capacity stop i.run
        (Selection.ticket i.book winner) quote.base (Selection.replacement i.book winner) 0 t),
      InterruptedReady i.provider live capacity ⟨quote.base,i.generation⟩
        (Selection.replacement i.book winner) job 0 t

def quotaRowDeniedCommand (i : Index) (winner : Selection.Tip) (n : Nat) : SelectionProbe.Command :=
  interruptionCommand i winner (.quota n)

private abbrev ReachedInterruptionHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (mode : InterruptionCase) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (interruptionCommand i winner mode.gate) spool failed ctx t →
    ∀ selected : LocalSource.StartupSelection sdk i.provider,
    let quote := retainedMeasurement ctx false selected (retainedSource history) chosen
    ∃ (live : LocalPhase → ReplayState) (job capacity : Nat)
      (_ : mode.Services i.provider live ctx spool failed capacity i.run
        (Selection.ticket i.book winner) quote.base (Selection.replacement i.book winner) 0 t),
      mode.Ready i.provider live capacity i.generation ⟨quote.base,i.generation⟩
        (Selection.replacement i.book winner) job 0 t

/-- Supplies the primitive refusal of the quota attempt row at the reached
ordinal. No successful terminal checker or final decision write is needed. -/
def QuotaRowDeniedHost (memory : Memory) (entry : World) (sdk : Deployment)
    (root : Zcash.Validation.Historical.State) (h : Handle) (i : Index) (winner : Selection.Tip)
    (n : Nat) (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  ReachedInterruptionHost memory entry sdk root h i winner (.quotaRowDenied n) history chosen

def interruptionError (i : Index) (winner : Selection.Tip) : PrivateInterruption → Error
  | .quota n => .quota ⟨.replacementBudget, some (Selection.replacement i.book winner).length, some n, some n⟩
  | .spool _ => .operational .spool "mandatory spool"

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
acknowledged private check and the terminal attempt, independently of
whether the terminal row or the optional report was delivered. -/
structure ReachedInterruptionAt (i j : Index) (winner : Selection.Tip) (mode : InterruptionCase)
    (result : Publication) : Prop where
  retained : Retains i j
  committed : result.committed = false
  refusal : result.refusal = some (interruptionError i winner mode.resultStop)
  progress : result.progress = mode.gate.ordinal
  reached : result.progress < (Selection.replacement i.book winner).length
  acceptedPrefix : InterruptedPrefix i.book winner result.progress
  observation : result.installed = j.observation
  report : ReportedAt i j (interruptionCommand i winner mode.gate) false result.progress result.delivery
  retired : j.generation = i.generation + result.progress + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  noTicket : j.run.saved = none

/-- The explicit quota was reached, but denial of its mandatory row took
precedence over the quota refusal in the public result. -/
abbrev QuotaRowDeniedAt (i j : Index) (winner : Selection.Tip) (n : Nat) (result : Publication) :=
  ReachedInterruptionAt i j winner (.quotaRowDenied n) result

private theorem install_reached_interruption {memory sdk root h i s ticket winner} {mode : InterruptionCase}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (short : mode.gate.ordinal < (Selection.replacement i.book winner).length)
    (host : ReachedInterruptionHost memory s sdk root h i winner mode current.registry nomination.chosen)
    (finalize : Finalize memory s h i (interruptionCommand i winner mode.gate)) :
    At (install h ticket mode.gate.budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ ReachedInterruptionAt i j winner mode result) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  have nominationId : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  let key := Selection.ticket i.book winner
  let cmd := interruptionCommand i winner mode.gate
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
      session controller (command := cmd)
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
      obtain ⟨_,w,sealed,equal,accepted⟩ :=
        run_reached_interruption (mode := mode) selected (retainedSource current.registry)
          nomination.chosen unique short initial services
      rw [equal] at sealed
      let step := publishTransition key (mode.result i.book)
      let saved := mode.saved
      let next : SelectionProbe.Session := ⟨(mode.result i.book).book,none⟩
      have stepAt : TypedSelection.runSealed i.provider ctx spool failed i.run cmd t = .ok (step,saved) w := sealed
      obtain ⟨output,service⟩ := finalize live old v spool failed ctx t atLock physical (step,saved) w stepAt
      have alreadyRetired : rollback i.book.current next.book.current = next.book.current := by
        have mx : max (i.generation + 1) (i.generation + mode.gate.ordinal + 1) =
            i.generation + mode.gate.ordinal + 1 := Nat.max_eq_right (by omega)
        change Controller.mk i.book.current.active
          (max (i.generation + 1) (i.generation + mode.gate.ordinal + 1)) = next.book.current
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
      let result : Publication := ⟨false,some (interruptionError i winner mode.resultStop),
        mode.gate.ordinal,j.observation,outputDelivery output⟩
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
        (congrArg AttemptContext.invocation contextEq)
      rw [uncommitted] at report
      have allowance := publishAllowance_default unique nomination.chosen
      have nextAllowance : SelectionProbe.publishAllowance next.book (Selection.ticket i.book winner) none =
          (Selection.replacement i.book winner).length := allowance
      refine ⟨(step,saved),w,?_,output,service,next,side,j,result,?_,coords,kept,rfl,rfl,rfl,short,
        accepted,rfl,report,rfl,rfl,rfl,nominationId.symm,rfl⟩
      · simpa only [provider] using stepAt
      · change Except.ok ((historical% publicationResult) cmd after next step saved (outputDelivery output)) = .ok result
        unfoldHistorical publicationResult
        dsimp only [result,cmd,interruptionCommand,saved,step,publishTransition,InterruptionCase.result]
        cases mode with
        | ordinary stop =>
          cases stop <;> simp only [InterruptionCase.gate,InterruptionCase.resultStop,InterruptionCase.saved,
            PrivateInterruption.saved,PrivateInterruption.cause,PrivateInterruption.ordinal,
            PrivateInterruption.budget,interruptionError,Bool.not_true,Bool.not_false,Bool.false_eq_true,
            ↓reduceIte,Bool.true_and,Bool.false_and,Option.getD]
          · rw [nextAllowance]
            rfl
          · rfl
        | quotaRowDenied _ => rfl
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
  refine (install_reached_interruption (mode := .ordinary stop) current nomination short host finalize).weaken ?_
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
  install_reached_interruption (mode := .quotaRowDenied n) current nomination short host finalize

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

theorem observe_quota_row_denied {memory sdk root h i j s winner n result}
    (after : LiveAt memory sdk root h j s) (stopped : QuotaRowDeniedAt i j winner n result) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [stopped.observation] using observe_complete after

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

private theorem retainedNomination {i j} (kept : Retains i j) : Selection.nominate j.book = Selection.nominate i.book := by
  simp only [Selection.nominate,Selection.winner,Selection.eligible,kept.limits,kept.active,kept.tips]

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
  have resumed : Selection.nominate j.book = .ok winner := (retainedNomination stopped.retained).trans nomination.chosen
  have chosen := Selection.nomination resumed
  have best := Selection.choose_best (work := Selection.score) (rank := Selection.Tip.rank)
    (xs := Selection.eligible j.book) chosen.1
  have policy : SelectionReady j := ⟨chosen.2,winner,Selection.eligible_iff.mp best.1⟩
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

end Zcash.Validator.Historical.Proofs
