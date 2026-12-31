-- Proof-only leaf for concrete native and joint-local historical monetary selection.
import Zcash.Runtime.NU8MonetaryPublication
import Zcash.Runtime.NU8MonetaryHistorical
import Zcash.Runtime.NU8LocalActionExperiment

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication
open NU8LocalAction (ActionWorker ActionVisitCharges ActionVisitFrames LocalExecution actionCheck)

/-- The native selected route supplies transport contracts, the designated
extractor, and witness/link laws, but no second historical acceptance. -/
structure NativeHistoricalLaws {m p d book} (b : Boundary m p) (i : Invocation) where
  pedersen : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree
  exchanges : NativeHistoricalExchanges m d i
  domain : HistoricalDomain b (i.validators d book) (publicationInputs book)
  extract : NativeHistoricalExtraction m p (i.validators d book) (publicationInputs book)
  openings : HistoricalOfferLaws b (i.validators d book) domain (nativeHistoricalReader exchanges extract)

/-- Local keys and the extractor are fixed on the actual joint route. Its
historical transport contracts are those of the joint publication itself. -/
structure JointHistoricalLaws {m p} {d : Deployment} {check : NU8Acceptance.ActionCheck} {book : Selection.Book} (i : Invocation)
    (laws : NU8LocalAction.PublicationLaws i.old d.providers check m i.memo)
    (b : Boundary (NU8LocalAction.selectedMeaning d.providers check m) p) where
  pedersen : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree
  checker : check = Zcash.Validation.Historical.Ironwood.LocalDecision.check
  keys : Zcash.Validation.Historical.SaplingGroth16.Keys
  configured : d.providers.localSapling = some keys
  domain : HistoricalDomain b (i.actionValidators d check book) (publicationInputs book)
  extract : JointHistoricalExtraction keys p (i.actionValidators d check book) (publicationInputs book)
  openings : HistoricalOfferLaws b (i.actionValidators d check book) domain
    (jointHistoricalReader laws checker configured extract)

abbrev SelectedReader (m : Meaning) (v : Selection.Validators IO) :=
  ∀ {session q out}, Returned (v.modern session q) (.ok out) →
    Fidelity m q.before → (¬ TranscriptBad out.batch) → ReachedSource m out

noncomputable def nativeSelectedReader {d book m} {i : Invocation} (laws : WorkerExchanges d.providers m) :
    SelectedReader m (i.validators d book) :=
  fun {session} {q} {out} seen =>
    workerSource (session := session) (traces := i.log) (q := q) (out := out) (by
      obtain ⟨s,t,ran⟩ := seen
      obtain ⟨u,worker⟩ := selected_modern (old := i.old) (memo := i.memo) (book := book) (budget := i.budget) ran
      exact ⟨s,u,worker⟩) laws

noncomputable def actionSelectedReader {d check book m} {i : Invocation}
    (laws : NU8LocalAction.Exchanges d.providers check m) :
    SelectedReader (NU8LocalAction.selectedMeaning d.providers check m) (i.actionValidators d check book) :=
  fun {session} {q} {out} seen =>
    actionWorkerSource (session := session) (traces := i.log) (q := q) (out := out) (by
      obtain ⟨s,t,ran⟩ := seen
      obtain ⟨u,worker⟩ := i.action_modern_returned (d := d) (check := check) (b := book) ran
      exact ⟨s,u,worker⟩) laws

/-- Per-offer interpretation and creator links use the fixed reader of
that selected return, not a supplied transition or parallel acceptance check. -/
abbrev SelectedOpeningLaws {m p} (b : Boundary m p) (v : Selection.Validators IO)
    (read : SelectedReader m v) : Prop :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {edges initial}
    (_prior : b.Prefix c.active.image.past edges initial)
    (ok : Ready (Selection.modernScope c x))
    (seen : Returned (v.modern c.session (Selection.modernScope c x)) (.ok ok)),
    AcceptedOpeningLaws m p c.active.image.past initial b.choice b.authority ok (read seen)

theorem workerSelectionLaws {d book m p} {b : Boundary m p} {i : Invocation}
    (history : NativeHistoricalLaws (d := d) (book := book) b i)
    (laws : WorkerExchanges d.providers m)
    (openings : SelectedOpeningLaws b (i.validators d book) (nativeSelectedReader laws)) :
    SelectionLaws b (i.validators d book) (publicationInputs book) := by
  refine ⟨history.pedersen,?_,?_⟩
  · intro c x edges live member prior ok seen
    exact HistoricalOfferLaws.historical (domain := history.domain)
      (read := nativeHistoricalReader history.exchanges history.extract) history.openings member prior ok seen
  · intro c x edges initial prior out seen safe
    exact ModernOpenRule.ofReached _ safe (openings prior out seen)

theorem actionSelectionLaws {d check book m p} {b : Boundary (NU8LocalAction.selectedMeaning d.providers check m) p}
    {i : Invocation}
    (laws : NU8LocalAction.PublicationLaws i.old d.providers check m i.memo)
    (history : JointHistoricalLaws (book := book) i laws b)
    (openings : SelectedOpeningLaws b (i.actionValidators d check book) (actionSelectedReader laws.modern)) :
    SelectionLaws b (i.actionValidators d check book) (publicationInputs book) := by
  refine ⟨history.pedersen,?_,?_⟩
  · intro c x edges live member prior ok seen
    exact HistoricalOfferLaws.historical (domain := history.domain)
      (read := jointHistoricalReader laws history.checker history.configured history.extract)
      history.openings member prior ok seen
  · intro c x edges initial prior out seen safe
    exact ModernOpenRule.ofReached _ safe (openings prior out seen)

/-- Both the returned winner and the eligible comparison paths carry their
own retained inventory. The winning certificate is reusable in a new replay. -/
structure SelectedMonetary {m p} {b : Boundary m p} (v : Selection.Validators IO)
    (book : Selection.Book) (key : Selection.Ticket) (result : Selection.Result)
    (current : SelectedSpine b book.current.session book.current.active) : Prop where
  winner : ∃ out : SelectedReadback b result.book.current.session result.book.current.active,
    PublicationReplay v book key result current out
  contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedReadback b book.current.session tip.path)

abbrev NativeMonetaryCallFrame (i : Invocation) (d : Deployment) (m : Meaning) (book : Selection.Book)
    (call : Selection.LiveBook.Call) (a w : World) (ran : call.Returns (i.validators d book) a w) : Prop :=
  match call, ran with
  | .historical .., _ => True
  | .modern session q out, selected => i.Laws d m book (.modern session q out) a w selected

private theorem nativeMonetaryCallLaw {i : Invocation} {d : Deployment} {m} {book : Selection.Book}
    {call : Selection.LiveBook.Call} {a w} {ran : call.Returns (i.validators d book) a w}
    (truth : NativeHistoricalExchanges m d i) (modern : NativeMonetaryCallFrame i d m book call a w ran) :
    i.Laws d m book call a w ran := by
  cases call with
  | historical => exact nativeHistoricalObserved truth ⟨a,w,ran⟩
  | modern => exact modern

/-- The selected replay uses the same invocation as the charged execution.
The successful result and every eligible competing branch retain their own
monetary facts. Charges are read from *all* reached calls, not just those
whose source rows occur in the published amount equation. -/
theorem chargedSelection {d m root p book xs u s t vs key result}
    {owner : OwnedSession cap} {path : owner.Coordinates} {boundary : Boundary m p}
    (prior : Execution d m root (.selection book) xs u s vs)
    (invocation : Invocation) (frame : Invocation.TraceFrame d invocation book)
    (ran : Selection.publishM (invocation.validators d book) book key s = .ok result t)
    (calls : ∀ call a w
      (hit : Selection.LiveBook.PublishCall (invocation.validators d book) book key s t call a w),
      NativeMonetaryCallFrame invocation d m book call a w hit.returns)
    (history : NativeHistoricalLaws (d := d) (book := book) boundary invocation)
    (exchanges : WorkerExchanges d.providers m)
    (openings : SelectedOpeningLaws boundary (invocation.validators d book) (nativeSelectedReader exchanges))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (success : result.status = .published)
    (closed : Closed d path) (frames : VisitFrames (vs ++ publishVisits d invocation book key s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last))
    (safe : ¬ TranscriptBad (Publication.events (.selection book key result))) :
    Selection.LiveBook.Authorized m root book key result ∧
    SelectedMonetary (invocation.validators d book) book key result current ∧
    ∃ cs, VisitCharges d (vs ++ publishVisits d invocation book key s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨_,selected,eligible⟩ :=
    selectedPublication (workerSelectionLaws history exchanges openings) current contenders ran success safe
  have laws := fun call a w hit => nativeMonetaryCallLaw history.exchanges (calls call a w hit)
  exact ⟨prior.authorized invocation frame ran laws success safe,⟨selected,eligible⟩,
    (prior.publish invocation frame ran laws).charges closed frames remaining⟩

/-- The selected joint-local worker, its monetary replay and its cumulative
owner charges all refer to this one actual `publishM` return. A conditional
positive uses the already required exclusion over the winner and contenders. -/
theorem chargedActionSelection {d check m root p book xs u s t vs key result}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    {boundary : Boundary (NU8LocalAction.selectedMeaning d.providers check m) p}
    (i : Invocation) (prior : LocalExecution d check m root i.old i.memo (.selection book) xs u s vs)
    (frame : Invocation.ActionTraceFrame d i check book)
    (ran : Selection.publishM (i.actionValidators d check book) book key s = .ok result t)
    (laws : NU8LocalAction.PublicationLaws i.old d.providers check m i.memo)
    (calls : ∀ call a w
      (hit : Selection.LiveBook.PublishCall (i.actionValidators d check book) book key s t call a w),
      NU8LocalAction.CallFrame d check i book call a w hit.returns)
    (history : JointHistoricalLaws (book := book) i laws boundary)
    (openings : SelectedOpeningLaws boundary (i.actionValidators d check book) (actionSelectedReader laws.modern))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (success : result.status = .published)
    (closed : Closed d path) (frames : ActionVisitFrames (vs ++ actionPublishVisits d i check book key s))
    (remaining : OwnerContinues d t d.last)
    (safe : ¬ TranscriptBad (Publication.events (.selection book key result))) :
    NU8LocalAction.SelectionValid d check m book key result ∧
    SelectedMonetary (i.actionValidators d check book) book key result current ∧
    ∃ cs, ActionVisitCharges d check (vs ++ actionPublishVisits d i check book key s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨_,selected,eligible⟩ :=
    selectedPublication (actionSelectionLaws laws history openings) current contenders ran success safe
  rcases i with ⟨old,log,memo,budget⟩
  exact ⟨prior.authorized log budget frame ran laws calls success safe,⟨selected,eligible⟩,
    (prior.publish log budget frame ran laws calls).charges closed frames remaining⟩

/-- Cancelled/rejected work can leave the monetary spine unchanged and still
consume real owner tickets. The same closed owner accounts for retries;
starting a different branch or crossing NU8 does not reset its coordinates. -/
theorem chargedRefusal {d m root p past initial choice authority historic c xs u s t vs keys inputs out recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Lean.Json))
    (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
    (refused : out.failure ≠ none)
    (incumbent : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (closed : Closed d path) (frames : VisitFrames (vs ++ switchVisits d log c keys inputs s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last)) :
    Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live) ∧
    ∃ cs, VisitCharges d (vs ++ switchVisits d log c keys inputs s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨seen,trace⟩ := LivePath.switch_trace ran
  have same := trace.refusal refused
  obtain ⟨_,execution⟩ := prior.refusedSwitch log ran refused
  exact ⟨⟨same.symm ▸ incumbent⟩,execution.charges closed frames remaining⟩

/-- A jointly authorized refusal discards the speculative monetary path
but not the visits on the actual owner. The returned controller and
execution can be used to continue without resetting the owner's budget. -/
theorem chargedActionRefusal {d check m root old memo p past initial choice authority historic c xs u s t vs keys inputs out recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs) (log : IO.Ref (Array Lean.Json))
    (ran : Retained.switchM (actionCheck d check log) c keys inputs s = .ok out t)
    (laws : NU8LocalAction.Exchanges d.providers check m) (refused : out.failure ≠ none)
    (incumbent : RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority
      (historic := historic) c.active recent live)
    (closed : Closed d path) (frames : ActionVisitFrames (vs ++ workerSwitchVisits d (ActionWorker d check) log c keys inputs s))
    (remaining : OwnerContinues d t d.last) :
    out.published.active = c.active ∧
    Nonempty (RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority
      (historic := historic) out.published.active recent live) ∧
    LocalExecution d check m root old memo (.acceptance out.published) xs u t
      (vs ++ workerSwitchVisits d (ActionWorker d check) log c keys inputs s) ∧
    ∃ cs, ActionVisitCharges d check (vs ++ workerSwitchVisits d (ActionWorker d check) log c keys inputs s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨same,execution⟩ := prior.refusedSwitch log ran laws refused
  exact ⟨same,⟨same.symm ▸ incumbent⟩,execution,execution.charges closed frames remaining⟩

/-- A healthy joint-local replacement starts from the actual controller
returned by refusal, with its unchanged opening spine and advanced owner.
Both command traces survive in the cumulative charges. -/
theorem chargedActionRetry {d check m root old memo p past initial choice authority historic c xs u s v w t vs
    failedKeys failedInputs failed retryKeys retryInputs accepted recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs)
    (log : IO.Ref (Array Lean.Json))
    (first : Retained.switchM (actionCheck d check log) c failedKeys failedInputs s = .ok failed v)
    (refused : failed.failure ≠ none) (between : OwnerContinues d v w)
    (retry : Retained.switchM (actionCheck d check log) failed.published retryKeys retryInputs w = .ok accepted t)
    (success : accepted.failure = none)
    (laws : NU8LocalAction.Exchanges d.providers check m)
    (reached : ∀ hit ∈ (LivePath.switch_trace retry).choose, ActionInterpreted (d := d) hit.returned)
    (incumbent : RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority
      (historic := historic) c.active recent live)
    (openings : ∀ hit ∈ (LivePath.switch_trace retry).choose,
      AcceptedOpeningLaws (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority hit.ready
        (actionWorkerSource (session := d.handle.session) (traces := log) ⟨hit.before,hit.after,hit.returned⟩ laws))
    (safe : ¬ TranscriptBad (LivePath.batch accepted.published.active))
    (closed : Closed d path)
    (frames : ActionVisitFrames ((vs ++ workerSwitchVisits d (ActionWorker d check) log c failedKeys failedInputs s) ++
      workerSwitchVisits d (ActionWorker d check) log failed.published retryKeys retryInputs w))
    (remaining : OwnerContinues d t d.last) :
    failed.published.active = c.active ∧
    Nonempty (RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority
      (historic := historic) failed.published.active recent live) ∧
    (∃ next opened, Nonempty (RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice
      authority (historic := historic) accepted.published.active next opened)) ∧
    NU8LocalAction.AcceptanceValid d check m root accepted.published.active ∧
    (∃ cs, ActionVisitCharges d check ((vs ++ workerSwitchVisits d (ActionWorker d check) log c failedKeys failedInputs s) ++
        workerSwitchVisits d (ActionWorker d check) log failed.published retryKeys retryInputs w) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request) ∧
    ∃ cs₁ cs₂,
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) log c failedKeys failedInputs s) cs₁ ∧
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) log failed.published retryKeys retryInputs w) cs₂ ∧
      ∀ a ∈ cs₁, ∀ b ∈ cs₂, a.ticket.sequence < b.ticket.sequence := by
  obtain ⟨same,refusal⟩ := prior.refusedSwitch log first laws refused
  have kept : RetainedOpenings (NU8LocalAction.selectedMeaning d.providers check m) p past initial choice authority
      (historic := historic) failed.published.active recent live := same.symm ▸ incumbent
  have finished := (refusal.gap between).change log retry laws reached
  have valid := (finished.supported (x := .acceptance accepted.published) (by simp [issued,success])).2 safe
  obtain ⟨firstCharges,retryCharges,chargedFirst,chargedRetry,ordered,_⟩ :=
    NU8LocalAction.action_retry_charges (check := check) closed
      (worker_switch_timeline d (worker := ActionWorker d check) first)
      (fun visit mem => frames visit (List.mem_append_left _ (List.mem_append_right _ mem)))
      between (worker_switch_timeline d (worker := ActionWorker d check) retry)
      (fun visit mem => frames visit (List.mem_append_right _ mem)) remaining
  exact ⟨same,⟨kept⟩,actionAcceptance (LivePath.switch_trace retry).choose_spec kept laws openings safe,valid,
    finished.charges closed frames remaining,firstCharges,retryCharges,chargedFirst,chargedRetry,ordered⟩

end Zcash.Runtime.NU8MonetaryPublication
