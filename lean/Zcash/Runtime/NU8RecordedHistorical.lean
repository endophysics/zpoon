module

public import Zcash.Runtime.NU8MeasuredSpool
public import Zcash.Runtime.NU8LocalActionSelected
import all Zcash.Runtime.NU8LocalActionSelected
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.Historical.NoteTree
import all Init.System.IO
import all Init.System.ST

public section
namespace Zcash.Runtime.NU8Capacity.Selection
open Lean Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Chain.Historical Zcash.Runtime.Historical ReportRefinement

abbrev TraceCell := Option (IO.Ref (Array Json))

@[expose] def allocateTrace (enabled : Bool) : IO TraceCell :=
  if enabled then some <$> (IO.mkRef #[] : IO (IO.Ref (Array Json))) else pure none

/-- The selected historical checker starts only after these allocations.
The two optional cells are owned by this attempt, not the next replay edge. -/
structure HistoricalStart (s : World) (memo pedersen : Bool) (a b : TraceCell) (u : World) : Prop where
  entered : ∃ traces t v,
    (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) s = .ok traces t ∧
    allocateTrace memo t = .ok a v ∧ allocateTrace pedersen v = .ok b u

private theorem capture {act : IO α} {s : World} {P : α → World → Prop} (h : At act s P) :
    At act s (fun a t => act s = .ok a t ∧ P a t) :=
  let ⟨a,t,ran,post⟩ := h
  ⟨a,t,ran,ran,post⟩

private theorem allocateTrace_live {live : World → Prop} (refs : NU8AttemptCapacity.References live)
    (enabled : Bool) (s : World) (initial : live s) : At (allocateTrace enabled) s (fun _ t => live t) := by
  cases enabled
  · exact At.pure initial
  · obtain ⟨r,t,ran,done⟩ := refs.alloc (#[] : Array Json) s initial
    refine ⟨some r,t,?_,done⟩
    change EST.bind (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) (fun x => EST.pure (some x)) s = _
    simp only [EST.bind,ran,EST.pure]

abbrev HistoricalAttempt (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (action : NU8AttemptCapacity.Action) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (budget : Nat) (c : Branch.Controller) (x : Branch.Candidate) (a b : TraceCell) :=
  BranchProbe.attemptWith {old with localSapling := p.localSapling} budget
    (NU8LocalAction.historicalTrees memo p.localPedersen a b) false (action.map NU8Acceptance.historicalAction) c x

/-- A deadline check belongs to the actual emitted diagnostic, after the
legacy turn and both optional reads. It is not a second validation. -/
def HistoricalConfirmation (live : World → Prop) (s : World) (supervisor : NoteTree.Supervision) : Prop :=
  ∀ log t, (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) s = .ok log t →
    ∀ row u v, (log.modify (·.push row) : IO Unit) u = .ok () v → live v →
      ∃ readAt, (supervisor.broken.get : IO Bool) v = .ok false readAt ∧ live readAt

def historicalPreparation (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (action : NU8AttemptCapacity.Action) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (budget session : Nat) (c : Branch.Controller) (x : Branch.Candidate) :=
  NU8Selection.observedHistoricalPrepare old p action id (fun _ => none) memo budget session c x

private theorem logged {live : World → Prop} (refs : NU8AttemptCapacity.References live)
    {s t : World} {log : IO.Ref (Array Json)} {supervisor : NoteTree.Supervision}
    (confirm : HistoricalConfirmation live s supervisor)
    (first : (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) s = .ok log t)
    (owns : refs.owns log) (row : Json) (u : World) (current : live u) :
    At (log.modify (·.push row) : IO Unit) u (fun _ v => live v ∧ At supervisor.confirm v (fun _ z => live z)) := by
  obtain ⟨⟨⟩,v,wrote,hv⟩ := refs.modify log (·.push row) owns u current
  obtain ⟨z,read,hz⟩ := confirm log t first row u v wrote hv
  exact ⟨(),v,wrote,hv,(),z,confirm_healthy read,hz⟩

set_option maxHeartbeats 1000000 in
/-- Both tree policies and the selected local proof mode run on the original
parent. Only read/write effects on our trace refs and the healthy supervisor
are required in addition to delivery of the reached historical turn. -/
theorem prepared_historical {old : BranchProbe.Providers} {p : NU8Acceptance.Providers} {action}
    {memo : Option (IO.Ref ProtocolSinsemilla.Memo)} {budget session c x s supervisor live}
    {post : Except Branch.Failure (Branch.Checked c x) → Prop}
    (compatibility : old.execution = none)
    (ready : old.sapling.supervision = some supervisor) (refs : NU8AttemptCapacity.References live)
    (confirm : HistoricalConfirmation live s supervisor)
    (deliver : ∀ a b u, HistoricalStart s memo.isSome p.localPedersen a b u → live u →
      At (HistoricalAttempt old p action memo budget c x a b) u (fun r t => live t ∧ post r))
    (initial : live s) :
    At (historicalPreparation old p action memo budget session c x) s (fun pair t => live t ∧ post pair.1) := by
  unfold historicalPreparation NU8Selection.observedHistoricalPrepare
  apply (capture (refs.allocOwned (#[] : Array Json) s initial)).bind
  intro log t ⟨first,owns,ht⟩
  refine At.bind (p := fun r u => live u ∧ post r) ?_ ?_
  · simp only [NU8Selection.authorizedValidators, NU8Selection.validators, compatibility,
      NU8Selection.withTree, ready]
    refine At.bind (p := fun r u => post r ∧ At supervisor.confirm u (fun _ v => live v)) ?_ ?_
    · have firstTrace := capture (allocateTrace_live refs memo.isSome t ht)
      by_cases ha : memo.isSome <;> simp only [allocateTrace,ha,↓reduceIte] at firstTrace ⊢
      all_goals
        apply firstTrace.bind
        intro a v ⟨allocA,hv⟩
        have secondTrace := capture (allocateTrace_live refs p.localPedersen v hv)
        by_cases hb : p.localPedersen <;> simp only [allocateTrace,hb,↓reduceIte] at secondTrace ⊢
      all_goals
        apply secondTrace.bind
        intro b w ⟨allocB,hw⟩
        have start : HistoricalStart s memo.isSome p.localPedersen a b w :=
          ⟨log,t,v,first,by simpa only [allocateTrace,ha,↓reduceIte] using allocA,
            by simpa only [allocateTrace,hb,↓reduceIte] using allocB⟩
        have checked := deliver a b w start hw
        simp only [HistoricalAttempt, NU8LocalAction.historicalTrees, NU8PedersenHistorical.selectedTrees,
          hb, compatibility, ↓reduceIte] at checked
        apply checked.bind
        intro result y ⟨hy,valid⟩
        cases a <;> cases b
      all_goals
        try (apply (refs.read _ _ hy).bind; intro _ _ hy)
        apply (At.pure (post := fun _ v => live v) hy).bind
        intro fields z hz
        try (apply (refs.read _ _ hz).bind; intro _ _ hz)
        apply (At.pure (post := fun _ v => live v) hz).bind
        intro fields k hk
        apply (logged refs confirm first owns _ k hk).bind
        exact fun _ _ h => At.pure ⟨valid,h.2⟩
    · intro result u ⟨valid,confirmed⟩
      exact confirmed.bind fun _ _ h => At.pure ⟨h,valid⟩
  · intro result u ⟨hu,valid⟩
    exact (refs.read log u hu).bind fun _ _ h => At.pure ⟨h,valid⟩

/-- The selected historical recorder owns only its diagnostic cell. It
does not open a native stream, confirm a supervisor, or allocate the
compatibility tree captures. -/
theorem prepared_local_historical {old : BranchProbe.Providers} {p : NU8Acceptance.Providers} {action config}
    {memo : Option (IO.Ref ProtocolSinsemilla.Memo)} {budget session c x s live}
    {post : Except Branch.Failure (Branch.Checked c x) → Prop}
    (selected : old.execution = some config) (refs : NU8AttemptCapacity.References live)
    (deliver : ∀ t, (∃ rows, (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) s = .ok rows t) →
      live t → At (BranchProbe.attemptWith old budget id true (action.map NU8Acceptance.historicalAction) c x) t
        (fun r u => live u ∧ post r))
    (initial : live s) :
    At (historicalPreparation old p action memo budget session c x) s (fun pair t => live t ∧ post pair.1) := by
  unfold historicalPreparation NU8Selection.observedHistoricalPrepare
  apply (capture (refs.allocOwned (#[] : Array Json) s initial)).bind
  intro log t ⟨ran,owner,ht⟩
  apply At.bind (p := fun r u => live u ∧ post r)
  · simp only [NU8Selection.authorizedValidators, NU8Selection.validators, selected, NU8Selection.historicalLocal]
    apply (deliver t ⟨log,ran⟩ ht).bind
    intro result u ⟨hu,valid⟩
    exact (refs.modify log _ owner u hu).bind fun _ _ h => At.pure ⟨h,valid⟩
  · intro result u ⟨hu,valid⟩
    exact (refs.read log u hu).bind fun _ _ h => At.pure ⟨h,valid⟩

/-- Charge the row cut that belongs to this historical owner. A missing
spool append is never reinterpreted as a successful candidate. -/
theorem reached_historical {old p action attempts memo budget session c x s host live}
    {post : Except Branch.Failure (Branch.Checked c x) → Prop}
    (prepared : At (historicalPreparation old p action memo budget session c x) s
      (fun pair t => live t ∧ post pair.1))
    (spool : ModernSpool live attempts (historicalPreparation old p action memo budget session c x) s host) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).historical session c x) s
      (fun result t => live t ∧ post result) := by
  simp only [recordedValidators,NU8Selection.observedValidators]
  apply (capture prepared).bind
  intro ⟨result,row⟩ u ⟨reached,active,valid⟩
  obtain ⟨cut,observed,bytes,read,measured,reserve⟩ := spool.reserve result row u reached active
  obtain ⟨v,wrote⟩ := attempts_record_available
    (spool.append result row u reached active cut observed bytes read measured reserve)
  refine At.bind (p := fun saved t => saved = true ∧ t = v) ⟨true,v,wrote,rfl,rfl⟩ ?_
  intro saved t ⟨hs,ht⟩
  subst saved t
  exact At.pure ⟨spool.after result row u v reached active wrote,valid⟩

end Zcash.Runtime.NU8Capacity.Selection
