module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Selection.Exec
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Experimental.NU8.Selection.Atomic

@[expose] public section
namespace Zcash.Experimental.NU8.Selection

open Acceptance

/-- The nonempty arm advances from the actual checked predecessor and installs
that very typed certificate before the next original source is validated. -/
inductive Replayed {C X : Type} {ReadyAt : C → X → Type}
    (install : {c : C} → {x : X} → ReadyAt c x → C)
    (effect : ∀ c x, ReadyAt c x → Prop) : C → List X → C → Prop
  | nil : Replayed install effect c [] c
  | cons {c x xs child} (checked : ReadyAt c x) : effect c x checked →
      Replayed install effect (install checked) xs child → Replayed install effect c (x :: xs) child

theorem Replayed.consequence {C X : Type} {ReadyAt : C → X → Type}
    {install : {c : C} → {x : X} → ReadyAt c x → C} {p q : ∀ c x, ReadyAt c x → Prop}
    {c xs child} (h : Replayed install p c xs child)
    (rule : ∀ c x r, p c x r → q c x r) : Replayed install q c xs child := by
  induction h with
  | nil => exact .nil
  | cons ready effect _ ih => exact .cons ready (rule _ _ _ effect) ih

theorem rebuildIO {C X E : Type} {ReadyAt : C → X → Type} {generation : C → Nat}
    {check : (c : C) → (x : X) → IO (Except E (ReadyAt c x))}
    {install : {c : C} → {x : X} → ReadyAt c x → C} {c n xs after s t}
    (run : Zcash.Chain.Retained.rebuildM generation check install c n xs s = .ok (.ok after) t) :
    Replayed install (fun c x r => Returned (check c x) (.ok r)) c xs after := by
  induction xs generalizing c n s t after with
  | nil => simp only [Zcash.Chain.Retained.rebuildM] at run; cases run; exact .nil
  | cons x xs ih =>
    rw [Zcash.Chain.Retained.rebuildM] at run
    obtain ⟨step,u,checked,rest⟩ := returned_bind run
    cases step with
    | error e => cases rest
    | ok ready => exact .cons ready ⟨s,u,checked⟩ (ih rest)

/-- Exact execution of the mixed selector's per-edge validator, with the
activation/modern proof attached to the same `Ready` retained in `Image`. -/
inductive ObservedEdge (v : Validators IO) (c : Controller) (x : Request) : Image → Prop
  | historical (ok : Zcash.Chain.Historical.Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      ObservedEdge v c x ⟨(Zcash.Chain.Historical.Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (checked : Returned (v.modern c.session (modernScope c x)) (.ok ok)) :
      ObservedEdge v c x (extend c.active.image c.generation x.block.source ok)

theorem observed_edge {v c x next} (h : Returned (checkM v c x) (.ok next)) : ObservedEdge v c x next.image := by
  obtain ⟨s,t,ran⟩ := h
  cases lane : route c.active.image with
  | error e => simp only [checkM,lane] at ran; cases ran
  | ok stage =>
    cases stage with
    | historical =>
      simp only [checkM,lane] at ran
      obtain ⟨out,u,checked,after⟩ := returned_bind ran
      cases out with
      | error e => cases after
      | ok ready => cases after; exact .historical ready lane ⟨s,_,checked⟩
    | activation | modern =>
      by_cases empty : x.block.receipts.isEmpty = true
      · simp only [checkM,lane,empty,↓reduceIte] at ran
        obtain ⟨out,u,checked,after⟩ := returned_bind ran
        cases out with
        | error e => cases after
        | ok ready => cases after; exact .modern ready (by simp [lane]) empty ⟨s,_,checked⟩
      · simp only [checkM,lane,empty] at ran
        cases ran

theorem switchIO {v : Validators IO} {c keys xs out s t}
    (ran : switchM v c keys xs s = .ok out t) (success : out.failure = none) :
    ∃ base next, rewind c.session c.generation c.active keys = .ok base ∧
      Replayed (@install) (fun c x ok => ObservedEdge v c x ok.image) ⟨base,c.generation,c.session⟩ xs next ∧
      out.published = (if xs.isEmpty then retire next else next) ∧ out.progress = xs.length := by
  unfold switchM Zcash.Chain.Retained.switchM at ran
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp only [cut] at ran; cases ran; cases success
  | ok base =>
    simp only [cut] at ran
    obtain ⟨outcome,u,replayed,settled⟩ := returned_bind ran
    cases outcome with
    | error e => cases settled; cases success
    | ok next =>
      have work := rebuildIO (show rebuildM v ⟨base,c.generation,c.session⟩ 0 xs s = .ok (.ok next) u from replayed)
      cases settled
      exact ⟨base,next,rfl,work.consequence (fun _ _ _ h => observed_edge h),by cases xs <;> rfl,rfl⟩

/-- The actual endpoint rechecks the entire freshly selected suffix from its
rewound occurrence, and publishes only the controller reached by that replay.
The selected input sequence and consensus image also match the winning ticket. -/
theorem publishIO {v : Validators IO} {book key result s t}
    (ran : publishM v book key s = .ok result t) (success : result.status = .published) :
    ∃ tip base next, nominate book = .ok tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => ObservedEdge v c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
      result.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches result.book.current.active tip.path ∧ result.progress = (replacement book.current.active tip.path).length := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; cases success
  | ok tip =>
    by_cases own : key = ticket book tip
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      obtain ⟨failure,matched,bookEq⟩ := Atomic.finish_success success
      obtain ⟨base,next,cut,replayed,installed,n⟩ := switchIO switched failure
      have current := congrArg Book.current bookEq
      refine ⟨tip,base,next,rfl,own,cut,replayed,current.trans installed,?_,?_⟩
      · rwa [current]
      · simp [finish,failure,matched,n]
    · simp only [picked,own,↓reduceIte] at ran; cases ran; cases success

end Zcash.Experimental.NU8.Selection
