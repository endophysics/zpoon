module

public import Zcash.Runtime.NU8CapacityReplay
public import Zcash.Runtime.NU8PublicationWork
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection

private theorem replay_tariff_cons {m} {v : Validators IO} {c x xs n s price envelope}
    {live : World → Prop} {after : Checked c x → Prop}
    {nextNeed : Checked c x → World → Vector}
    (allowed : EdgeAllowance m c x price) (bound : ∀ ok t, Covers envelope (nextNeed ok t))
    (returned : At (checkM v c x) s (fun r t => live t ∧ match r with
      | .error _ => True | .ok ok => after ok))
    (tail : ∀ ok t, checkM v c x s = .ok (.ok ok) t → after ok → live t →
      At (rebuildM v (install ok) (n + 1) xs) t (fun r u => live u ∧ ∃ parents cost,
        ReplayTariff m v (install ok) xs (n + 1) t r u (nextNeed ok t) parents cost)) :
    At (rebuildM v c n (x :: xs)) s (fun r t => live t ∧ ∃ parents cost,
      ReplayTariff m v c (x :: xs) n s r t (serial price envelope) parents cost) := by
  obtain ⟨src,projection,head⟩ := allowed
  obtain ⟨r,t,ran,active,post⟩ := returned
  cases r with
  | error e =>
    have priced := ReplayTariff.failure (m := m) (xs := xs) (n := n) ran projection
      (fun axis => (head axis).trans (left price envelope (.work axis)))
    exact ⟨_,t,priced.rebuild,active,_,_,priced⟩
  | ok ok =>
    obtain ⟨out,u,_,liveOut,parents,cost,reached⟩ := tail ok t ran post active
    have priced := ReplayTariff.next ok ran projection head (bound ok t) reached
    exact ⟨out,u,priced.rebuild,liveOut,_,_,priced⟩

/-- Read the dispatch budget of a real itinerary. The return laws may
accept a refusal: only a successful check needs its independent `after`
fact to advance the itinerary. A failed suffix requires no later delivery. -/
theorem Itinerary.replay_tariff {m v past supply c xs s demand n host} {live : World → Prop}
    (path : Itinerary v past supply c xs s demand)
    (cover : Covers host demand) (initial : live s)
    (pastAllowance : ∀ c x s price after, route c.active.image = .ok .historical →
      past c x s price after → EdgeAllowance m c x price)
    (modernAllowance : ∀ c x s price after,
      (route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern) →
      x.block.receipts.isEmpty = true → supply c x s price after → EdgeAllowance m c x price)
    (applyPast : ∀ c x s price after, route c.active.image = .ok .historical → past c x s price after →
      live s → Covers host price → At (checkM v c x) s (fun r t => live t ∧ match r with
        | .error _ => True | .ok ok => after ok.image.past))
    (applyModern : ∀ c x s price after,
      (route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern) →
      x.block.receipts.isEmpty = true → supply c x s price after → live s → Covers host price →
      At (checkM v c x) s (fun r t => live t ∧ match r with
        | .error _ => True | .ok ok => after ok.image.phase.view)) :
    At (rebuildM v c n xs) s (fun r t => live t ∧ ∃ parents cost,
      ReplayTariff m v c xs n s r t demand parents cost) := by
  induction path generalizing n with
  | done => exact ⟨.ok _,_,(ReplayTariff.done (m := m)).rebuild,initial,[],_,.done⟩
  | historical lane source nextNeed bound tail ih =>
    exact replay_tariff_cons (pastAllowance _ _ _ _ _ lane source) bound
      (applyPast _ _ _ _ _ lane source initial (cover.trans (left _ _)))
      (fun ok t ran after liveNext => ih ok t ran after (cover.trans ((right _ _).trans (bound ok t))) liveNext)
  | step lane empty source nextNeed bound tail ih =>
    exact replay_tariff_cons (modernAllowance _ _ _ _ _ lane empty source) bound
      (applyModern _ _ _ _ _ lane empty source initial (cover.trans (left _ _)))
      (fun ok t ran after liveNext => ih ok t ran after (cover.trans ((right _ _).trans (bound ok t))) liveNext)

/-- This is the same stopped replay used by the incumbent-preserving
publication theorem. In particular, tariff evidence cannot manufacture a
failed call simply by selecting fewer source parents. -/
theorem ReplayTariff.stopped {m v c xs n s t stop demand parents cost}
    (priced : ReplayTariff m v c xs n s (.error stop) t demand parents cost) :
    Stopped Controller.generation (checkM v) (@install) c xs n s t stop := by
  generalize eq : Except.error stop = result at priced
  induction priced with
  | done => cases eq
  | failure ran _ _ => cases eq; exact .here ran
  | next ok ran _ _ _ _ ih => exact .next ok ran (ih eq)

/-- Read back the tariff from the exact published result. This runs neither
replay nor settlement again; the final world is the replay's return world. -/
theorem publication_replay_tariff {m v book tip key base s demand} {live : World → Prop}
    (winner : nominate book = .ok tip) (owner : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (priced : At (rebuildM v ⟨base,book.current.generation,book.current.session⟩ 0
      (replacement book.current.active tip.path)) s (fun r t => live t ∧ ∃ parents cost,
        ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
          (replacement book.current.active tip.path) 0 s r t demand parents cost)) :
    At (publishM v book key) s (fun published t => live t ∧ ∃ r parents cost,
      ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
        (replacement book.current.active tip.path) 0 s r t demand parents cost ∧
      published = finish book tip (settle book.current (replacement book.current.active tip.path).length r)) := by
  obtain ⟨r,t,ran,active,parents,cost,reached⟩ := priced
  refine ⟨_,t,?_,active,r,parents,cost,reached,rfl⟩
  simp only [publishM,winner,owner,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut]
  exact bind_run (bind_run ran rfl) rfl

/-- The selected result's cleanup uses successful private progress, while
the validator allowance still includes a refused dispatch, if any. -/
theorem publication_replay_covered {m v line book tip base s r t demand parents cost host}
    (cover : Covers host (publicationNeed line book tip demand))
    (priced : ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
      (replacement book.current.active tip.path) 0 s r t demand parents cost)
    (axis : Resources.Attempt.UnitOfWork) :
    let published := finish book tip (settle book.current (replacement book.current.active tip.path).length r)
    administrationAt book tip published.progress axis + cost axis ≤ host (.work axis) := by
  have covered := publication_prefix_covered cover priced axis
  cases r with
  | error stop => exact covered
  | ok out =>
    dsimp only [settle,Zcash.Chain.Retained.settle,finish]
    split <;> split <;> exact covered

end Zcash.Runtime.NU8Capacity.Selection
