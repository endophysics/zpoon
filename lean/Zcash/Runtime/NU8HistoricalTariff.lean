module

public import Zcash.Experimental.NU8.Resources.RouteCapacity
public import Zcash.Runtime.NU8CapacityIO
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection

/-- The opaque historical validator has only the established dispatch tariff.
Its source bytes are the original input, not a rendered provider request. -/
def historicalTariff (x : Request) : Vector
  | .work .historicalChecks => 1
  | .work .sourceBytes => x.block.source.raw.size
  | _ => 0

@[simp] theorem historical_allowance {m c x src}
    (lane : route c.active.image = .ok .historical) (axis : Attempt.UnitOfWork) :
    Replacement.allowance m c x src axis = historicalTariff x (.work axis) := by
  cases axis <;> simp [Replacement.allowance,Replacement.dispatch,lane,historicalTariff]

@[simp] theorem historical_price {m} (meter : Replacement.Host m) {c x}
    (lane : route c.active.image = .ok .historical) (axis : Attempt.UnitOfWork) :
    Replacement.price meter c x axis = historicalTariff x (.work axis) := by
  cases axis <;> simp [Replacement.price,Replacement.dispatch,lane,historicalTariff]

theorem historical_allowance_covered {m c x price src}
    (lane : route c.active.image = .ok .historical) (room : Covers price (historicalTariff x))
    (axis : Attempt.UnitOfWork) :
    Replacement.allowance m c x src axis ≤ price (.work axis) := by
  rw [historical_allowance lane]
  exact room (.work axis)

theorem modern_allowance_covered {m c x price src}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (room : Covers price (attempt m (modernScope c x) src)) (axis : Attempt.UnitOfWork) :
    Replacement.allowance m c x src axis ≤ price (.work axis) := by
  rcases lane with lane | lane <;>
    simpa only [Replacement.allowance,Replacement.dispatch,lane,empty,↓reduceIte,attempt]
      using room (.work axis)

/-- A reached modern dispatch reserves the resolved candidate's exact
prepared view. Failure after resolution does not remove that requirement. -/
def Projection (m : Meaning) (c : Controller) (x : Request) (src : Option Policy.Prepared) : Prop :=
  (route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern) →
  x.block.receipts.isEmpty = true →
  ∀ candidate, Economics.staged (Digest.send m.sha) (modernScope c x) = .ok candidate →
    src = some candidate.prepared

namespace Projection

theorem historical {m c x src} (lane : route c.active.image = .ok .historical) :
    Projection m c x src := by
  intro modern
  rcases modern with h | h <;> simp [lane] at h

theorem modern {m c x i} (source : PreparedSource m (modernScope c x) i) :
    Projection m c x (some (i.view (modernScope c x))) :=
  fun _ _ => Attempt.source_projection source

theorem unresolved {m c x e}
    (failed : Economics.staged (Digest.send m.sha) (modernScope c x) = .error e) :
    Projection m c x none := by
  intro _ _ candidate reached
  rw [failed] at reached
  contradiction

/-- After resolution the reserve includes a header exchange, whether or
not the header provider returns successfully. -/
theorem headers {m c x src candidate} (projected : Projection m c x src)
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (resolved : Economics.staged (Digest.send m.sha) (modernScope c x) = .ok candidate) :
    1 ≤ Replacement.allowance m c x src .headerExchanges := by
  have source := projected lane empty candidate resolved
  rcases lane with lane | lane <;>
    simp only [Replacement.allowance,Replacement.dispatch,lane,empty,↓reduceIte,source,
      Attempt.budget,Attempt.laterBudget,Attempt.add,Attempt.preparation,Attempt.scripts,
      Attempt.opening,Nat.zero_add] <;> exact Nat.le_add_right ..

end Projection

/-- Source-projected dispatch allowance contained in the reached edge's
resource vector. This is independent of whether the validator succeeds. -/
def EdgeAllowance (m : Meaning) (c : Controller) (x : Request) (price : Vector) : Prop :=
  ∃ src, Projection m c x src ∧ ∀ axis, Replacement.allowance m c x src axis ≤ price (.work axis)

theorem EdgeAllowance.historical {m c x price}
    (lane : route c.active.image = .ok .historical) (room : Covers price (historicalTariff x)) :
    EdgeAllowance m c x price :=
  ⟨none, Projection.historical lane, historical_allowance_covered lane room⟩

theorem EdgeAllowance.modern {m c x price src}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true) (projected : Projection m c x src)
    (room : Covers price (attempt m (modernScope c x) src)) :
    EdgeAllowance m c x price :=
  ⟨src, projected, modern_allowance_covered lane empty room⟩

/-- The source budget for exactly the calls reached by the real replay.
Each successful call supplies the next controller and world; the failed
call has an allowance too but has neither an installed child nor a tail.
The cost index is a source reserve, not a measurement of opaque IO work. -/
inductive ReplayTariff (m : Meaning) (v : Validators IO) :
    Controller → List Request → Nat → World → Except Stop Controller → World →
    Vector → List Replacement.Parent → Attempt.Cost → Prop where
  | done {c n s} : ReplayTariff m v c [] n s (.ok c) s zero [] Attempt.zero
  | failure {c x xs n s t e demand src}
      (ran : checkM v c x s = .ok (.error e) t)
      (projection : Projection m c x src)
      (funded : ∀ axis, Replacement.allowance m c x src axis ≤ demand (.work axis)) :
      ReplayTariff m v c (x :: xs) n s (.error ⟨e,n,c.generation⟩) t demand [(c,src)]
        (Replacement.allowance m c x src)
  | next {c x xs n s u t result price envelope nextNeed src parents cost}
      (ok : Checked c x) (ran : checkM v c x s = .ok (.ok ok) u)
      (projection : Projection m c x src)
      (funded : ∀ axis, Replacement.allowance m c x src axis ≤ price (.work axis))
      (bound : Covers envelope nextNeed)
      (tail : ReplayTariff m v (install ok) xs (n + 1) u result t nextNeed parents cost) :
      ReplayTariff m v c (x :: xs) n s result t (serial price envelope) ((c,src) :: parents)
        (Attempt.add (Replacement.allowance m c x src) cost)

namespace ReplayTariff

variable {m : Meaning} {v : Validators IO} {c : Controller} {xs : List Request}
  {n : Nat} {s t : World} {result : Except Stop Controller} {demand : Vector}
  {parents : List Replacement.Parent} {cost : Attempt.Cost}

theorem head_projection {x src}
    (priced : ReplayTariff m v c (x :: xs) n s result t demand ((c,src) :: parents) cost) :
    Projection m c x src := by
  cases priced with
  | failure _ projection _ => exact projection
  | next _ _ projection _ _ _ => exact projection

/-- `Replacement.budget` stops at the last projected parent. The unvisited
suffix needs neither a parent projection nor a new dispatch reserve. -/
theorem budget (priced : ReplayTariff m v c xs n s result t demand parents cost)
    (meter : Replacement.Host m) : Replacement.budget meter xs parents = cost := by
  induction priced with
  | done => rfl
  | @failure c x xs n s t e demand src ran projection funded =>
    cases xs <;> exact funext fun _ => Nat.add_zero _
  | next _ _ _ _ _ _ ih => rw [Replacement.budget,ih]

theorem covered (priced : ReplayTariff m v c xs n s result t demand parents cost)
    (axis : Attempt.UnitOfWork) : cost axis ≤ demand (.work axis) := by
  induction priced with
  | done => exact Nat.le_refl _
  | failure _ _ funded => exact funded axis
  | next _ _ _ funded bound _ ih =>
    exact Nat.add_le_add (funded axis) (ih.trans (bound (.work axis)))

theorem budget_covered (priced : ReplayTariff m v c xs n s result t demand parents cost)
    (meter : Replacement.Host m) (axis : Attempt.UnitOfWork) :
    Replacement.budget meter xs parents axis ≤ demand (.work axis) := by
  rw [priced.budget meter]
  exact priced.covered axis

theorem rebuild (priced : ReplayTariff m v c xs n s result t demand parents cost) :
    rebuildM v c n xs s = .ok result t := by
  induction priced with
  | done => rfl
  | failure ran _ _ =>
    simp only [rebuildM,Zcash.Chain.Retained.rebuildM]
    exact bind_run ran rfl
  | next _ ran _ _ _ _ ih =>
    simp only [rebuildM,Zcash.Chain.Retained.rebuildM] at ih ⊢
    exact bind_run ran ih

/-- Success prices the whole list. Refusal adds the failed occurrence to
private progress, even if progress is zero. -/
theorem length (priced : ReplayTariff m v c xs n s result t demand parents cost) :
    parents.length ≤ xs.length ∧ match result with
    | .ok _ => parents.length = xs.length
    | .error stop => n + parents.length = stop.progress + 1 := by
  induction priced with
  | done => simp
  | failure => simp
  | @next c x xs n s u t result price envelope nextNeed src parents cost ok ran projection funded bound tail ih =>
    refine ⟨Nat.succ_le_succ ih.1, ?_⟩
    cases result <;> simp only [List.length_cons] at * <;> omega

/-- A refusal at the first historical dispatch pays one invocation and the
original source length, regardless of what remains in the unopened suffix. -/
theorem historical_failure {x e} {spool : Vector}
    (lane : route c.active.image = .ok .historical)
    (ran : checkM v c x s = .ok (.error e) t) :
    ReplayTariff m v c (x :: xs) n s (.error ⟨e,n,c.generation⟩) t
      (serial spool (historicalTariff x)) [(c,none)] (Replacement.allowance m c x none) :=
  .failure ran (Projection.historical lane) (historical_allowance_covered lane (right _ _))

/-- A refused modern dispatch is priced from its own source preflight,
without a successful return or a preflight for the unopened suffix. -/
theorem modern_failure {x e price i}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (source : PreparedSource m (modernScope c x) i)
    (room : Covers price (attempt m (modernScope c x) (some (i.view (modernScope c x)))))
    (ran : checkM v c x s = .ok (.error e) t) :
    ReplayTariff m v c (x :: xs) n s (.error ⟨e,n,c.generation⟩) t
      price [(c,some (i.view (modernScope c x)))]
      (Replacement.allowance m c x (some (i.view (modernScope c x)))) :=
  .failure ran (Projection.modern source) (modern_allowance_covered lane empty room)

/-- A one-edge success has no terminal validator reserve. -/
theorem single {x price src} (ok : Checked c x)
    (ran : checkM v c x s = .ok (.ok ok) t)
    (projection : Projection m c x src)
    (head : ∀ axis, Replacement.allowance m c x src axis ≤ price (.work axis)) :
    ReplayTariff m v c [x] n s (.ok (install ok)) t price [(c,src)]
      (Replacement.allowance m c x src) := by
  have empty : serial price zero = price := by
    funext axis
    cases peak : axis.peak <;> simp [serial,zero,peak]
  have cost : Attempt.add (Replacement.allowance m c x src) Attempt.zero =
      Replacement.allowance m c x src := by
    funext axis
    simp [Attempt.add,Attempt.zero]
  rw [← empty, ← cost]
  exact .next ok ran projection head (Covers.refl zero) .done

theorem historical_single {x price} (ok : Checked c x)
    (ran : checkM v c x s = .ok (.ok ok) t)
    (lane : route c.active.image = .ok .historical) (room : Covers price (historicalTariff x)) :
    ReplayTariff m v c [x] n s (.ok (install ok)) t price [(c,none)]
      (Replacement.allowance m c x none) :=
  .single ok ran (Projection.historical lane) (historical_allowance_covered lane room)

/-- Across activation the first allowance still counts a historical call,
and the next one is read from the newly installed parent's NU8 scope. -/
theorem historical_then_activation {x y u first second src}
    (historical : route c.active.image = .ok .historical)
    (ok : Checked c x) (ran : checkM v c x s = .ok (.ok ok) u)
    (historyRoom : Covers first (historicalTariff x))
    (activation : route (install ok).active.image = .ok .activation)
    (empty : y.block.receipts.isEmpty = true)
    (activated : Checked (install ok) y) (ranActivation : checkM v (install ok) y u = .ok (.ok activated) t)
    (projection : Projection m (install ok) y src)
    (activationRoom : Covers second (attempt m (modernScope (install ok) y) src)) :
    ReplayTariff m v c [x,y] n s (.ok (install activated)) t (serial first second) [(c,none),(install ok,src)]
      (Attempt.add (Replacement.allowance m c x none) (Replacement.allowance m (install ok) y src)) :=
  .next ok ran (Projection.historical historical) (historical_allowance_covered historical historyRoom)
    (Covers.refl second)
    (.single activated ranActivation projection (modern_allowance_covered (.inl activation) empty activationRoom))

end ReplayTariff
end Zcash.Runtime.NU8Capacity.Selection
