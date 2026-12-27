module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Runtime.NU8RedJubjub
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Coverage

public section
namespace Zcash.Runtime.NU8RedJubjub
open Zcash.Experimental.NU8 Acceptance

private theorem entered {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind,h] at ok
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ok⟩

/-- The actual serial and parallel canonical join share this primitive
comparison. A returned Sapling success has written exactly the independent
local per-site results, before recovery or any publication can occur. The
observer has no output into the checked decision. -/
theorem checked_success {observe i j e s t} (pool : MixedShielded.Job.pool j = .sapling)
    (ok : check observe i j e s = .ok (.ok ()) t) :
    RedJubjub.Checked i j e ∧ ∃ (w : RedJubjub.Wire) (x : RedJubjub.Inputs w), ∃ u,
      RedJubjub.prepare j = .ok (some ⟨w,x⟩) ∧ RedJubjub.CheckedInputs i j e x ∧
      observe.sapling (RedJubjub.observations i j x.steps) s = .ok () u := by
  simp only [check,pool,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
  obtain ⟨⟨⟩,u,written,ret⟩ := entered ok
  have passed : (RedJubjub.checkJob i j e).result = .ok () := by
    change EST.Out.ok ((RedJubjub.checkJob i j e).result.mapError code) u = _ at ret
    cases hx : (RedJubjub.checkJob i j e).result with
    | error f => simp [hx,Except.mapError] at ret
    | ok z => cases z; rfl
  have checked := RedJubjub.checkJob_sound passed
  obtain ⟨w,x,built,localFacts⟩ := checked.sapling pool
  refine ⟨checked,w,x,u,built,localFacts,?_⟩
  simpa only [RedJubjub.checkJob,built,localFacts.observed] using written

end Zcash.Runtime.NU8RedJubjub
