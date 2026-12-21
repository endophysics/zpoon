module

public import Zcash.Experimental.NU8.Acceptance

public section
namespace Downstream.NU8Acceptance
open Zcash.Experimental.NU8.Acceptance

/-- The caller can choose an original suffix, not an installed state. -/
def replace [Monad m] (backend : Scope → Backend m) (c : Retained.Controller)
    (detach : List Retained.Handle) (blocks : List Retained.Input) : m Retained.Outcome :=
  Retained.switchM (fun q => validateM (backend q) q) c detach blocks

theorem preserves (m : Meaning) (backend : Scope → Backend Id) (truth : ∀ q, Faithful m q (backend q))
    (c : Retained.Controller) (detach : List Retained.Handle) (blocks : List Retained.Input)
    {path} (active : Active m path c.active) :
    Active m path (replace backend c detach blocks).published.active :=
  switch_active (keys := detach) (blocks := blocks) truth active

theorem exact_failure (backend : Scope → Backend Id) (c : Retained.Controller)
    (detach : List Retained.Handle) (blocks : List Retained.Input)
    (failed : (replace backend c detach blocks).failure ≠ none) :
    (replace backend c detach blocks).published.active = c.active :=
  failure_retains (c := c) (keys := detach) (blocks := blocks) (b := backend) failed

theorem live_coins {m pr path tip} (origin : Origin m pr path) (active : Active m path tip) :
    ∃ xs, ∀ k coin, (k,coin) ∈ tip.state.view.entries ↔ LiveAt (embed path.state) k coin xs := by
  obtain ⟨xs,chain,_⟩ := accept_history origin active
  exact ⟨xs,chain.live⟩

end Downstream.NU8Acceptance
