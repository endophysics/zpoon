module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaHistory
public import Zcash.Runtime.NU8RedPallasProofs

@[expose] public section

namespace Zcash.Runtime.NU8ProtocolSinsemilla

open Zcash.Experimental.NU8 Acceptance ProtocolSinsemilla
open Zcash.Validation.Historical
open NU8ParallelRefinement

/-- The actual observer write is sequenced after computation, without a
reply from the sink. This says nothing about a failed/throwing IO observer. -/
theorem action_io {observe : ActionObserver IO} {req s reply t}
    (ok : action observe req s = .ok reply t) :
    reply = ConcreteSinsemilla.exchange req ∧ (observe req reply) s = .ok () t := by
  change EST.bind (observe req (ConcreteSinsemilla.exchange req)) _ s = _ at ok
  cases written : (observe req (ConcreteSinsemilla.exchange req)) s with
  | error e state => simp [EST.bind,written] at ok
  | ok u state =>
    cases u
    simp only [EST.bind,written] at ok
    cases ok
    exact ⟨rfl,written⟩

/-- Schedule changes affect only collection, at the exact source demands.
They cannot erase either local check or change its original pool/job/round. -/
theorem validation {b q other} (calls : NU8ParallelCost.Calls b other q) :
    ProtocolSinsemilla.validateM (m := Id) {b with collect := other} q =
      ProtocolSinsemilla.validateM b q := by
  have view : RunView (withLocalTree b) q other := ⟨(NU8ParallelIO.run_view calls).view⟩
  exact equivalent (NU8RedPallas.local_view view)

theorem installed {m b q other out} (calls : NU8ParallelCost.Calls b other q)
    (prior : Fidelity (meaning m) q.before) (providers : Providers m q b)
    (ok : ProtocolSinsemilla.validateM (m := Id) {b with collect := other} q = .ok out) :
    Installed m q out.after :=
  validateM_installed prior providers ((validation calls).symm.trans ok)

theorem branch (b : Scope → Backend Id) (other : Scope → Collect)
    (calls : ∀ q, NU8ParallelCost.Calls (b q) (other q) q) (c keys inputs) :
    let checker : Retained.Checker Id := fun q => ProtocolSinsemilla.validateM {(b q) with collect := other q} q
    let out := Retained.switchM checker c keys inputs
    out = Retained.switchM (m := Id) (fun q => ProtocolSinsemilla.validateM (b q) q) c keys inputs ∧
      c.generation < out.published.generation ∧ (out.failure ≠ none → out.published.active = c.active) := by
  dsimp only
  refine ⟨?_,RetainedCore.switch_fresh ..,RetainedCore.atomic_failure⟩
  exact congrArg (fun (k : Retained.Checker Id) => Retained.switchM k c keys inputs)
    (funext fun q => validation (calls q))

theorem publication (old : Nat → Zcash.Chain.Historical.Branch.Controller →
    Zcash.Chain.Historical.Branch.Candidate → Zcash.Chain.Historical.Branch.Backend Id)
    (b : Nat → Scope → Backend Id) (other : Nat → Scope → Collect)
    (calls : ∀ session q, NU8ParallelCost.Calls (b session q) (other session q) q) (s key) :
    Selection.publishM (validators old fun session q => {(b session q) with collect := other session q}) s key =
    Selection.publishM (validators old b) s key := by
  have same : validators old (fun session q => {(b session q) with collect := other session q}) = validators old b :=
    congrArg (Selection.Validators.mk _) (funext fun session => funext fun q => validation (calls session q))
  rw [same]

end Zcash.Runtime.NU8ProtocolSinsemilla
