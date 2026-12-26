module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8RedPallas
public import Zcash.Runtime.NU8RedPallas
public import Zcash.Runtime.NU8ParallelCost
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Validation

public section
namespace Zcash.Runtime.NU8RedPallas
open Zcash.Experimental.NU8 Acceptance NU8ParallelRefinement NU8CostIO
open Zcash.Pools.Transparent.Script

private theorem entered {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind,h] at ok
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ok⟩

/-- Read the exchange and the local write from the real IO decorator. The
write precedes the successful return to `validateM`; no path through a failed
provider or failed local equation can return the original answers. -/
theorem observed_success {b : Backend IO} {log c plan s a t}
    (ok : (observed log b).collect c plan s = .ok (.ok a) t) :
    ∃ w, b.collect c plan s = .ok (.ok a) w ∧
      (RedPallas.inspect plan a.shielded).result = .ok () ∧
      (log.set (.arr ((RedPallas.inspect plan a.shielded).observations.toArray.map render)) : IO Unit) w = .ok () t := by
  simp only [observed,RedPallas.withObserver,RedPallas.collect] at ok
  obtain ⟨r,w,native,rest⟩ := entered ok
  cases r with
  | error e => change EST.Out.ok (Except.error e) w = _ at rest; cases rest
  | ok r =>
    obtain ⟨⟨⟩,afterLog,written,ret⟩ := entered rest
    change EST.Out.ok ((RedPallas.inspect plan r.shielded).result.map (fun _ => r)) afterLog = _ at ret
    cases h : (RedPallas.inspect plan r.shielded).result with
    | error e => simp [h,Except.map] at ret
    | ok u =>
      cases u
      simp only [h,Except.map] at ret
      cases ret
      exact ⟨w,native,h,written⟩

/-- The extra CPU work is outside native collection. The hypothesis ranges
over the same entered waves and compatible operational outcomes as the
original reconstruction, not arbitrary workers running under different timeouts. -/
theorem local_view {b q other} (h : RunView b q other) :
    RunView (RedPallas.withConcrete b) q
      (RedPallas.withConcrete (n := Id) {b with collect := other}).collect := by
  constructor
  intro c w demand
  have same := h.view c w demand
  simp only [RedPallas.withConcrete,RedPallas.withObserver,RedPallas.collect,bind,pure,same]

theorem validation {b q other} (calls : NU8ParallelCost.Calls b other q) :
    validateM (m := Id) (RedPallas.withConcrete {b with collect := other}) q =
      validateM (RedPallas.withConcrete b) q :=
  equivalent (local_view (NU8ParallelIO.run_view calls))

theorem installed {m b q other out} (calls : NU8ParallelCost.Calls b other q)
    (prior : Fidelity (RedPallas.meaning m) q.before) (providers : RedPallas.Providers m q b)
    (ok : validateM (m := Id) (RedPallas.withConcrete {b with collect := other}) q = .ok out) :
    RedPallas.Installed m q out.after :=
  RedPallas.validateM_installed prior providers ((validation calls).symm.trans ok)

/-- Existing physical accounting is preserved for the actual native rows.
Separately, a successful local gate reports exactly the executed individual
operations. The native cost ceiling is not a bound for local scalar arithmetic. -/
theorem accounted {b other c p a} (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (r : NU8ParallelIO.Execution b other c p)
    (ok : (RedPallas.withConcrete (n := Id) {b with collect := other}).collect c p = .ok a) :
    b.collect c p = .ok a ∧ (∃ x cost, NU8ParallelCost.Accounted r x cost) ∧
      (RedPallas.inspect p a.shielded).observations =
        (RedPallas.inventory 0 (MixedShielded.jobs p) a.shielded).map RedPallas.positive := by
  obtain ⟨same,work⟩ := NU8ParallelCost.physical prim digest r
  obtain ⟨collected,passed⟩ := (RedPallas.collect_iff (native := other) (fun _ => ())).mp ok
  exact ⟨same.symm.trans collected,work,(RedPallas.scan_sound passed).2.1⟩

theorem branch (b : Scope → Backend Id) (other : Scope → Collect)
    (calls : ∀ q, NU8ParallelCost.Calls (b q) (other q) q) (c keys inputs) :
    let check : Retained.Checker Id := fun q => validateM (RedPallas.withConcrete {(b q) with collect := other q}) q
    let out := RetainedCore.switchM check c keys inputs
    out = RetainedCore.switchM (m := Id) (fun q => validateM (RedPallas.withConcrete (b q)) q) c keys inputs ∧
    c.generation < out.published.generation ∧ (out.failure ≠ none → out.published.active = c.active) :=
  NU8ParallelRefinement.branch (fun q => RedPallas.withConcrete (b q)) _
    (fun q => local_view (NU8ParallelIO.run_view (calls q))) c keys inputs

theorem selection (old : Nat → Zcash.Chain.Historical.Branch.Controller →
    Zcash.Chain.Historical.Branch.Candidate → Zcash.Chain.Historical.Branch.Backend Id)
    (b : Nat → Scope → Backend Id) (other : Nat → Scope → Collect)
    (calls : ∀ session q, NU8ParallelCost.Calls (b session q) (other session q) q) (s key) :
    Selection.publishM (Selection.staged old fun u q => RedPallas.withConcrete
      {(b u q) with collect := other u q}) s key =
    Selection.publishM (Selection.staged old fun u q => RedPallas.withConcrete (b u q)) s key := by
  have eq : Selection.staged old (fun u q => RedPallas.withConcrete {(b u q) with collect := other u q}) =
      Selection.staged old (fun u q => RedPallas.withConcrete (b u q)) :=
    congrArg (Selection.Validators.mk _) (funext fun u => funext fun q => validation (calls u q))
  rw [eq]

end Zcash.Runtime.NU8RedPallas
