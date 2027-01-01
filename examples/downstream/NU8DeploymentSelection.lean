module

public import Zcash.Experimental.NU8.Acceptance
public import Zcash.Experimental.NU8.Selection

public section
namespace Downstream.NU8DeploymentSelection
open Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical

/-- The selection API exposes machine categories without diagnostic parsing.
A deferred time is retryable; unsupported deployments are not invalid blocks.
Provider and operational errors remain distinct at the acceptance boundary,
but both are blocked at the selection boundary. -/
example : classify (.modern .timeDeferred) = .timeDeferred := rfl
example (rule : Rule) : classify (.modern (.rejected rule)) = .rejected := rfl
example : classify (.modern (.unsupported "domain")) = .unsupported := rfl
example : classify (.modern (.provider "reply")) = .blocked := rfl
example : classify (.modern (.operational "transport")) = .blocked := rfl
example : classify (.modern (.stale "owner")) = .stale := rfl

/-- A source-admitted transition gives both an executable staged result and
its source relation, conditional on the explicit parent and time premises. -/
theorem admitted_source {m q x plan build r}
    (admitted : Admitted m q x plan build r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    (∃ b : Backend Id, b.build = build ∧ ScopedProgress m q x b r) ∧
      Source m q (x.after q.before) :=
  admitted.successor prior initialS initialM eligible

/-- Selection compares source-derived work and retains source provenance for
all known eligible contenders, under the explicit authority and provider laws. -/
theorem known_sources {v : Validators Id} {m : Meaning} {pr : HistoricalPrimitives}
    {root : Zcash.Chain.Historical.Branch.Path} {s : Book} {t : Tip}
    (registry : Registry.Sound v (primitives m) root s) (laws : Refines m v)
    (selected : winner s = some t) (authority : Authority m pr root)
    (residual : ∀ u ∈ eligible s, Residual pr root u.path.image) :
    Greatest (roster s) t ∧ ∀ u ∈ eligible s, Provenance m pr root u.path.image :=
  source_greatest registry laws selected authority residual

/-- An old generation cannot resume as the current owner. -/
theorem old_owner {c : RetainedCore.Controller} {p : RetainedCore.Pending}
    {session generation source} (old : generation ≠ c.generation) :
    RetainedCore.current c p session generation source = false :=
  RetainedCore.stale_generation old

end Downstream.NU8DeploymentSelection
