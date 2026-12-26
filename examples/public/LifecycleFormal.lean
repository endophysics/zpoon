-- Legacy client only: the pinned verifier is outside the module-mode core.
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.Ironwood.Installed
import Zcash.Chain.Historical.Lifecycle.Adapters

open Zcash.Chain.Historical Zcash.Chain.Historical.Lifecycle
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas
open Zcash.Primitives.Ironwood.Deployment

/-- Carry the formal extractor's actual alternative to the accepted lifecycle.
The private list is not picked again; a failure is not consensus invalidity. -/
theorem lifecycleFromFormal {h : Branch.Interpreters} {parent issued inputBlock result pool}
    {s : Site (Step parent issued inputBlock result) pool} {c : Call} {p : Primitives}
    {decoder algorithms} (history : Branch.Certified h parent)
    (edge : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen (Step parent issued inputBlock result))
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (auth : Authorized h ⟨group, p, decoder, algorithms⟩ s c)
    (ok : FormalUse group decoder h.blake algorithms c.source result.prepared
      result.commitments.projection inputBlock.raw result.receipts c.plan)
    {f : Family (input c.source c.plan)} (model : Matches ok.toSelectedUse.supported f)
    (compatible : Zcash.Pools.Orchard.Statement.Ironwood.Compatible p) :
    (∃ ws, Extracted (input c.source c.plan) f p ws ∧
      ∀ a : Assignment, s.rows a = ws → FixedBaseAgreement p →
        ∀ {T : Type} (t : T), ResidualConditions group algorithms c.source c.plan t ws →
          ∃ w, AcceptedLifecycle h ⟨group, p, decoder, algorithms⟩ a s c w) ∨ Failure f := by
  rcases ok.alternatives model compatible with ⟨ws, inventory, _⟩ | failure
  · refine .inl ⟨ws, inventory, ?_⟩
    intro a atSite bases T t residual
    apply compose history edge initial auth laws
    rw [atSite]
    exact Lifecycle.postNu63 auth ok.toSelectedUse.policy ((protocolBases_iff p).mpr bases)
      inventory.ordered residual
  · exact .inr failure

-- The legacy endpoint already has a reviewed, endpoint-specific certificate
-- set. The consumer may not introduce an additional trust root.
open Lean Elab Command in
run_cmd do
  let inherited ← collectAxioms ``FormalUse.alternatives
  for ax in ← collectAxioms ``lifecycleFromFormal do
    unless inherited.contains ax do throwError "additional lifecycle assumption: {ax}"

#print axioms lifecycleFromFormal
