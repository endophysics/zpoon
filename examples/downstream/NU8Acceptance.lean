module

public import Zcash.Experimental.NU8.Acceptance

public section
namespace Downstream.NU8Acceptance
open Zcash.Experimental.NU8.Acceptance Zcash.Validation.Historical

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

/-- Read back the original-byte transition of the staged local SHA route. -/
theorem concrete_recorded {m : Meaning} {b : Backend Id} {q : Scope} {out : Ready q}
    (prior : Fidelity m.concreteSha q.before)
    (header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner)
    (observations : ∀ c plan r, b.collect c plan = .ok r → Evidence m.concreteSha b.build plan r)
    (sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla b.action)
    (ok : validateM { b with send := Digest.send Digest.sha } q = .ok out) :
    Recorded Zcash.Primitives.Sha256.Model.hash Zcash.Primitives.Blake2b256.Model.hash
      q.before q.stop q.input.cursor out.after :=
  (validateM_concreteSha_sound prior header observations sapling action ok).recorded

/-- The ordered economic source is independent of a ready ticket, and the
returned validator state installs its exact pool, lockbox and reserve values. -/
theorem source_installs_ledger {m q x build}
    (economic : PreparedSource m q x) (authorization : SourceReplies.Source m q x build)
    (state : ConstructibleState m q x) (prior : Fidelity m q.before)
    (sapling : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (modern : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block) :
    ∃ (b : Backend Id) (out : Ready q), b.build = build ∧ validateM b q = .ok out ∧
      Source m q out.after ∧ out.after.balances = x.proposal.economics.after ∧
      out.after.nsmValueBalance = x.proposal.economics.change.child := by
  obtain ⟨b,out,selected,ran,_,source,balances,reserve⟩ :=
    authorization.installed economic state prior sapling modern time
  exact ⟨b,out,selected,ran,source,balances,reserve⟩

end Downstream.NU8Acceptance
