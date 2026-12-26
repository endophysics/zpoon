module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance

/-- The historical preflight and its redundant checks are unchanged. Only
successful original scopes need resource and primitive refinement premises. -/
structure HistoricalProviders (m : Meaning) (b : Branch.Controller → Branch.Candidate → Branch.Backend Id) : Prop where
  resources : ∀ c x (ok : Branch.Checked c x), Branch.validateM (historicalBackend (b c x)) c x = .ok ok →
    ∃ plan, MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan
  sha : ∀ c x req, Sha256.Batch.Truthful m.sha req ((b c x).sha req)
  blake : ∀ c x req, Blake2b256.Batch.Truthful Blake2b256.Model.hash req ((b c x).blake req)
  completion : ∀ c x scope, Branch.prepareM (b c x) c x.source = .ok scope →
    let a : Branch.Exchanges Id := (b c x).authorize scope x.receipts
    a.blake = (b c x).blake ∧
    (∀ call req replies, a.history call req = .ok replies → Blake2b256.Batch.Truthful Blake2b256.Model.hash [req] replies) ∧
    SaplingTreeStaged.Truthful m.pedersen a.sapling

theorem HistoricalProviders.refines {m b} (p : HistoricalProviders m b) :
    Branch.Refines (Selection.primitives (meaning m))
      (fun c x => Branch.validateM (historicalBackend (b c x)) c x) := by
  intro c x ok success
  obtain ⟨plan,planned,count,bounded⟩ := p.resources c x ok success
  refine Branch.staged_observed success planned count bounded (p.sha c x) (p.blake c x) ?_
  intro scope prepared
  obtain ⟨same,history,sapling⟩ := p.completion c x scope prepared
  exact ⟨same,history,ConcreteSinsemilla.truthful,sapling⟩

/-- One omitted premise: the checked historical path used to derive parent
fidelity has the initial Action root by the concrete protocol computation. -/
theorem origin {m pr path}
    (execution : Zcash.Chain.Historical.Sinsemilla.History m.sha Blake2b256.Model.hash m.pedersen path)
    (authorized : Branch.FullSource pr path) (cut : ActivationCut (embed path.state))
    (configured : Configured (embed path.state))
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile) :
    Origin (meaning m) pr path :=
  ⟨execution,authorized,cut,configured,initialS,(execution.protocolCut).2.1⟩

/-- Switch from the actual prefix, retaining original scopes in stack order.
No fresh fidelity premise is needed for either the common cut or its children. -/
theorem switch_history {m pr path} {c : Retained.Controller} {keys inputs} {b : Scope → Backend Id}
    (providers : ∀ q, Providers m q (b q)) (o : Origin (meaning m) pr path)
    (active : Active (meaning m) path c.active) :
    let tip := (Retained.switchM (m := Id) (fun q => validateM (b q) q) c keys inputs).published.active
    FixedNoteHistory m.sha Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
        (Branch.occurrences path) path.state ∧
      Fidelity (meaning m) tip.state.view ∧
      ∃ xs, Chain (meaning m) (embed path.state) xs tip.state.view ∧
        xs.map Occurrence.request = tip.records.map (fun edge => scope edge.before.view edge.issued edge.source) := by
  have old : Zcash.Chain.Historical.Sinsemilla.History m.sha Blake2b256.Model.hash m.pedersen path := o.execution
  obtain ⟨xs,history,order⟩ := accept_history o (switch_active (b := fun q => backend (b q))
    (fun q => (providers q).faithful) active)
  exact ⟨old.protocolCut.2.2.2.1,history.fidelity o.fidelity,xs,history,order⟩

/-- Concrete provenance on both sides of *this image's* activation cut.
The old source authorization is not inferred from tree execution. -/
structure Across (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) (i : Selection.Image) : Prop where
  provenance : Selection.Provenance (meaning m) pr root i
  fixed : FixedNoteHistory m.sha Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
    (Branch.occurrences i.past) i.past.state
  oldHistory : CheckedHistory.HistoryOf Blake2b256.Model.hash (Branch.occurrences i.past) i.past.state
  pools : ∀ pool, ShieldedHistory.Inventory pool (Branch.occurrences i.past) i.past.state ∧
    CheckedTree Zcash.Primitives.Sinsemilla.tree pool (Branch.occurrences i.past) i.past.state
  fidelity : i.recent ≠ [] → Fidelity (meaning m) i.phase.view

theorem across {m pr root i} (h : Selection.Provenance (meaning m) pr root i) : Across m pr root i := by
  have old : Zcash.Chain.Historical.Sinsemilla.History m.sha Blake2b256.Model.hash m.pedersen i.past := h.history.past
  obtain ⟨_,_,cache,fixed,pools⟩ := old.protocolCut
  exact ⟨h,fixed,cache,pools,fun active => (h.readback active).2.2.1⟩

/-- Actual staged historical and modern checkers. This is also the route
re-entered by replacement validation, not a check of saved tickets. -/
def validators [Monad m] (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend m)
    (new : Nat → Scope → Backend m) : Selection.Validators m :=
  ⟨fun session c x => Branch.validateM (historicalBackend (old session c x)) c x,
    fun session q => validateM (new session q) q⟩

/-- A pre-activation observation root remains explicit. Its historical
execution, authorization, activation profile and Sapling empty-root fact
are separate obligations; the Action root is fixed without one. -/
structure Authority (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) : Prop where
  execution : Zcash.Chain.Historical.Sinsemilla.History m.sha Blake2b256.Model.hash m.pedersen root
  authorized : Branch.FullSource pr root
  deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a
  initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen root.state.profile

theorem Authority.checked {m pr root} (auth : Authority m pr root) : Selection.Authority (meaning m) pr root :=
  ⟨auth.execution,auth.authorized,auth.deployment,auth.initialS,initial_root m⟩

theorem publication {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Authority m pr root)
    (oldProviders : ∀ session, HistoricalProviders m (old session))
    (newProviders : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (validators old new) (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Selection.Residual pr root u.path.image)
    (ok : (Selection.publishM (validators old new) s key).status = .published)
    (fresh : Selection.Residual pr root (Selection.publishM (validators old new) s key).book.current.active.image) :
    let next := (Selection.publishM (validators old new) s key).book
    ∃ u, Selection.Greatest (Selection.roster s) u ∧ key = Selection.ticket s u ∧
      Selection.Matches next.current.active u.path ∧
      Selection.imageInputs next.current.active.image = Selection.imageInputs u.path.image ∧
      s.current.generation < next.current.generation ∧
      Across m pr root next.current.active.image ∧
      ∀ contender ∈ Selection.eligible s, Across m pr root contender.path.image := by
  let laws : Selection.Refines (meaning m) (validators old new) :=
    ⟨fun session => (oldProviders session).refines,
      fun session q _ h => Selection.staged_step (newProviders session q).faithful h⟩
  obtain ⟨u,chosen,eq,best,valid,agreement,inputs,_,generation,_⟩ :=
    Selection.publication registry laws current ok
  exact ⟨u,best,eq,agreement,inputs,generation,across ((valid.certified a.checked.execution laws).provenance a.checked fresh),
    fun u hu => across ((Selection.source_greatest registry laws chosen a.checked residual).2 u hu)⟩

/-- A late error is still a failure of the original atomic publication. It
cannot replace the active branch, even if earlier staged jobs succeeded. -/
theorem publication_refused {old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id}
    {new : Nat → Scope → Backend Id} {s : Selection.Book} {key : Selection.Ticket}
    (failed : (Selection.publishM (validators old new) s key).status ≠ .published) :
    let next := (Selection.publishM (validators old new) s key).book
    next.current.active = s.current.active ∧ next.current.session = s.current.session ∧
      (Selection.plan s = .ok key → s.current.generation < next.current.generation) :=
  Selection.Atomic.refused failed

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
