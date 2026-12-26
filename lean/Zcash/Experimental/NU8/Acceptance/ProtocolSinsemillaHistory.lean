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

/-- The append receipt slots are still exact; only their opaque whole-operation
meanings are replaced by the locally checked tree and history certificates. -/
def EdgeResidual (pr : HistoricalPrimitives) (e : Branch.Edge) : Prop :=
  FaithfulBlockProjection pr e.source.raw e.result.commitments.projection.block ∧
    NoteTreeValidation.ExactNonTreeNativeMeanings pr
      (nextNativeContext e.source.raw e.before e.result.commitments.projection.block e.result.prepared.era)
      e.result.prepared e.result.prepared.jobs e.result.receipts

def Residual (pr : HistoricalPrimitives) (root : Branch.Path) (i : Selection.Image) : Prop :=
  ∀ e ∈ i.past.records.take (i.past.records.length - root.records.length), EdgeResidual pr e

/-- Sourced genesis and complete projected historical steps, indexed by the
actual original-byte stack. This is separate from the fixed tree/MMR spine. -/
inductive HistoricalSource (pr : HistoricalPrimitives) : Branch.Path → Prop where
  | genesis (raw : ByteArray) (profile : Zcash.Network.Historical.Profile) (block : Block)
      (receipt : Receipt) (state : Zcash.Validation.Historical.State) :
      GenesisOrigin profile block state → FaithfulBlockProjection pr raw block →
      SourceHeaderPrimitive pr (genesisNativeContext raw profile block) receipt →
      HistoricalSource pr ⟨state, []⟩
  | step {parent : Branch.Path} {issued : Nat} {source : Branch.Input} {result : MixedBlockValidation.Accepted} :
      HistoricalSource pr parent →
      SourcePreparedStep parent.state result.commitments.projection.block source.receivedAt
        result.prepared result.receipts result.after →
      EdgeResidual pr ⟨issued, source, parent.state, result⟩ →
      HistoricalSource pr ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem forward_source {m pr root es path}
    (fwd : Branch.Extension (Selection.primitives (meaning m)) root es path)
    (execution : Branch.Certified (Selection.primitives (meaning m)) root)
    (source : HistoricalSource pr root) (residual : ∀ e ∈ es, EdgeResidual pr e) :
    HistoricalSource pr path := by
  induction fwd with
  | here => exact source
  | @next earlier parent issued input result prior observed ih =>
    exact .step (ih (fun e mem => residual e (List.mem_append_left _ mem)))
      (observed.ledgerStep (prior.history execution).ledgerEpoch.1).1.accepted
      (residual ⟨issued,input,parent.state,result⟩ (by simp))

/-- Concrete provenance on both sides of this exact image's activation cut. -/
structure Across (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) (i : Selection.Image) : Prop where
  certified : Selection.Certified (meaning m) root i
  authorized : HistoricalSource pr i.past
  fixed : FixedNoteHistory m.sha Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
    (Branch.occurrences i.past) i.past.state
  oldHistory : CheckedHistory.HistoryOf Blake2b256.Model.hash (Branch.occurrences i.past) i.past.state
  pools : ∀ pool, ShieldedHistory.Inventory pool (Branch.occurrences i.past) i.past.state ∧
    CheckedTree Zcash.Primitives.Sinsemilla.tree pool (Branch.occurrences i.past) i.past.state
  activation : i.recent ≠ [] →
    ActivationCut (embed i.past.state) ∧ Configured (embed i.past.state) ∧ Fidelity (meaning m) (embed i.past.state)
  chain : ∃ xs, Chain (meaning m) (embed i.past.state) xs i.phase.view ∧
    xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source)

theorem Across.readback {m pr root i} (h : Across m pr root i) (active : i.recent ≠ []) :
    let old := embed i.past.state
    let last := i.phase.view
    Embedding i.past.state old ∧ old.reserve = i.past.state.nsmValueBalance ∧ Fidelity (meaning m) last ∧
    ∃ xs, xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source) ∧
      Chain (meaning m) old xs last ∧
      (∀ k c, (k,c) ∈ last.entries ↔ LiveAt old k c xs) ∧
      (∀ k c, (k,c) ∈ last.entries → c.payload.kind = .pq →
        ∃ e ∈ xs, ∃ made, Coins.Born (e.request.before.height + 1) e.rows k made ∧ retainCoin made = c) ∧
      (∀ (p : ShieldedState.Pool) k, (p.parent last.asState).anchors[k]? = registered p old k xs ∧
        (p.parent last.asState).nullifiers[k]? = nullifierAt p old k xs) ∧
      Economics.History m.sha m.recovery old (xs.map Occurrence.request) last ∧
      last.fdldf = credits xs ∧ Economics.gap last = Economics.gap old := by
  obtain ⟨xs,chain,requests⟩ := h.chain
  obtain ⟨cut,configuration,fidelity⟩ := h.activation active
  exact ⟨embed_exact _,cut.no_reseed configuration,chain.fidelity fidelity,xs,requests,chain,chain.live,
    fun _ _ => chain.pq_creator,chain.pool_lookup,chain.money.1,
    chain.money.2.trans (Int.zero_add _),chain.money.1.conservation.1⟩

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
  authorized : HistoricalSource pr root
  deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a
  initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen root.state.profile

theorem across {m pr root i} (h : Selection.Certified (meaning m) root i)
    (a : Authority m pr root) (r : Residual pr root i) : Across m pr root i := by
  obtain ⟨es,fwd⟩ := h.forward
  have source := forward_source fwd a.execution a.authorized (by
    intro e mem
    apply r e
    simpa [fwd.records] using mem)
  have old : Zcash.Chain.Historical.Sinsemilla.History m.sha Blake2b256.Model.hash m.pedersen i.past := h.past
  obtain ⟨_,initial,cache,fixed,pools⟩ := old.protocolCut
  have activation : i.recent ≠ [] →
      ActivationCut (embed i.past.state) ∧ Configured (embed i.past.state) ∧
        Fidelity (meaning m) (embed i.past.state) := by
    intro active
    obtain ⟨cut,configured⟩ := h.cut active
    exact ⟨cut,configured,embedding_fidelity h.past cut configured
      (by rw [h.deployment]; exact a.initialS) initial⟩
  refine ⟨h,source,fixed,cache,pools,activation,?_⟩
  by_cases active : i.recent = []
  · refine ⟨[],?_,by rw [active]; rfl⟩
    simp only [Selection.Image.phase,active,RetainedCore.Phase.view]
    exact .origin
  · exact accept_history_of_fidelity (activation active).2.2 h.suffix

theorem publication {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Authority m pr root)
    (oldProviders : ∀ session, HistoricalProviders m (old session))
    (newProviders : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (validators old new) (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Residual pr root u.path.image)
    (ok : (Selection.publishM (validators old new) s key).status = .published)
    (fresh : Residual pr root (Selection.publishM (validators old new) s key).book.current.active.image) :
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
  obtain ⟨u,_,eq,best,valid,agreement,inputs,_,generation,_⟩ :=
    Selection.publication registry laws current ok
  exact ⟨u,best,eq,agreement,inputs,generation,across (valid.certified a.execution laws) a fresh,
    fun u hu => across ((registry.valid u (Selection.Registry.eligible_iff.mp hu).1).certified a.execution laws)
      a (residual u hu)⟩

/-- Erase the two opaque callbacks without erasing any execution, receipt,
or unrelated native obligation. -/
def withoutActionAppends (pr : HistoricalPrimitives) : HistoricalPrimitives :=
  { pr with orchardAppend := fun _ _ => none, ironwoodAppend := fun _ _ => none }

theorem EdgeResidual.withoutActionAppends {pr e} (h : EdgeResidual pr e) :
    EdgeResidual (withoutActionAppends pr) e := by
  refine ⟨h.1, ?_⟩
  exact (NoteTreeValidation.exactNonTreeNativeMeanings_replace pr _ _ _ _
    (fun _ _ => none) (fun _ _ => none) pr.saplingAppend pr.historyAppend).mpr h.2

theorem HistoricalSource.withoutActionAppends {pr path} (h : HistoricalSource pr path) :
    HistoricalSource (ProtocolSinsemilla.withoutActionAppends pr) path := by
  induction h with
  | genesis raw profile block receipt state origin bytes header =>
      exact .genesis raw profile block receipt state origin bytes header
  | step _ prepared residual ih => exact .step ih prepared residual.withoutActionAppends

/-- Callback replacement reaches the actual publication theorem. This applies
even with successful compared receipts: only the old full predicate is then
impossible for either compared Action job. -/
theorem publication_without_action_appends {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Authority m pr root)
    (oldProviders : ∀ session, HistoricalProviders m (old session))
    (newProviders : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (validators old new) (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Residual pr root u.path.image)
    (ok : (Selection.publishM (validators old new) s key).status = .published)
    (fresh : Residual pr root (Selection.publishM (validators old new) s key).book.current.active.image) :
    let next := (Selection.publishM (validators old new) s key).book
    (∃ u, Selection.Greatest (Selection.roster s) u ∧ key = Selection.ticket s u ∧
      Selection.Matches next.current.active u.path ∧
      Selection.imageInputs next.current.active.image = Selection.imageInputs u.path.image ∧
      s.current.generation < next.current.generation ∧
      Across m (withoutActionAppends pr) root next.current.active.image ∧
      ∀ contender ∈ Selection.eligible s, Across m (withoutActionAppends pr) root contender.path.image) ∧
    ∀ context (job : Job) receipt, job.kind = .orchardAppend ∨ job.kind = .ironwoodAppend →
      ¬ SourceNativeJob (withoutActionAppends pr) context job receipt := by
  refine ⟨publication old new ⟨a.execution,a.authorized.withoutActionAppends,a.deployment,a.initialS⟩
    oldProviders newProviders registry current
    (fun u mem e atEdge => (residual u mem e atEdge).withoutActionAppends) ok
    (fun e mem => (fresh e mem).withoutActionAppends), ?_⟩
  intro context job receipt compared
  rcases compared with kind | kind <;> simp [SourceNativeJob, kind, withoutActionAppends]

/-- The optional stronger interpretation of the native comparisons uses the
compatibility provider contracts; it is not needed for protocol provenance. -/
theorem publication_fullSource {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Selection.Authority (meaning m) pr root)
    (oldProviders : ∀ session, HistoricalProviders m (old session))
    (newProviders : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (validators old new) (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Selection.Residual pr root u.path.image)
    (ok : (Selection.publishM (validators old new) s key).status = .published)
    (fresh : Selection.Residual pr root (Selection.publishM (validators old new) s key).book.current.active.image) :
    Selection.Provenance (meaning m) pr root (Selection.publishM (validators old new) s key).book.current.active.image ∧
      ∀ contender ∈ Selection.eligible s, Selection.Provenance (meaning m) pr root contender.path.image := by
  let laws : Selection.Refines (meaning m) (validators old new) :=
    ⟨fun session => (oldProviders session).refines,
      fun session q _ h => Selection.staged_step (newProviders session q).faithful h⟩
  obtain ⟨_,chosen,_,_,valid,_,_,_,_,_⟩ := Selection.publication registry laws current ok
  exact ⟨(valid.certified a.execution laws).provenance a fresh,
    (Selection.source_greatest registry laws chosen a residual).2⟩

/-- A late error is still a failure of the original atomic publication. It
cannot replace the active branch, even if earlier staged jobs succeeded. -/
theorem publication_refused {old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id}
    {new : Nat → Scope → Backend Id} {s : Selection.Book} {key : Selection.Ticket}
    (failed : (Selection.publishM (validators old new) s key).status ≠ .published) :
    let next := (Selection.publishM (validators old new) s key).book
    next.current.active = s.current.active ∧ next.current.session = s.current.session ∧
      (Selection.plan s = .ok key → s.current.generation < next.current.generation) :=
  Selection.Atomic.refused failed

theorem publication_refused_source {m pr root} {old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id}
    {new : Nat → Scope → Backend Id} {s : Selection.Book} {key : Selection.Ticket}
    (active : Across m pr root s.current.active.image)
    (failed : (Selection.publishM (validators old new) s key).status ≠ .published) :
    Across m pr root (Selection.publishM (validators old new) s key).book.current.active.image := by
  rw [(publication_refused failed).1]
  exact active

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
