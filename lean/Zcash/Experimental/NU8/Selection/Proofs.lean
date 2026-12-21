module

public import Zcash.Experimental.NU8.Selection.Work
public import Zcash.Experimental.NU8.Selection.Registry
public import Zcash.Experimental.NU8.Selection.Atomic

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical Acceptance
open Zcash.Validation.Historical (sourceBlockSubsidy)

/-- The locally observed root must precede activation. No reception order
is inferred for peers predating the start of this registry. -/
structure Authority (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) : Prop where
  execution : Branch.Certified (primitives m) root
  authorized : Branch.FullSource pr root
  deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a
  initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen root.state.profile
  initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla

/-- The exact old authorization obligations are indexed by occurrences,
including those seen afresh during a switch, not just by block IDs. -/
def Residual (pr : HistoricalPrimitives) (root : Branch.Path) (i : Image) : Prop :=
  ∀ e ∈ i.past.records.take (i.past.records.length - root.records.length), Branch.SourceResidual pr e

structure Provenance (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) (i : Image) : Prop where
  authority : Authority m pr root
  history : Certified m root i
  authorized : Branch.FullSource pr i.past
  activation : i.recent ≠ [] → Origin m pr i.past
  chain : ∃ xs, Acceptance.Chain m (embed i.past.state) xs i.phase.view ∧
    xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source)

variable {v : Validators Id} {m : Meaning} {pr : HistoricalPrimitives} {root : Branch.Path}
  {s : Book} {t : Tip} {key : Ticket} {i : Image}

theorem Certified.provenance (h : Certified m root i) (a : Authority m pr root)
    (r : Residual pr root i) : Provenance m pr root i := by
  obtain ⟨es,fwd⟩ := h.forward
  have full := fwd.fullSource a.execution a.authorized (by
    intro e mem
    apply r e
    simpa [fwd.records] using mem)
  have origin : i.recent ≠ [] → Origin m pr i.past := by
    intro active
    obtain ⟨cut,configured⟩ := h.cut active
    exact ⟨h.past,full,cut,configured,by rw [h.deployment]; exact a.initialS,a.initialM⟩
  refine ⟨a,h,full,origin,?_⟩
  by_cases active : i.recent = []
  · refine ⟨[],?_,by rw [active]; rfl⟩
    simp only [Image.phase,active,RetainedCore.Phase.view]
    exact .origin
  · exact accept_history (origin active) h.suffix

/-- One witness ties the typed inventory and both pool lookups to the
same occurrences as the credited future lockbox and the tree/MMR model. -/
theorem Provenance.readback (h : Provenance m pr root i) (active : i.recent ≠ []) :
    let old := embed i.past.state
    let last := i.phase.view
    Embedding i.past.state old ∧ old.reserve = i.past.state.nsmValueBalance ∧ Fidelity m last ∧
    ∃ xs, xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source) ∧
      Acceptance.Chain m old xs last ∧
      (∀ k c, (k,c) ∈ last.entries ↔ LiveAt old k c xs) ∧
      (∀ k c, (k,c) ∈ last.entries → c.payload.kind = .pq →
        ∃ e ∈ xs, ∃ made, Coins.Born (e.request.before.height + 1) e.rows k made ∧ retainCoin made = c) ∧
      (∀ (p : ShieldedState.Pool) k, (p.parent last.asState).anchors[k]? = registered p old k xs ∧
        (p.parent last.asState).nullifiers[k]? = nullifierAt p old k xs) ∧
      Economics.History m.sha m.recovery old (xs.map Occurrence.request) last ∧
      last.fdldf = credits xs ∧ Economics.gap last = Economics.gap old := by
  obtain ⟨xs,chain,requests⟩ := h.chain
  obtain ⟨embedded,reserve,fidelity⟩ := (h.activation active).lift
  exact ⟨embedded,reserve,chain.fidelity fidelity,xs,requests,chain,chain.live,
    fun _ _ => chain.pq_creator,chain.pool_lookup,chain.money.1,
    chain.money.2.trans (Int.zero_add _),chain.money.1.conservation.1⟩

/-- The work here is `SourceTotal`, not a caller's number or a number
extracted from the truncated serialization of an MMR. -/
theorem greatest (registry : Registry.Sound v (primitives m) root s) (laws : Refines m v)
    (selected : winner s = some t) : Greatest (roster s) t := by
  have best := Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible s) selected
  obtain ⟨mem,allowed⟩ := Registry.eligible_iff.mp best.1
  have checked := fun u hu => (registry.valid u hu).certified registry.journal.rootHistory laws
  refine ⟨mem,allowed,score t,(checked t mem).total,?_⟩
  intro u known policy w total
  have eq : w = score u := SourceTotal.unique total (checked u known).total
  rw [eq]
  exact best.2 u (Registry.eligible_iff.mpr ⟨known,policy⟩)

theorem source_greatest (registry : Registry.Sound v (primitives m) root s) (laws : Refines m v)
    (selected : winner s = some t) (a : Authority m pr root)
    (residual : ∀ u ∈ eligible s, Residual pr root u.path.image) :
    Greatest (roster s) t ∧ ∀ u ∈ eligible s, Provenance m pr root u.path.image := by
  refine ⟨greatest registry laws selected,?_⟩
  intro u member
  exact ((registry.valid u (Registry.eligible_iff.mp member).1).certified a.execution laws).provenance
    a (residual u member)

theorem Matches.work {a b : Path} (h : Matches a b) : a.image.work = b.image.work := by
  have eq := h.2
  unfold Image.work
  cases ha : a.image.phase <;> cases hb : b.image.phase <;> rw [ha,hb] at eq
  · exact eq.2.2.2.1
  · contradiction
  · contradiction
  · exact eq.2.2.2.1

theorem Matches.modern {a b : Path} (h : Matches a b) {left right : State}
    (ha : a.image.phase = .modern left) (hb : b.image.phase = .modern right) :
    Branch.ConsensusEq left.asState right.asState ∧ left.entries = right.entries ∧
    left.fdldf = right.fdldf ∧ left.reserve = right.reserve := by
  have eq := h.2
  rw [ha,hb] at eq
  have same : ConsensusEq left right := eq
  obtain ⟨complete,entries,future⟩ := same.complete
  have stored := same.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨complete,entries,future,by simp only [State.reserve,same.1,same.2.1,stored]⟩

/-- The implementation re-runs the checker, including for previously known
winners. The rewind and replay witness is exposed by `Atomic.publication`. -/
theorem publication (registry : Registry.Sound v (primitives m) root s) (laws : Refines m v)
    (current : Valid v root s.current.session s.current.active)
    (ok : (Atomic.publish v s key).status = .published) :
    let next := (Atomic.publish v s key).book
    ∃ u, winner s = some u ∧ key = ticket s u ∧ Greatest (roster s) u ∧
      Valid v root next.current.session next.current.active ∧ Matches next.current.active u.path ∧
      imageInputs next.current.active.image = imageInputs u.path.image ∧
      next.current.active.image.work = score u ∧ s.current.generation < next.current.generation ∧
      Registry.Sound v (primitives m) root next := by
  obtain ⟨u,_,_,nominated,eq,_,_,_,_,_,_,_,_,session,valid,agreement,fresh,journal,tips⟩ :=
    Atomic.publication current ok
  have selected := (Registry.nomination nominated).1
  have best := greatest registry laws selected
  refine ⟨u,selected,eq,best,?_,agreement,?_,agreement.work,fresh,registry.same journal session tips⟩
  · rw [session]; exact valid
  · rw [valid.inputs,(registry.valid u best.1).inputs,agreement.1]

def staged (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) : Validators Id :=
  ⟨fun session c x => Branch.validateM (old session c x) c x,fun session q => validateM (new session q) q⟩

/-- Actual staged validator consumer. The older `Branch.staged_observed`
resource/hash/tree obligations and the current `Faithful` jobs are distinct
from the authorized original-history premises for all eligible contenders.
Newly run historical authorization is required on the published path too. -/
theorem checked_publication (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Authority m pr root)
    (hist : ∀ session, Branch.Refines (primitives m) (staged old new |>.historical session))
    (truth : ∀ session q, Faithful m q (new session q))
    (registry : Registry.Sound (staged old new) (primitives m) root s)
    (current : Valid (staged old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ eligible s, Residual pr root u.path.image)
    (ok : (publishM (staged old new) s key).status = .published)
    (fresh : Residual pr root (publishM (staged old new) s key).book.current.active.image) :
    let next := (publishM (staged old new) s key).book
    ∃ u, Greatest (roster s) u ∧ key = ticket s u ∧ Matches next.current.active u.path ∧
      imageInputs next.current.active.image = imageInputs u.path.image ∧
      Provenance m pr root next.current.active.image ∧
      ∀ contender ∈ eligible s, Provenance m pr root contender.path.image := by
  have laws : Refines m (staged old new) := staged_refines m _ new hist truth
  obtain ⟨u,selected,eq,best,valid,agreement,inputs,_⟩ := publication registry laws current ok
  exact ⟨u,best,eq,agreement,inputs,(valid.certified a.execution laws).provenance a fresh,
    (source_greatest registry laws selected a residual).2⟩

theorem audit_independent (s : Book) (k : Nat) (v : Validators Id) (key : Ticket) :
    eligible (audit s k).1 = eligible s ∧ winner (audit s k).1 = winner s ∧
    plan (audit s k).1 = plan s ∧ publishM v (audit s k).1 key = publishM v s key :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The check is on the selected branch's actual historical spine. No
checkpoint on another branch and no bare activation snapshot suffice. -/
theorem supply (h : Provenance m pr root i) {k : Nat}
    (backed : (Seed.inspect i.past k).backed = true) :
    let last := i.phase.view
    last.balances.issued + last.nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy last.profile.consensus) last.height := by
  obtain ⟨_,_,bound⟩ := Seed.audit_supply (c := ⟨i.past,0⟩) (k := k) h.history.past backed
  obtain ⟨_,chain,_⟩ := h.chain
  have eq := chain.money.1.conservation.1
  have issued : (embed i.past.state).balances.issued = trackedLedgerValue i.past.state :=
    Int.add_zero _
  dsimp only at bound ⊢
  unfold Economics.gap at eq
  rw [issued] at eq
  simp only [embed] at eq
  omega

end Zcash.Experimental.NU8.Selection
