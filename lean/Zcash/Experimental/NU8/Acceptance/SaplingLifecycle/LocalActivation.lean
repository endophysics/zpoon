module

public import Zcash.Chain.Historical.SaplingLocalRetained
public import Zcash.Experimental.NU8.Selection.Work
public import Zcash.Validation.Historical.Ironwood.LocalFinishProofs
import all Zcash.Chain.Historical.Ironwood.LocalTrees

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical
open ShieldedHistory (poolState supported)
open ActionAuthorization (Pool)
open UtxoProvenance (saplingRecord)
open Zcash.Pools.Orchard.NoteTree (Node)

/-- The locally accepted suffix retains both tree computations at each exact
installed edge. The common prefix keeps its existing execution certificate. -/
inductive CheckedLocal (p : Branch.Interpreters) (keys : SaplingGroth16.Keys) : Branch.Path → Prop where
  | common : Branch.Certified p path → CheckedLocal p keys path
  | step {parent issued source result} : CheckedLocal p keys parent →
      Branch.LocalObserved p keys ⟨issued, source, parent.state, result⟩ →
      MixedBlockValidation.InstalledChecks p.blake p.sinsemilla p.pedersen result →
      CheckedLocal p keys ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem CheckedLocal.retained {p keys path} (h : CheckedLocal p keys path) :
    Branch.RetainedLocal p keys path := by
  induction h with
  | common certified => exact .common certified
  | step _ seen _ ih => exact .step ih seen

private theorem CheckedLocal.history {p keys path} (h : CheckedLocal p keys path) :
    CheckedHistory.HistoryOf p.blake (Branch.occurrences path) path.state := by
  induction h with
  | common certified => exact certified.ledgerEpoch.2.1
  | step _ seen _ ih =>
    obtain ⟨accepted, same, step⟩ := seen.localStep
    simpa only [same, Branch.occurrences, Branch.occurrence, saplingRecord, Branch.Edge.after,
      List.reverse_cons, List.map_append, List.map_singleton, ByteArray.extract_zero_size] using
      step.source.historyStep ih

private theorem CheckedLocal.actionTree {p keys path} (h : CheckedLocal p keys path)
    (initial : NoteTreeValidation.InitialRootAgreement p.sinsemilla) (pool : Pool) :
    ∃ leaves : List Node, NoteTreeValidation.TreeRepresents p.sinsemilla leaves (poolState pool path.state).current := by
  induction h with
  | common certified =>
    obtain ⟨leaves, _, represented⟩ := certified.note.checkedTrees initial pool
    exact ⟨leaves, represented⟩
  | @step parent issued input result _ seen checks ih =>
    obtain ⟨out, same, step⟩ := seen.localStep
    cases same
    obtain ⟨leaves, represented⟩ := ih
    have prior : out.result.prepared.before = parent.state := step.source.preparation.binding.1
    cases active : supported pool out.result.prepared.era with
    | true =>
      obtain ⟨appended, _, built⟩ := Branch.extendsModern pool checks step.source.transition active
        (prior.symm ▸ represented)
      exact ⟨leaves ++ appended, built⟩
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, orchard, _, _, _, _, _, ironwood, _⟩ := step.source.transition
      have frame : poolState pool out.result.after = poolState pool parent.state := by
        cases pool with
        | orchard =>
          change out.result.prepared.era.hasOrchard = false at active
          simpa only [poolState, active, Bool.false_eq_true, ite_false, prior] using orchard.2.2
        | ironwood =>
          change out.result.prepared.era.hasIronwood = false at active
          simpa only [poolState, active, Bool.false_eq_true, ite_false, prior] using ironwood.2.2
      exact ⟨leaves, frame.symm ▸ represented⟩

/-- The routed activation predecessor inherits the interpreted history and
all three represented note trees from its exact checked historical path. -/
theorem CheckedLocal.fidelity {m keys path} (h : CheckedLocal (Selection.primitives m) keys path)
    (lane : Selection.route ⟨path, []⟩ = .ok .activation)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) : Fidelity m (embed path.state) := by
  obtain ⟨sapling, _, hs⟩ := h.retained.sapling.treeAt initialS
  obtain ⟨orchard, ho⟩ := h.actionTree initialM .orchard
  obtain ⟨ironwood, hi⟩ := h.actionTree initialM .ironwood
  obtain ⟨a, admissible, _, atCut | ⟨nonempty, _⟩⟩ := Selection.route_new (.inl lane)
  · have cut : ActivationCut (embed path.state) := by
      change path.state.profile.consensus.activations.nu8 = some (path.state.height + 1)
      exact admissible.2.1.1.trans (congrArg some atCut.2.1.symm)
    have configured : Configured (embed path.state) := by
      unfold Configured
      change (embed path.state).profile.consensus.activations.nu8 = some _ at cut
      rw [cut]
      exact (Deployment.enabled_iff ..).mpr (atCut.2.1.symm ▸ admissible)
    obtain ⟨_, window⟩ := cut.historicalWindow configured
    exact ⟨⟨sapling, orchard, ironwood⟩, hs, ho, hi,
      History.historical_prefix_represented (s := embed path.state) (blocks := Branch.occurrences path)
        cut (Nat.succ_pos _) (Nat.lt_succ_self _) (Nat.le_refl _) window h.history⟩
  · exact (nonempty rfl).elim

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
