module

public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenOutputs
public import Zcash.Experimental.NU8.Selection.Work
public import Zcash.Validation.Historical.NoteTreeNativeSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolPedersen

open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- The append receipt slots still have exact shape and coverage. Their
whole-operation semantics come from the separate checked execution spine. -/
def HistoricalEdgeResidual (pr : HistoricalPrimitives) (e : Branch.Edge) : Prop :=
  FaithfulBlockProjection pr e.source.raw e.result.commitments.projection.block ∧
    NoteTreeValidation.ExactNonTreeNativeMeanings pr
      (nextNativeContext e.source.raw e.before e.result.commitments.projection.block e.result.prepared.era)
      e.result.prepared e.result.prepared.jobs e.result.receipts

def HistoricalResidual (pr : HistoricalPrimitives) (root : Branch.Path) (i : Selection.Image) : Prop :=
  ∀ e ∈ i.past.records.take (i.past.records.length - root.records.length), HistoricalEdgeResidual pr e

/-- Independent projected authorization on the original-byte historical stack,
with the checked local append results replacing opaque append meanings. -/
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
      HistoricalEdgeResidual pr ⟨issued, source, parent.state, result⟩ →
      HistoricalSource pr ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

/-- Disable the opaque whole Sapling append callback without removing any
observed comparison, receipt, or unrelated primitive meaning. -/
def withoutSaplingAppend (pr : HistoricalPrimitives) : HistoricalPrimitives :=
  {pr with saplingAppend := fun _ _ => none}

theorem noSaplingAppendMeaning {pr context job receipt} (kind : job.kind = .saplingAppend) :
    ¬ SourceNativeJob (withoutSaplingAppend pr) context job receipt := by
  simp [SourceNativeJob, kind, withoutSaplingAppend]

theorem HistoricalEdgeResidual.withoutSaplingAppend {pr e} (h : HistoricalEdgeResidual pr e) :
    HistoricalEdgeResidual (ProtocolPedersen.withoutSaplingAppend pr) e :=
  ⟨h.1, (NoteTreeValidation.exactNonTreeNativeMeanings_replace pr _ _ _ _
    pr.orchardAppend pr.ironwoodAppend (fun _ _ => none) pr.historyAppend).mpr h.2⟩

theorem HistoricalSource.withoutSaplingAppend {pr path} (h : HistoricalSource pr path) :
    HistoricalSource (ProtocolPedersen.withoutSaplingAppend pr) path := by
  induction h with
  | genesis raw profile block receipt state origin bytes header =>
      exact .genesis raw profile block receipt state origin bytes header
  | step _ prepared residual ih => exact .step ih prepared residual.withoutSaplingAppend

private theorem forward_source {p pr root es path}
    (fwd : Branch.Extension p root es path) (execution : Branch.Certified p root)
    (source : HistoricalSource pr root) (residual : ∀ e ∈ es, HistoricalEdgeResidual pr e) :
    HistoricalSource pr path := by
  induction fwd with
  | here => exact source
  | @next earlier parent issued input result prior observed ih =>
    exact .step (ih (fun e mem => residual e (List.mem_append_left _ mem)))
      (observed.ledgerStep (prior.history execution).ledgerEpoch.1).1.accepted
      (residual ⟨issued,input,parent.state,result⟩ (by simp))

/-- The retained historical root is certified independently of its cached
frontier. The Sapling base is obtained by the executable profile check. -/
structure HistoricalAuthority (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) : Prop where
  execution : Branch.Certified (Selection.primitives (meaning m)) root
  authorized : HistoricalSource pr root
  deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a
  profile : ConcretePedersen.checkProfile root.state.profile = true
  initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla

/-- The actual selected historical cut and chronological modern derivation
share their parent. Retained records identify every modern source scope. -/
structure Across (m : Meaning) (pr : HistoricalPrimitives) (root : Branch.Path) (i : Selection.Image) : Prop where
  certified : Selection.Certified (meaning m) root i
  authorized : HistoricalSource pr i.past
  tree : SaplingTreeAt tree (Branch.occurrences i.past) i.past.state
  activation : i.recent ≠ [] →
    ActivationCut (embed i.past.state) ∧ Configured (embed i.past.state) ∧
      Fidelity (meaning m) (embed i.past.state)
  chain : ∃ xs, Chain (meaning m) (embed i.past.state) xs i.phase.view ∧
    xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source)

/-- Interpret the certified historical path and modern suffix of the same
image, including a freshly issued publication image. This theorem produces
historical source authorization with the Sapling append callback disabled. -/
theorem across {m pr root i} (h : Selection.Certified (meaning m) root i)
    (a : HistoricalAuthority m pr root) (r : HistoricalResidual pr root i) :
    Across m (withoutSaplingAppend pr) root i := by
  obtain ⟨es,fwd⟩ := h.forward
  have source := forward_source fwd a.execution a.authorized.withoutSaplingAppend (by
    intro e mem
    exact (r e (by simpa [fwd.records] using mem)).withoutSaplingAppend)
  have checked : ConcretePedersen.checkProfile i.past.state.profile = true := h.deployment ▸ a.profile
  have activation : i.recent ≠ [] →
      ActivationCut (embed i.past.state) ∧ Configured (embed i.past.state) ∧
        Fidelity (meaning m) (embed i.past.state) := by
    intro active
    obtain ⟨cut,configured⟩ := h.cut active
    exact ⟨cut,configured,embedding_fidelity h.past cut configured
      ((ConcretePedersen.profile_iff _).mp checked) a.initialM⟩
  refine ⟨h,source,h.past.localSapling checked,activation,?_⟩
  by_cases active : i.recent = []
  · refine ⟨[],?_,by rw [active]; rfl⟩
    simp only [Selection.Image.phase,active,RetainedCore.Phase.view]
    exact .origin
  · exact accept_history_of_fidelity (activation active).2.2 h.suffix

end Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
