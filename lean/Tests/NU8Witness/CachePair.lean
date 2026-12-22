module

public import Tests.NU8Witness.Cache
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Zcash.Commitments.History.NodeSpec
import all Zcash.Commitments.History.FrontierSpec
import all Zcash.Commitments.History.FrontierExec
import all Zcash.Commitments.History.CacheExec

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Primitives Zcash.Commitments.History Zcash.Experimental.NU8.Acceptance

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def joined := parentValue Blake2b256.Model.hash History.epoch firstLeaf secondLeaf
private def pairFrontier : Frontier := ⟨2,3,[⟨⟨0,1,2⟩,joined⟩]⟩

theorem pairFits : Node.Fits History.epoch.format
    (parentValue Blake2b256.Model.hash History.epoch firstLeaf secondLeaf) := by
  decide +kernel

-- Only the metadata and the single carry are computed here. The node digest
-- stays symbolic in both the canonical bytes and the final one-peak root.
private theorem carryPair : Plan.eval Blake2b256.Model.hash
    (appendPlan History.epoch firstFrontier secondLeaf) = .ok pairFrontier := by
  have cap : cacheCapacity (firstFrontier.leafCount + 1) = true := by decide +kernel
  simp only [appendPlan, cap, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem exportPair (root : Zcash.Types.Hash32) :
    ∃ out, History.exportCache History.epoch pairFrontier root = .ok out := by
  have layout : peakLayout 2 = [⟨0,1,2⟩] := by decide +kernel
  have links : PeakLayout.EntryLinks ⟨0,1,2⟩ := by decide
  have range : SourcePeakRange 499 ⟨⟨0,1,2⟩,joined⟩ := by decide +kernel
  have fits : Node.Fits History.epoch.format joined := pairFits
  have nodes : persistentNodes 2 = 3 := by decide +kernel
  simp [History.exportCache, pairFrontier, nodes, layout, Cache.writePeaks, Cache.writePeak,
    show joined.firstHeight = 499 from rfl, links, range, encodeNode, fits, Except.mapError,
    bind, Except.bind, pure, Except.pure]

theorem pairChild :
    match Plan.eval Blake2b256.Model.hash (appendPlan History.epoch firstFrontier secondLeaf) with
    | .error _ => True
    | .ok advanced => ∃ first rest root, ∃ out : Zcash.Commitments.Historical.History,
        advanced.peaks = first :: rest ∧ BagFits Blake2b256.Model.hash History.epoch first.node rest ∧
        SourceRoot Blake2b256.Model.hash History.epoch advanced root ∧ out.root = root ∧
        History.CacheRepresentation History.epoch 499 500 out advanced := by
  rw [carryPair]
  let root := historyDigest Blake2b256.Model.hash History.epoch (sourceBytes .v3 joined)
  obtain ⟨out,exported⟩ := exportPair root
  exact ⟨_,[],root,out,rfl,.nil pairFits,⟨_,[],joined,rfl,.nil,rfl⟩,
    (History.exportCache_identity exported).2,
    History.exportCache_representation_at exported rfl (by decide)⟩

end Tests.NU8Witness
