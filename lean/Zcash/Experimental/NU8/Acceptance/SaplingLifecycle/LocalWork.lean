module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalReplay
public import Zcash.Experimental.NU8.Selection.LiveBook

public section
namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Experimental.NU8.Selection

/-- The locally discharged jobs are not native receipts. Work comes from
original header admission and the checked installation, not that schedule. -/
private theorem historicalTotal {p keys path} (retained : Branch.RetainedLocal p keys path) :
    Zcash.Chain.Historical.Selection.SourceTotal path path.state.chainWork := by
  induction retained with
  | common certified => exact Zcash.Chain.Historical.Selection.stored_total certified
  | @step parent issued input result _ observed ih =>
    obtain ⟨out,same,h,_⟩ := observed
    cases same
    have bound := h.preparation.binding
    obtain ⟨_,_,⟨_,_,_,_,_,canonical,_⟩⟩ := h.preparation.admission.header
    obtain ⟨target,decoded,_⟩ := canonical
    change Zcash.Header.Compact.decodeCompact out.result.commitments.projection.block.nBits = some target at decoded
    have hw : Zcash.Header.Compact.workFor out.result.prepared.block.nBits = some (2 ^ 256 / (target + 1)) := by
      rw [show out.result.prepared.block = out.result.commitments.projection.block from bound.2.1]
      simp [Zcash.Header.Compact.workFor, decoded]
    obtain ⟨_,_,_,_,_,_,_,_,_,effects,_⟩ := h.transition
    have score := effects.2.2.2.1
    change out.result.after.chainWork = out.result.prepared.before.chainWork +
      (Zcash.Header.Compact.workFor out.result.prepared.block.nBits).getD 0 at score
    rw [show out.result.prepared.before = parent.state from bound.1, hw] at score
    change Zcash.Chain.Historical.Selection.SourceTotal _ out.result.after.chainWork
    rw [score]
    exact .step ih ((Zcash.Header.Compact.workFor_eq_some_iff _ _).mp hw)

private theorem suffixTotal {m past tip}
    (base : Zcash.Chain.Historical.Selection.SourceTotal past past.state.chainWork)
    (start : Fidelity m (embed past.state)) (active : Active m past tip) :
    Selection.SourceTotal past (tip.records.map RetainedCore.Edge.source) tip.state.view.chainWork ∧
      Fidelity m tip.state.view := by
  induction active with
  | root atStart =>
    unfold Root at atStart
    subst_vars
    exact ⟨.base base,start⟩
  | @next path issued input prior ok sound ih =>
    obtain ⟨build,c,w,replies,auth,trees,mmr,step⟩ := sound ih.2
    obtain ⟨_,_,_,_,_,_,bits,compact⟩ := step.header
    rw [bits] at compact
    have contribution : Contribution input w.header.work := ⟨_,step.original.bytes.wire,compact⟩
    have work : ok.after.chainWork = path.state.view.chainWork + w.header.work := step.writes.work
    obtain ⟨previous,faithful⟩ := ih.2
    refine ⟨?_,_,step.extendsTrees previous faithful⟩
    change Selection.SourceTotal past (input :: path.records.map RetainedCore.Edge.source) ok.after.chainWork
    rw [work]
    exact .step ih.1 contribution

/-- Independent source total for any replayed image, including a historical
contender that has not activated. No `Branch.Certified` of a local edge. -/
theorem LocalReplay.total {m keys image} (h : LocalReplay m keys image) :
    Selection.SourceTotal image.past (image.recent.map RetainedCore.Edge.source) image.work := by
  have base := historicalTotal h.historical
  by_cases empty : image.recent = []
  · simpa only [Image.work,Image.phase,empty,List.map_nil] using Selection.SourceTotal.base base
  · rw [work_view]
    exact (suffixTotal base (h.activation empty) h.modern).1

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
