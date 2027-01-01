module

public import Zcash.Runtime.Historical.LocalSourceRecovery
public import Zcash.Validation.Historical.LocalStateCompletion
import all Zcash.Runtime.Historical.LocalSourceRecovery
import all Zcash.Validation.Historical.SaplingRecoveryExec
import all Zcash.Validation.Historical.IronwoodRecoveryExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion.LocalSourceRecovery

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives.Historical

private theorem exclusive_of_checks {p : Plan} {rows sapling ironwood}
    (s : SaplingRecovery.check p.scope.commitments.projection p.scope.prepared rows sapling = .ok ())
    (i : IronwoodRecovery.check p.scope.commitments.projection p.scope.prepared rows ironwood = .ok ()) :
    ∀ r ∈ rows, exclusiveReceipt r := by
  unfold SaplingRecovery.check at s
  unfold IronwoodRecovery.check at i
  split at s
  · contradiction
  · rename_i sapling
    split at i
    · contradiction
    · rename_i ironwood
      intro r mem
      refine ⟨?_, ?_⟩
      · intro kind
        cases h : r.saplingRecovery with
        | nil => rfl
        | cons a rest =>
          exact (sapling (List.any_eq_true.mpr ⟨r, mem, by
            have different : (r.job.kind != .coinbaseRecovery) = true := by
              cases k : r.job.kind <;> first | rfl | simp_all
            simp only [different,h,List.isEmpty_cons,Bool.not_false,Bool.and_self]⟩)).elim
      · intro kind
        cases h : r.ironwoodRecovery with
        | nil => rfl
        | cons a rest =>
          exact (ironwood (List.any_eq_true.mpr ⟨r, mem, by
            have different : (r.job.kind != .ironwoodCoinbaseRecovery) = true := by
              cases k : r.job.kind <;> first | rfl | simp_all
            simp only [different,h,List.isEmpty_cons,Bool.not_false,Bool.and_self]⟩)).elim

/-- The selected packet and the two reached association guards give the
source recovery relation without an independent residual-row hygiene axiom. -/
theorem ofInstalled {sha blake before cursor time p packet result}
    (prepared : MixedBlockValidation.PreparedSource sha blake before cursor time p.scope)
    (done : Installed p packet result)
    (recovery : p.mode.recovery = true) (orchardRecovery : p.mode.orchardRecovery = true)
    (sapling : SaplingRecovery.check p.scope.commitments.projection p.scope.prepared result.receipts
      result.completion.recovered = .ok ())
    (ironwood : IronwoodRecovery.check p.scope.commitments.projection p.scope.prepared result.receipts
      result.completion.ironwoodRecovered = .ok ()) :
    OriginalOutputs p.scope result.completion.recovered result.completion.orchardRecovered
      result.completion.ironwoodRecovered := by
  obtain ⟨fold, folded, same⟩ := done.folded
  have exclusive := exclusive_of_checks (p := p) sapling ironwood
  obtain ⟨_, s⟩ := saplingPacket prepared recovery done.produced done.aligned folded
    (fun r mem => (exclusive r mem).1)
  obtain ⟨_, i⟩ := ironwoodPacket prepared recovery done.produced done.aligned folded
    (fun r mem => (exclusive r mem).2)
  have o := orchardPacket prepared orchardRecovery done.produced done.aligned folded
  rw [same]
  exact ⟨s,o,i⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion.LocalSourceRecovery
