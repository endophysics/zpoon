module

public import Zcash.Chain.Historical.SaplingLocalRecovery

@[expose] public section

namespace Zcash.Tests.SaplingLocalRecovery

open Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Pools.Sapling
open SaplingGroth16 RecoveryKeys
open SaplingAuthorization (componentOf)

/-- The order observed on the accepted H108 candidate. The original slot is
    four and the returned receipt slot is three (all indices zero-based). -/
def h108PreparedKinds : List JobKind :=
  [.header, .scripts, .sapling, .orchardVerify, .coinbaseRecovery, .orchardCoinbaseRecovery,
    .sproutAppend, .saplingAppend, .orchardAppend, .historyAuthCommitment, .historyAppend]

set_option maxHeartbeats 600000 in
/-- Consume the exact local public validation result. The receipt indices are
    derived from the observed original layout, not assumed for the result.
    The note installed at its own output index is the one replayed from the
    original bytes; neither native authorization nor full receipt shapes are
    arguments of this client. -/
theorem h108Shifted {keys sha blake sinsemilla pedersen before raw time receipts}
    {accepted : LocalAccepted keys} {view r i a} {p : SaplingPrimitives}
    (done : validateExactLocal keys sha blake sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (invariant : StateInvariant before) (height : before.height = 107)
    (prepared : accepted.result.prepared.jobs.map Job.kind = h108PreparedKinds)
    (checked : check accepted.result.checked.scope accepted.result.receipts {} .localOnly = .ok ())
    (selected : SaplingRecovery.selected accepted.result.commitments.projection = some (.v5 view))
    (response : SaplingRecovery.responses accepted.result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.KeyResidual p.aead t.calls)
    (found : view.sapling.outputs[i]? = some a) :
    accepted.result.after.height = 108 ∧
    SaplingRecovery.ReceiptPosition .localOnly accepted.result r 4 3 ∧
    accepted.result.receipts[4]? ≠ some r ∧
    LocalRecoveryContext sha blake before raw time accepted.result r ∧
    ∃ t n, r.saplingRecovery[i]? = some t ∧
      Recovery.check (a.materialize raw) t.calls = .ok n ∧
      accepted.result.completion.recovered[i]? = some (n.project i) := by
  let result := accepted.result
  have step := LocalStep.ofExact done
  have nonempty : (componentOf (.v5 view)).outputs ≠ [] := by
    intro nil
    change view.sapling.outputs = [] at nil
    simp [nil] at found
  obtain ⟨bundle, _, context⟩ := saplingInstalledLocal step invariant checked selected nonempty response residual
  obtain ⟨source, residualSlot, position⟩ := bundle.position
  have layout : result.prepared.jobs.map Job.kind = h108PreparedKinds := prepared
  have kindAt : (result.prepared.jobs.map Job.kind)[4]? = some .coinbaseRecovery := by rw [layout]; rfl
  rw [List.getElem?_map] at kindAt
  cases atFour : result.prepared.jobs[4]? with
  | none => simp [atFour] at kindAt
  | some job =>
    have jobKind : job.kind = .coinbaseRecovery := by simpa [atFour] using kindAt
    have member : job ∈ SaplingRecovery.jobs result.prepared :=
      List.mem_filter.mpr ⟨List.mem_of_getElem? atFour, by rw [jobKind]; rfl⟩
    rw [bundle.schedule] at member
    have bound : job = r.job := by simpa using member
    have same := position.2.2.2.2.2 4 (by simpa only [bound] using atFour)
    subst source
    have rank : SaplingRecovery.dispatchedOrdinal .localOnly result.prepared 4 = 3 := by
      change ((result.prepared.jobs.take 4).filter fun j => j.kind != .sapling).length = 3
      let kept := (result.prepared.jobs.take 4).filter ((· != .sapling) ∘ Job.kind)
      change kept.length = 3
      rw [← List.length_map (as := kept) Job.kind]
      dsimp only [kept]
      rw [← List.filter_map, List.map_take, layout]
      rfl
    have slot := position.2.2.2.2.1.trans rank
    subst residualSlot
    have wrongSlot : result.receipts[4]? ≠ some r := by
      intro wrong
      have localJobs := step.source.toLocalCompletion.receiptJobs
      have wrongJob : (MixedBlockValidation.residualJobs result.checked.scope)[4]? = some r.job := by
        rw [← localJobs, List.getElem?_map, wrong]; rfl
      have kindBefore : ((MixedBlockValidation.residualJobs result.checked.scope).map Job.kind)[4]? =
          some .orchardCoinbaseRecovery := by
        change (((result.prepared.jobs.filter ((· != .sapling) ∘ Job.kind)).map Job.kind))[4]? = _
        rw [← List.filter_map, layout]
        rfl
      simp only [List.getElem?_map, wrongJob, ← bound, Option.map_some, jobKind] at kindBefore
      contradiction
    obtain ⟨_, t, o, note, atTrace, _, atOutput, entry, replay⟩ := bundle.outputAt found
    exact ⟨step.coordinates.2.trans (congrArg (· + 1) height), position, wrongSlot, context,
      t, note, atTrace, replay.1, entry.projected ▸ atOutput⟩

#print axioms Zcash.Validation.Historical.RecoveryKeys.saplingSelectedLocal
#print axioms Zcash.Validation.Historical.RecoveryKeys.saplingV4InstalledLocal
#print axioms Zcash.Chain.Historical.Branch.RetainedLocal.saplingRecoveryAt
#print axioms h108Shifted

end Zcash.Tests.SaplingLocalRecovery
