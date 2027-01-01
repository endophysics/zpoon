module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Chain.Historical.Monetary.Ledger
public import Zcash.Validation.Historical.LocalStateVerdicts

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState

/-- The locally owned work and the exact residual observations for one
returned edge, indexed by its retained parent and original bytes. -/
def LocalStateObserved (p : Interpreters) (state : Mode) (authorization : MixedBlockValidation.ReceiptMode)
    (edge : Edge) : Prop :=
  ∃ (scope : MixedBlockValidation.Prepared) (packet : Materialized ⟨state, authorization, scope⟩),
    MixedBlockValidation.PreparedSource p.sha p.blake edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt scope ∧
    prepareBlock edge.before scope.commitments.projection.block edge.source.receivedAt = .ok scope.prepared ∧
    Installed ⟨state, authorization, scope⟩ packet edge.result ∧
    ∃ sprout, MixedBlockValidation.finishFor authorization p.blake p.sinsemilla p.pedersen
      scope packet.receipts sprout = .ok edge.result

theorem LocalStateObserved.monetary {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) (prior : StateInvariant edge.before) :
    Monetary.Installation edge := by
  obtain ⟨scope, packet, original, prepared, done, _⟩ := observed
  refine Monetary.Installation.ofCompletion (by rwa [done.scope_eq]) ?_ done.rules ?_ prior
  · simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared,
      done.scope_eq] using prepared
  · simpa only [MixedBlockValidation.Accepted.prepared, done.scope_eq, Edge.after] using done.accepted

/-- Any retained ancestry premise is used at the actual parent of this edge,
not one recovered from the contender's alleged frontier. -/
theorem LocalStateObserved.historyStep {p state authorization edge earlier}
    (observed : LocalStateObserved p state authorization edge)
    (prior : CheckedHistory.HistoryOf p.blake earlier edge.before) :
    CheckedHistory.HistoryOf p.blake (earlier ++ [occurrence edge]) edge.after := by
  obtain ⟨scope, packet, source, _, _, sprout, finished⟩ := observed
  simpa only [occurrence, Edge.after, ByteArray.extract_zero_size] using
    MixedBlockValidation.finishFor_success_history authorization p.sha p.blake edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt scope packet.receipts edge.result
      earlier source prior finished

/-- Replaying from a certified cut extends the same ordered interpretation
through every newly installed edge. -/
theorem Suffix.localStateHistory {p state authorization base fresh tip earlier}
    (suffix : Suffix base fresh tip)
    (seen : ∀ edge ∈ fresh, LocalStateObserved p state authorization edge)
    (prior : CheckedHistory.HistoryOf p.blake earlier base.state) :
    CheckedHistory.HistoryOf p.blake (earlier ++ fresh.map occurrence) tip.state := by
  induction suffix with
  | here => simpa using prior
  | @next edges parent issued input accepted path ih =>
    have accumulated := ih (fun e mem => seen e (List.mem_append_left _ mem))
    have step := seen _ (List.mem_append_right _ (List.mem_singleton_self _))
    simpa [List.map_append, ← List.append_assoc, Edge.after] using step.historyStep accumulated

/-- Read all locally computed caches and exact ordered source relations
from the actual installed edge. -/
theorem LocalStateObserved.trees {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge)
    (selected : state.trees = true)
    (blake : p.blake = Zcash.Primitives.Blake2b256.hash)
    (sinsemilla : p.sinsemilla = LocalTrees.sinsemilla) (pedersen : p.pedersen = LocalTrees.pedersen) :
    ∃ (scope : MixedBlockValidation.Prepared) (tree : LocalTrees.Result scope),
      scope = edge.result.checked.scope ∧ LocalTrees.Source scope tree ∧ TreeInstallation tree edge.result := by
  obtain ⟨scope, packet, original, _, done, sprout, finished⟩ := observed
  rw [blake] at original finished
  rw [sinsemilla, pedersen] at finished
  obtain ⟨tree, _, source, effects⟩ := done.trees original selected finished
  exact ⟨scope, tree, done.scope_eq.symm, source, effects⟩

/-- Export the original-byte binding of the actual returned preparation for
clients consuming the typed verdict and recovery readbacks. -/
theorem LocalStateObserved.original {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) :
    MixedBlockValidation.PreparedSource p.sha p.blake edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope := by
  obtain ⟨_, _, prepared, _, done, _⟩ := observed
  exact done.scope_eq.symm ▸ prepared

/-- The installed count charges legacy bytes and each source Script's
additional P2SH count, with no count from an unrelated residual job. -/
theorem LocalStateObserved.sigops {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) :
    ∃ plan, Sigops.fromOriginal edge.result.commitments.projection edge.result.prepared = some plan ∧
      Sigops.Replies plan edge.result.receipts ∧ edge.result.completion.sigops = plan.total := by
  obtain ⟨_, _, _, _, done, _, finished⟩ := observed
  simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared, done.scope_eq] using
    done.sigops finished

open Zcash.Primitives.Historical (Job) in
/-- The selected header witness belongs to the actual edge and the same
source-bound preparation, not to an independently replayed contender. -/
theorem LocalStateObserved.headerAt {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge)
    {i : Nat} {job : Job} (scheduled : (authorization.jobs edge.result.checked.scope)[i]? = some job)
    (selected : state.owner job.kind = .header) :
    ∃ w, LocalHeader.Source edge.result.checked.scope job w ∧ edge.result.receipts[i]? = some w.receipt := by
  obtain ⟨_, _, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨w, original, row⟩ := done.headerAt scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ original, row⟩

open Zcash.Primitives.Historical (Job) in
/-- The real accepted Script row retains the locally executed VM path and
additional count from that original transaction and its resolved outputs. -/
theorem LocalStateObserved.scriptsAt {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge)
    {i : Nat} {job : Job} (scheduled : (authorization.jobs edge.result.checked.scope)[i]? = some job)
    (selected : state.owner job.kind = .scripts) :
    ∃ w, LocalScript.Source edge.result.checked.scope job w ∧ edge.result.receipts[i]? = some w.receipt := by
  obtain ⟨_, _, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨w, original, row⟩ := done.scriptsAt scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ original, row⟩

open Zcash.Primitives.Historical (Job) in
/-- The accepted commitment uses the retained parent's pre-advance history
root and the edge's ordered authorization leaves, even on a history reset. -/
theorem LocalStateObserved.commitmentAt {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge)
    (blake : p.blake = Zcash.Primitives.Blake2b256.hash)
    {i : Nat} {job : Job} (scheduled : (authorization.jobs edge.result.checked.scope)[i]? = some job)
    (selected : state.owner job.kind = .commitment) :
    ∃ w, LocalCommitment.Source edge.result.checked.scope job w ∧ edge.result.receipts[i]? = some w.receipt ∧
      edge.result.checked.combined = some w.combined ∧ edge.result.completion.blockCommitment = some w.combined := by
  obtain ⟨_, _, _, _, done, _, finished⟩ := observed
  rw [done.scope_eq] at scheduled
  rw [blake] at finished
  obtain ⟨w, original, row, combined, installed⟩ := done.commitmentInstalledAt finished scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ original, row, combined, installed⟩

end Zcash.Chain.Historical.Branch
