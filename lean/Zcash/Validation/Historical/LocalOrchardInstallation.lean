module

public import Zcash.Validation.Historical.LocalStateCompletion
public import Zcash.Validation.Historical.LocalOrchardRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical

/-- The locally owned original Orchard occurrence supplied the actual
installed V2 output list. The funding trace of that same completion retains
Sapling and transparent destinations; Orchard notes are not Sapling payouts. -/
structure OrchardInstallation (result : MixedBlockValidation.Accepted) (index : Nat)
    (job : Job) (w : LocalOrchardRecovery.Witness) : Prop where
  source : LocalOrchardRecovery.Source result.checked.scope job w
  receipt : result.receipts[index]? = some w.receipt
  outputs : result.completion.orchardRecovered = w.recoveredOutputs
  amounts : ∀ o ∈ w.recoveredOutputs,
    SourceMoney result.prepared.before.profile.consensus o.value ∧ o.plaintextVersion = 2
  funding : ∃ coinbase, result.prepared.block.transactions.head? = some coinbase ∧
    SourceFundingSatisfied result.prepared.before.profile.consensus (result.prepared.before.height + 1)
      result.prepared.totalSubsidy coinbase result.completion.recovered
  ledger : SourceOrchardEffects result.prepared result.completion result.after

theorem Installed.orchardAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (owner : p.mode.owner job.kind = .orchardRecovery) :
    ∃ w, OrchardInstallation result i job w := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [owner] at source
  obtain ⟨w, made, owned⟩ := source
  have source := LocalOrchardRecovery.produce_sound made
  obtain ⟨fold, folded, installed⟩ := done.folded
  have summary := recovered_from_slot done.aligned folded .orchard atJob atSlot owned source.association.jobs
  have outputs : result.completion.orchardRecovered = w.recoveredOutputs := by
    rw [installed]
    exact summary
  obtain ⟨_, _, _, _, _, _, _, funding, _, _, ledger, _, _, _, amounts, _⟩ := done.rules
  exact ⟨w, done.scope_eq.symm ▸ source, done.aligned.localAt atSlot owned, outputs, outputs ▸ amounts, funding, ledger⟩

/-- A position in the installed output list projects exactly the complete
note at that Action position, even when other actions recover equal values. -/
theorem OrchardInstallation.atAction {result index job w} (h : OrchardInstallation result index job w)
    {i : Nat} {action : Zcash.Pools.Orchard.WireV5.Action.View} (hit : w.view.orchard.actions[i]? = some action) :
    ∃ row, w.rows[i]? = some row ∧ row.index = i ∧ row.action = action ∧
      result.completion.orchardRecovered[i]? = some (row.note.project i) ∧
      (result.receipts[index]?.bind (fun receipt => receipt.orchardPlaintexts[i]?)) = some row.note.plaintext ∧
      SourceMoney result.prepared.before.profile.consensus (Int.ofNat row.note.value) ∧
      (row.note.project i).plaintextVersion = 2 := by
  obtain ⟨row, found, ordinal, original, _, _, _⟩ := h.source.ordered.atAction hit
  rw [Nat.zero_add] at ordinal
  have projected : w.recoveredOutputs[i]? = some (row.note.project i) := by
    simp [LocalOrchardRecovery.Witness.recoveredOutputs, found, ordinal]
  have amount := h.amounts _ (List.mem_of_getElem? projected)
  refine ⟨row, found, ordinal, original, h.outputs.symm ▸ projected, ?_, amount.1, amount.2⟩
  simp [h.receipt, LocalOrchardRecovery.Witness.receipt, found]

end Zcash.Validation.Historical.LocalState
