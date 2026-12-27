module

public import Zcash.Chain.Historical.RecoveryKeyBranch

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)

/-- The selected checker ran on this occurrence. The history supplies genesis,
    earlier checked transitions and the ledger origin, not native meanings. -/
structure Step (selection : Profile) (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (receivedAt : Nat) (result : MixedBlockValidation.Accepted) : Prop where
  prior : ∃ blocks, MixedExecutionHistory sha hash blocks before
  observed : MixedStepObservation sha hash before raw receivedAt result
  gate : check result.checked.scope result.receipts selection = .ok ()

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {before : State}
  {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted} {selection : Profile}

theorem Step.ofPure {sinsemilla pedersen scope receipts}
    (prior : MixedExecutionHistory sha hash blocks before)
    (prepared : MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finish hash sinsemilla pedersen scope receipts selection = .ok result) :
    Step selection sha hash before raw receivedAt result :=
  ⟨⟨blocks, prior⟩, .pure prepared (finish_checked ok).2, finish_success_gate ok⟩

open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful) in
open Zcash.Commitments.History (HashCall) in
theorem Step.ofStaged {scope receipts plan job noteJob}
    (prior : MixedExecutionHistory sha hash blocks before)
    (digest : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (blake : List Request → List Reply)
    (st : ∀ req, Sha256.Batch.Truthful sha req (digest req))
    (bt : ∀ req, Truthful hash req (blake req))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (ht : ∀ call req replies, history call req = .ok replies → Truthful hash [req] replies)
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful pedersen sapling)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : MixedBlockValidation.prepareExactM (m := Id) digest blake job before
      ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finishM (m := Id) blake history note sapling job noteJob scope receipts selection = .ok result) :
    Step selection sha hash before raw receivedAt result :=
  ⟨⟨blocks, prior⟩, .staged digest blake st bt history ht note nt sapling pt job noteJob planned count bound
    prepared (finishM_checked ok).2, finish_success_gate (staged_success_pure hash blake bt history ht note nt sapling pt ok)⟩

private theorem recordedStep {interp : Interpreters} {path : Path} {edge : Edge}
    (history : Certified interp path) (member : edge ∈ path.records) (checked : RecoveryKeyChecked edge selection) :
    Step selection interp.sha interp.blake edge.before edge.source.raw edge.source.receivedAt edge.result := by
  induction history with
  | genesis => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨⟨_, prior.mixed⟩, observed.sapling.observation, checked⟩
    · exact ih earlier

/-- Both the retained prefix and every newly issued replacement edge carry
    the check. The caller does not postulate successful recovery on an edge. -/
theorem Step.ofSwitch {interp : Interpreters} {checker : Checker Id} {c : Controller} {keys blocks} {edge : Edge}
    (sound : RecoveryKeyRefines interp checker selection) (prior : RecoveryKeyCertified interp c.active selection)
    (success : (switchM checker c keys blocks).failure = none)
    (member : edge ∈ (switchM checker c keys blocks).published.active.records) :
    Step selection interp.sha interp.blake edge.before edge.source.raw edge.source.receivedAt edge.result := by
  have installed := (sound.switch_success prior success).1
  exact recordedStep (interp := interp) installed.history member (installed.checked member)

/-- Combined indexed note and installed-state conclusions, with no global
    provider premise. The two pools have different payout obligations. -/
def SaplingResult (p : SaplingPrimitives) (selection : Profile) (sha : Sha256.Interpretation)
    (hash : Blake2b256.Interpretation) (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) (v : ActionAuthorization.TxView) (r : Receipt) : Prop :=
  SaplingRecovery.AcceptedBundle (Zcash.Pools.Sapling.Recovery.keyPrimitives p) raw result v r ∧
  SaplingEntries p v result.prepared.block.rawSha256 0 (SaplingAuthorization.componentOf v).outputs
    r.saplingRecovery result.completion.recovered selection.sapling ∧
  SourceMixedPoolComposition sha hash before raw receivedAt result ∧
  SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after

def IronwoodResult (p : IronwoodPrimitives) (selection : Profile) (sha : Sha256.Interpretation)
    (hash : Blake2b256.Interpretation) (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) (v : Zcash.Transaction.V6.View) (r : Receipt) : Prop :=
  IronwoodRecovery.AcceptedBundle (Zcash.Pools.Orchard.Recovery.keyPrimitives p) raw result v r ∧
  IronwoodEntries p v result.prepared.block.rawSha256 0 v.ironwood.actions r.ironwoodRecovery
    result.completion.ironwoodRecovered selection.ironwood ∧
  SourceMixedPoolComposition sha hash before raw receivedAt result ∧
  SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after

theorem Step.sapling {v r} {p : SaplingPrimitives} (step : Step selection sha hash before raw receivedAt result)
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (present : (SaplingAuthorization.componentOf v).outputs ≠ []) (response : SaplingRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.saplingRecovery, Zcash.Pools.Sapling.Recovery.Covers selection.sapling p t.calls) :
    SaplingResult p selection sha hash before raw receivedAt result v r := by
  obtain ⟨_, prior⟩ := step.prior
  exact saplingSelected (p := p) prior step.observed step.gate selected present response covered

theorem Step.ironwood {v r} {p : IronwoodPrimitives} (step : Step selection sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.ironwoodRecovery, Zcash.Pools.Orchard.Recovery.Covers selection.ironwood p t.calls) :
    IronwoodResult p selection sha hash before raw receivedAt result v r := by
  obtain ⟨_, prior⟩ := step.prior
  exact ironwoodSelected (p := p) prior step.observed step.gate selected response covered

end Zcash.Validation.Historical.RecoveryKeys
