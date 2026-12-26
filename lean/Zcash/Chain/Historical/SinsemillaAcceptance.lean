module

public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Validation.Historical.ConcreteSinsemillaProofs

@[expose] public section

namespace Zcash.Chain.Historical.Sinsemilla

open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Sinsemilla (tree)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Commitments.History (HashCall)
open MixedBlockValidation (finishConcreteSinsemilla finishConcreteSinsemilla_eq
  finishMConcreteSinsemilla finishMConcreteSinsemilla_id)

/-- The branch's single tree interpretation for both Orchard and Ironwood. -/
def interpreters (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (pedersen : Pedersen) : Branch.Interpreters := ⟨sha, hash, tree, pedersen⟩

abbrev Observed (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (pedersen : Pedersen) :=
  Branch.Observed sha hash tree pedersen

abbrev History (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (pedersen : Pedersen) :=
  Branch.Certified (interpreters sha hash pedersen)

/-- Lift the opt-in pure route on exact bytes to a branch step. -/
theorem Observed.ofPure {sha hash pedersen} {e : Branch.Edge}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    (prepared : MixedBlockValidation.prepare sha hash e.before ⟨e.source.raw, 0, e.source.raw.size⟩
      e.source.receivedAt = .ok scope)
    (accepted : finishConcreteSinsemilla hash pedersen scope receipts = .ok e.result) :
    Observed sha hash pedersen e := by
  rw [finishConcreteSinsemilla_eq] at accepted
  exact .pure prepared accepted

/-- Lift the opt-in staged route at the same original, checked parent and
receipts. No provider contract includes the local compression exchanges. -/
theorem Observed.ofStaged {sha hash pedersen} {e : Branch.Edge}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (blakeExchange : List Request → List Reply)
    (shaTruth : ∀ req, Sha256.Batch.Truthful sha req (shaExchange req))
    (blakeTruth : ∀ req, Truthful hash req (blakeExchange req))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, historyExchange call req = .ok replies → Truthful hash [req] replies)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange) (job noteJob : Nat)
    (planned : MixedBlockProjection.planExact ⟨e.source.raw, 0, e.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : MixedBlockValidation.prepareExactM (m := Id) shaExchange blakeExchange job e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt = .ok scope)
    {observe : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) → Unit}
    (accepted : finishMConcreteSinsemilla (m := Id) blakeExchange historyExchange saplingExchange
      job noteJob scope receipts observe = .ok e.result) :
    Observed sha hash pedersen e := by
  rw [finishMConcreteSinsemilla_id] at accepted
  exact .staged shaExchange blakeExchange shaTruth blakeTruth historyExchange historyTruth
    ConcreteSinsemilla.exchange ConcreteSinsemilla.truthful saplingExchange saplingTruth job noteJob
    planned count bound prepared accepted

/-- The local observation extends the very same retained branch. -/
theorem History.step {sha hash pedersen} {parent : Branch.Path} {issued input result}
    (history : History sha hash pedersen parent)
    (observed : Observed sha hash pedersen ⟨issued, input, parent.state, result⟩) :
    History sha hash pedersen ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩ :=
  Branch.BranchHistory.step history observed

/-- The checked original and the interpreted MMR installation refer to the
same returned state, with no opaque native history-append premise. -/
theorem Observed.installed {sha hash pedersen e} (step : Observed sha hash pedersen e) :
    Branch.SourceEdge sha hash e ∧
      prepareBlock e.before e.result.commitments.projection.block e.source.receivedAt = .ok e.result.prepared ∧
      CheckedHistory.finalize hash e.result.prepared e.result.receipts = .ok e.after :=
  (Branch.Observed.note step).observation.source

/-- For conditional receipt semantics, require only the still-external job
meanings. The four compared appends retain exact shape and coverage, but
none need a NativeJob meaning to establish the constructed installation. -/
theorem Observed.nonTreeNativeMeanings {sha hash pedersen e} (step : Observed sha hash pedersen e)
    (primitives : HistoricalPrimitives)
    (native : ∀ job receipt, (job, receipt) ∈ e.result.prepared.jobs.zip e.result.receipts →
      job.kind ≠ .historyAppend → job.kind ≠ .orchardAppend → job.kind ≠ .ironwoodAppend → job.kind ≠ .saplingAppend →
      SourceNativeJob primitives
        (nextNativeContext e.source.raw e.result.prepared.before e.result.prepared.block e.result.prepared.era) job receipt) :
    NoteTreeValidation.ExactNonTreeNativeMeanings primitives
      (nextNativeContext e.source.raw e.result.prepared.before e.result.prepared.block e.result.prepared.era)
      e.result.prepared e.result.prepared.jobs e.result.receipts := by
  obtain ⟨_, scope, receipts, _, accepted⟩ := (Branch.Observed.note step).completion
  obtain ⟨_, scopeEq, receiptEq, _, _, _⟩ := MixedBlockValidation.finish_success_steps hash scope receipts e.result accepted
  have preparedEq : e.result.prepared = scope.prepared := congrArg MixedBlockValidation.Prepared.prepared scopeEq
  rw [preparedEq, receiptEq] at native ⊢
  exact MixedBlockValidation.finish_nonTreeNativeMeanings accepted primitives e.source.raw native

end Zcash.Chain.Historical.Sinsemilla
