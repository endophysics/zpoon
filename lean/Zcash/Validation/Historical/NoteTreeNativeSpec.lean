import Zcash.Validation.Historical.NativeSpec

namespace Zcash.Validation.Historical.NoteTreeValidation

open Zcash.Types Zcash.Primitives.Historical

/-- The native append operations remain *redundant comparisons*. Every slot
still has exact coverage and shape; only the three compared whole-operation
meanings are left out. This relation does not weaken proof, signature,
recovery, other-pool append, or script meanings. -/
def ExactNonTreeNativeMeanings (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (prepared : Prepared) (jobs : List Job) (receipts : List Receipt) : Prop :=
  ExactNativeReceiptShapes prepared jobs receipts ∧
    ∀ job receipt, (job, receipt) ∈ jobs.zip receipts → job.kind ≠ .historyAppend →
      job.kind ≠ .orchardAppend → job.kind ≠ .ironwoodAppend →
      SourceNativeJob primitives context job receipt

/-- Vary the compared callbacks arbitrarily without changing the residual
native premise. In particular it cannot imply the old opaque append truth. -/
theorem exactNonTreeNativeMeanings_replace (primitives : HistoricalPrimitives)
    (context : NativeBlockContext) (prepared : Prepared) (jobs : List Job) (receipts : List Receipt)
    (orchard ironwood : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray))
    (history : NativeBlockContext → ByteArray → ByteArray → ByteArray →
      Option Zcash.Commitments.Historical.History → Option Zcash.Commitments.Historical.History) :
    ExactNonTreeNativeMeanings ({ primitives with
      orchardAppend := orchard
      ironwoodAppend := ironwood
      historyAppend := history }) context prepared jobs receipts ↔
    ExactNonTreeNativeMeanings primitives context prepared jobs receipts := by
  constructor <;> intro ⟨shape, meanings⟩ <;> refine ⟨shape, ?_⟩ <;>
    intro job receipt aligned otherHistory otherOrchard otherIronwood <;>
    have old := meanings job receipt aligned otherHistory otherOrchard otherIronwood <;>
    cases kind : job.kind <;>
    first
    | exact False.elim (otherHistory kind)
    | exact False.elim (otherOrchard kind)
    | exact False.elim (otherIronwood kind)
    | simpa only [SourceNativeJob, kind, SourceHeaderPrimitive, SourceOrchardVerification,
        SourceIronwoodVerification] using old

end Zcash.Validation.Historical.NoteTreeValidation
