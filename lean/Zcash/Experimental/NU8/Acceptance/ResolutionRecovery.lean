module

public import Zcash.Experimental.NU8.Acceptance.Resolution
public import Zcash.Experimental.NU8.Economics.RecoveryProofs
import all Zcash.Experimental.NU8.Economics.RecoveryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance

/-- The first resolved coinbase retains its original frame and, for V6, the
wire view and identity from which its recovery actions are read. -/
inductive RecoveryCoinbase (p : Policy.Prepared) : Prop where
  | v5 (row : Coins.Resolved) (body : Zcash.Validation.Historical.V5Projection.Body)
      (first : p.proposal.rows.head? = some row)
      (frame : row.frame.body = .old (.v5 body)) : RecoveryCoinbase p
  | v6 (row : Coins.Resolved) (view : Zcash.Transaction.V6.View)
      (id : Zcash.Transaction.Identity.V6.TxId)
      (first : p.proposal.rows.head? = some row)
      (frame : row.frame = ⟨row.frame.request, Coins.digestPoint id.raw,
        .old (.v6 (Zcash.Validation.Historical.V6Projection.fields view))⟩)
      (source : Zcash.Transaction.Identity.V6.ExactDigest Zcash.Primitives.Blake2b256.Model.hash
        row.frame.request.source id view) : RecoveryCoinbase p
  | v7 (row : Coins.Resolved) (view : Zcash.Transaction.Digest.V7.Joined)
      (roots : Zcash.Transaction.Digest.V7.Result)
      (first : p.proposal.rows.head? = some row)
      (frame : row.frame.body = .modern view roots) : RecoveryCoinbase p

theorem RecoveryCoinbase.of_original {p : Policy.Prepared} {row : Coins.Resolved}
    (first : p.proposal.rows.head? = some row)
    (original : Coins.Original p.request.parameters row.frame.request row.frame) :
    RecoveryCoinbase p := by
  cases body : row.frame.body with
  | old legacy =>
    cases legacy with
    | v5 b => exact .v5 row b first body
    | v6 b =>
      obtain ⟨v, id, frame, source, _⟩ := Economics.originalV6 original body
      exact .v6 row v id first frame source
  | modern v roots => exact .v7 row v roots first body

theorem RecoveryCoinbase.ready {p} (h : RecoveryCoinbase p) :
    (Economics.recoveryJob p).ready = true := by
  cases h with
  | v5 row body first frame => exact (Economics.recoveryJob_v5 p row body first frame).2.2
  | v6 row view id first frame source =>
    exact (Economics.recoveryJob_v6 p row view id first frame source).2.2
  | v7 row view roots first frame => exact (Economics.recoveryJob_v7 p row view roots first frame).2.2

/-- Recovery is described by associated primitive conversations and exact
payouts, not by a successful recovery check. -/
theorem finish_resolution {c : Economics.Candidate} {r : Economics.Replies}
    {prim : Zcash.Pools.Orchard.Recovery.Primitives}
    (same : r.job = c.job) (job : c.job = Economics.recoveryJob c.prepared)
    (coinbase : RecoveryCoinbase c.prepared)
    (rows : Economics.CompleteRows prim c.job.source.bytes c.job.rawSha256 c.job.branchId 0
      c.job.actions r.ironwoodRecovery r.recoveredOutputs)
    (paid : Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ x, Economics.finish c r = .ok x ∧ x.candidate = c ∧ x.replies = r := by
  have ready : c.job.ready = true := by rw [job]; exact coinbase.ready
  obtain ⟨x, ok⟩ := Economics.finish_complete (Economics.checkRecovery_complete same ready rows) paid
  exact ⟨x, ok, (Economics.finish_iff ..).mp ok |>.2.2.1,
    (Economics.finish_iff ..).mp ok |>.2.2.2⟩

end Zcash.Experimental.NU8.Acceptance
