module
import all Zcash.Experimental.NU8.Economics.Exec
import all Zcash.Experimental.NU8.Acceptance.Ready

public import Zcash.Experimental.NU8.Acceptance.Admissibility
public import Zcash.Experimental.NU8.Acceptance.CommitmentProgress
public import Zcash.Experimental.NU8.Acceptance.ResolutionRecovery
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives

/-- Determined by the same ordered occurrences and retained economics. No
externally provided funding, manifest, job, parent view or epoch. -/
def Prescription.view (x : Prescription) (q : Scope) : Policy.Prepared :=
  preparedView q x.flight x.block x.checked x.proposal

structure PreparedSource (m : Meaning) (q : Scope) (x : Prescription) : Prop
    extends RawTransition m q x where
  digests : Constructible m.sha q.input x.flight.plan x.block
  resolution : Resolution q x.flight x.block x.checked x.proposal
  coinbase : RecoveryCoinbase (x.view q)
  paid : Economics.Payouts (resolutionSchedule q).required x.proposal.rows

theorem PreparedSource.unchanged {m q x} (s : PreparedSource m q x) :
    q.before.sprout.valueBalance = x.proposal.economics.after.physical.sprout :=
  s.resolution.unchanged

/-- The state prescription installs the assessed physical pools, both
lockboxes and the materialized reserve. Sprout is copied from the parent
because the assessed write at that coordinate is the identity. -/
theorem Resolution.ledger {q : Scope} {x : Prescription}
    (s : Resolution q x.flight x.block x.checked x.proposal) :
    (x.after q.before).balances = x.proposal.economics.after ∧
      (x.after q.before).nsmValueBalance = x.proposal.economics.change.child := by
  refine ⟨?_,rfl⟩
  have frozen := s.unchanged
  rcases same : x.proposal.economics.after with ⟨⟨t,z,sap,orch,iron⟩,d,f⟩
  rw [same] at frozen
  simp only [Prescription.after, State.balances, same, frozen]

/-- Projection used for scoping replies, not a way of issuing a candidate.
A separate theorem constructs the unique candidate on *both* routes. -/
structure Demanded (q : Scope) (x : Prescription) (c : Economics.Candidate) : Prop where
  original : c.original = q
  schedule : c.schedule = resolutionSchedule q
  prepared : c.prepared = x.view q
  job : c.job = Economics.recoveryJob (x.view q)

theorem Demanded.unique {q x c d} (a : Demanded q x c) (b : Demanded q x d) : c = d := by
  have h := a.original.trans b.original.symm
  have i := a.schedule.trans b.schedule.symm
  have j := a.prepared.trans b.prepared.symm
  have k := a.job.trans b.job.symm
  cases c; cases d; congr

/-- No builder, decoder or resolver acceptance is assumed here. At this cut
both maintained routes have produced the *same* private candidate. -/
theorem PreparedSource.complete {m q x} (s : PreparedSource m q x) :
    ∃ c, Economics.prepare m.sha q = .ok c ∧
      Economics.staged (Digest.send m.sha) q = .ok c ∧ Demanded q x c := by
  have f := s.framing.complete
  have check := headerMatch_complete s.commitment
  obtain ⟨c,pc,cs,cp,cj⟩ := s.resolution.prepare f (pureBuilder_complete s.digests) check
  obtain ⟨d,pd,ds,dp,dj⟩ := s.resolution.staged f (stagedBuilder_complete s.digests) check
  have left : Demanded q x c := ⟨(Economics.prepare_sound pc).original,cs,cp,by rw [cj,cp]; rfl⟩
  have right : Demanded q x d :=
    ⟨(Economics.staged_sound (Digest.truth m.sha _) pd).original,ds,dp,by rw [dj,dp]; rfl⟩
  exact ⟨c,pc,(right.unique left) ▸ pd,left⟩

theorem PreparedSource.deferred {m q x} (s : PreparedSource m q x)
    (early : ¬ Header.Eligible q x.block) (b : Backend Id) (sha : b.send = Digest.send m.sha) :
    validateM b q = Except.error .timeDeferred := by
  obtain ⟨c,_,staged,demand⟩ := s.complete
  have deferred : Header.checkM (m := Id) b.header q c.prepared.block = Except.error .timeDeferred := by
    rw [demand.prepared]
    exact Header.Admissible.checkM_deferred _ _ _ _ s.header early b.header
  simp only [validateM, validateWithM, admit, s.domain, ↓reduceIte, bind, pure, sha, staged, deferred,
    beginWithHeader, Except.bind]

end Zcash.Experimental.NU8.Acceptance
