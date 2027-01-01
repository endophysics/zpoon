module

public import Zcash.Experimental.NU8.Acceptance.LocalRecoverySource
public import Zcash.Runtime.NU8Recovery
import all Zcash.Experimental.NU8.Economics.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateRecovery
open Zcash.Pools.Orchard
open Zcash.Experimental.NU8.Economics
open Recovery.LocalExec

/-- Replay the independent failure relation (the reached successful primitive
    operations followed by the failed rule). This converse preserves the
    exact stopped operation as well as the stage. -/
theorem stops_execute {program : Recovery.Plan α} {stop : Stop}
    (h : Stops primitives program stop) (before : List Recovery.Call) :
    execute program before = .error {stop with calls := before.reverse ++ stop.calls} := by
  induction h generalizing before with
  | failed => simp [execute]
  | domain op next invalid => simp [execute, invalid]
  | refused op next valid refused =>
    have answerAt := (answer_eval outsideProfile op valid).trans refused
    simp [execute, valid, answerAt]
  | width op next valid b result invalid =>
    have answerAt := (answer_eval outsideProfile op valid).trans result
    simp [execute, valid, answerAt, invalid]
  | request op next valid b result size _ ih =>
    have answerAt := (answer_eval outsideProfile op valid).trans result
    simp [execute, valid, answerAt, size, ih, List.reverse_cons, List.append_assoc]

private theorem stops_recover {input stop} (h : Stops primitives (Recovery.plan input) stop) :
    recover input = .error stop := by
  simpa [recover] using stops_execute h []

/-- The selected failed Action has only a valid original prefix. There is
    no requirement on the unstarted suffix or the candidate's final ledger. -/
inductive Rows (job : RecoveryJob) : Nat → List WireV5.Action.View → Nat → Stop → Prop where
  | here (owned : LocalRecovery.InCoinbase job a)
      (stops : Stops primitives (Recovery.plan (a.materialize job.source.bytes)) stop) :
      Rows job i (a :: as) i stop
  | later (owned : LocalRecovery.InCoinbase job a)
      (valid : Recovery.Related primitives (a.materialize job.source.bytes) note)
      (tail : Rows job (i + 1) as bad stop) : Rows job i (a :: as) bad stop

theorem Rows.nonempty {job start as i stop} (rows : Rows job start as i stop) : as.isEmpty = false := by
  cases rows <;> rfl

theorem Rows.run {job start as i stop} (rows : Rows job start as i stop) :
    (LocalRecovery.runRows job start as).refused = some (.note i stop) := by
  induction rows with
  | here owned bad => simp [LocalRecovery.runRows, owned, stops_recover bad]
  | later owned valid tail ih =>
    obtain ⟨calls, accepted⟩ := (recover_iff outsideProfile _ _).mpr valid
    simpa [LocalRecovery.runRows, owned, accepted] using ih

/-- Source geometry for this job follows from the actual prepared first
    transaction. In eras/formats with no selected Ironwood coinbase Actions
    this predicate has no inhabitants; absent or prohibited pools do not
    acquire a recovery obligation. Transcript/adapter stops are excluded. -/
structure Refuses (job : RecoveryJob) (i : Nat) (stop : Stop) : Prop where
  rows : Rows job 0 job.actions i stop
  consensus : stop.stage ≠ .transcript

theorem Refuses.run {sha q c i stop} (prepared : PreparedFrom sha q c)
    (h : Refuses c.job i stop) : (LocalRecovery.run c.job).refused = some (.note i stop) := by
  have source := LocalRecoverySource.extracted prepared.policy
  have owner := prepared.job
  have ready : c.job.ready = true := owner.symm ▸ source.selected.ready
  have cursor : c.job.source.Valid := owner.symm ▸ source.cursor
  simpa [LocalRecovery.run, ready, cursor] using h.rows.run

theorem Refuses.collect {sha q c i stop} (prepared : PreparedFrom sha q c)
    (h : Refuses c.job i stop) : LocalRecovery.collect c.job = .error ((LocalRecovery.Refusal.note i stop).failure) := by
  simp [LocalRecovery.collect, LocalRecovery.Run.replies, h.run prepared]

theorem payout {c r} (recovered : checkRecovery c.job r = .ok ())
    (unpaid : ¬ Payouts c.schedule.required c.prepared.proposal.rows) :
    finish c r = .error (.rejected (.payout)) := by
  have failed := Bool.eq_false_iff.mpr (mt (paid_iff ..).mp unpaid)
  simp only [Economics.finish, recovered, failed, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  rfl

end Zcash.Experimental.NU8.Acceptance.LateRecovery
