module

public import Zcash.Experimental.NU8.Economics.Exec
import all Zcash.Experimental.NU8.Economics.Exec
public import Zcash.Experimental.NU8.Economics.ScheduleProofs
public import Zcash.Experimental.NU8.Policy.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Primitives Zcash.Transaction.V7.Shielded.Laws

structure PreparedFrom (sha : Sha256.Interpretation) (s : Acceptance.Scope) (c : Candidate) : Prop where
  original : c.original = s
  schedule : Schedule s.before c.schedule
  policy : Policy.PreparedFrom sha (s.request c.schedule.scope) c.prepared
  job : c.job = recoveryJob c.prepared

theorem prepare_sound {sha s c} (ok : prepare sha s = .ok c) : PreparedFrom sha s c := by
  simp only [prepare,prepareWith, bind_ok, map_ok, pure_ok, plan_iff] at ok
  obtain ⟨schedule,ready,p,prepared,rfl⟩ := ok
  exact ⟨rfl,ready,Policy.prepare_pure prepared,rfl⟩

theorem staged_sound {sha send s c}
    (truth : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel s.input.job send))
    (ok : staged send s = .ok c) : PreparedFrom sha s c := by
  simp only [staged,prepareWith, bind_ok, map_ok, pure_ok, plan_iff] at ok
  obtain ⟨schedule,ready,p,prepared,rfl⟩ := ok
  exact ⟨rfl,ready,Policy.prepare_staged truth prepared,rfl⟩

/-- Supported construction at the staged boundary: the independent schedule,
the one policy resolution, and no further authorization are needed. -/
theorem prepare_complete {sha s schedule p} (ready : Schedule s.before schedule)
    (resolved : Policy.prepare (s.request schedule.scope) (Policy.pureBuilder sha s.input) = .ok p) :
    ∃ c, prepare sha s = .ok c ∧ c.schedule = schedule ∧ c.prepared = p := by
  simp only [prepare,prepareWith, bind_ok, map_ok, pure_ok, plan_iff]
  exact ⟨_,⟨_,ready,_,resolved,rfl⟩,rfl,rfl⟩

end Zcash.Experimental.NU8.Economics
