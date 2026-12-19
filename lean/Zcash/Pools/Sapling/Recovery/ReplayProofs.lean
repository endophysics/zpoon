module

public import Zcash.Pools.Sapling.Recovery.Replay
public import Zcash.Pools.Sapling.Recovery.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

theorem Plan.replay_sound {p : Primitives} {calls : List Call} {a : α} {program : Plan α}
    (truth : Truthful p calls) (ok : program.replay calls = .ok a) : program.eval p = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp [replay, eval] at ok ⊢; exact ok
  | failed e => simp [replay] at ok
  | request op next ih =>
    cases calls with
    | nil => simp [replay] at ok
    | cons c cs =>
      rw [replay] at ok
      split at ok
      · next associated =>
        obtain ⟨domain, role, input, width, checked⟩ := associated
        have answer : op.eval p = some c.output := by
          by_cases ext : op.external = true
          · exact truth c (by simp) op ext domain role input
          · cases op <;> simp_all [Operation.external, Operation.localCheck, Operation.eval, hash256_model]
            all_goals
              apply Eq.symm
              apply ByteArray.ext_iff.mpr
              exact eq_of_beq checked
        have tail : Truthful p cs := fun d member => truth d (List.mem_cons_of_mem _ member)
        simpa [eval, Operation.actual_eq_eval, answer, width] using ih c.output tail ok
      · contradiction

theorem check_sound {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : Truthful p calls) (ok : check input calls = .ok note) : Related p input note :=
  run_sound (p := p) (input := input) (Plan.replay_sound truth (program := plan input) ok)

end Zcash.Pools.Sapling.Recovery
