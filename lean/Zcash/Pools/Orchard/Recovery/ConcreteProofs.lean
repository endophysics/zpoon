module

public import Zcash.Pools.Orchard.Recovery.Concrete
public import Zcash.Pools.Orchard.Recovery.ReplayProofs
public import Zcash.Primitives.Blake2b512.Proofs
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

private theorem answer_eval (p : Primitives) (op : Operation) {b}
    (h : concreteAnswer op = some b) : op.eval (concretePrimitives p) = some b := by
  have ock : "Zcash_Orchardock".toUTF8.size = 16 := by decide
  have kdf : "Zcash_OrchardKDF".toUTF8.size = 16 := by decide
  have expand : "Zcash_ExpandSeed".toUTF8.size = 16 := by decide
  cases op <;> simp_all [concreteAnswer, Operation.eval, concretePrimitives,
    Zcash.Primitives.Blake2b256.hash_eq_model, Zcash.Primitives.Blake2b512.hash_eq_model]

private theorem byteEq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))

theorem Plan.replayConcrete_sound {p : Primitives} {calls : List Call}
    {a : α} {program : Plan α} (truth : NonHashTruthful p calls)
    (ok : program.replayConcrete calls = .ok a) : program.eval (concretePrimitives p) = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp [replayConcrete, eval] at ok ⊢; exact ok
  | failed e => simp [replayConcrete] at ok
  | request op next ih =>
    cases calls with
    | nil => simp [replayConcrete] at ok
    | cons c cs =>
      rw [replayConcrete] at ok
      split at ok
      · next associated =>
        obtain ⟨domain, role, input, width, checked⟩ := associated
        have answer : op.eval (concretePrimitives p) = some c.output := by
          cases h : concreteAnswer op with
          | none => exact truth c (by simp) op h domain role input
          | some b =>
            have same : b = c.output := byteEq (by simpa [h] using checked)
            subst b
            exact answer_eval p op h
        have tail : NonHashTruthful p cs := fun d member => truth d (List.mem_cons_of_mem _ member)
        simpa [eval, answer, width] using ih c.output tail ok
      · contradiction

/-- The extra concrete comparisons preserve the original dependent replay. -/
theorem Plan.replayConcrete_replay {calls : List Call} {a : α} {program : Plan α}
    (ok : program.replayConcrete calls = .ok a) : program.replay calls = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp [replayConcrete, replay] at ok ⊢; exact ok
  | failed e => simp [replayConcrete] at ok
  | request op next ih =>
    cases calls with
    | nil => simp [replayConcrete] at ok
    | cons c cs =>
      rw [replayConcrete] at ok
      split at ok
      · next associated =>
        obtain ⟨domain, role, input, width, _⟩ := associated
        simpa [replay, domain, role, input, width] using ih c.output ok
      · contradiction

theorem checkConcrete_replay {input : Input} {calls : List Call} {note : Note}
    (ok : checkConcrete input calls = .ok note) : check input calls = .ok note :=
  Plan.replayConcrete_replay ok

theorem checkConcrete_sound {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : NonHashTruthful p calls) (ok : checkConcrete input calls = .ok note) :
    Related (concretePrimitives p) input note :=
  run_sound (Plan.replayConcrete_sound truth ok)


end Zcash.Pools.Orchard.Recovery
