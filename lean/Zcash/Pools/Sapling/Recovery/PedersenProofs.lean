module

public import Zcash.Pools.Sapling.Recovery.Pedersen
public import Zcash.Pools.Sapling.Recovery.ConcreteProofs
import all Zcash.Pools.Sapling.Recovery.ConcreteProofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery


private theorem local_eval (p : Primitives) (op : Operation) {answer : Option ByteArray}
    (ok : localPedersenAnswer op = some answer) : op.eval (pedersenPrimitives p) = answer := by
  cases op <;> simp_all [localPedersenAnswer, Operation.eval, pedersenPrimitives]

private theorem hash_eval (p : Primitives) (op : Operation) {answer : ByteArray}
    (ok : concreteAnswer op = some answer) : op.eval (pedersenPrimitives p) = some answer := by
  have h := answer_eval p op ok
  cases op <;> simp_all [concreteAnswer, Operation.eval, pedersenPrimitives]

theorem Plan.replayPedersen_sound {p : Primitives} {calls : List Call} {a : α} {program : Plan α}
    (truth : Residual p calls)
    (ok : program.replayPedersenM (m := Id) (fun _ _ _ => ()) calls = .ok a) :
    program.eval (pedersenPrimitives p) = .ok a := by
  induction program generalizing calls with
  | done b =>
    cases calls with
    | nil => exact ok
    | cons c cs => cases ok
  | failed e => simp [replayPedersenM] at ok
  | request op next ih =>
    cases calls with
    | nil => simp [replayPedersenM] at ok
    | cons c cs =>
      rw [replayPedersenM] at ok
      split at ok
      · next associated =>
        obtain ⟨domain, role, input, width⟩ := associated
        let accepted : Bool := match localPedersenAnswer op with
          | some answer => answer.any (fun expected => expected == c.output)
          | none => (concreteAnswer op).all (fun expected => expected == c.output)
        have rest : (if accepted then
            (next c.output).replayPedersenM (m := Id) (fun _ _ _ => ()) cs
            else Except.error .transcript) = .ok a := by
          unfold accepted
          cases selected : localPedersenAnswer op <;> simp only [selected] at ok ⊢ <;> exact ok
        split at rest
        · next checked =>
          have answer : op.eval (pedersenPrimitives p) = some c.output := by
            cases selected : localPedersenAnswer op with
            | none =>
              cases hashed : concreteAnswer op with
              | none => exact truth c (by simp) op selected hashed domain role input
              | some b =>
                have same : b = c.output := byteEq (by simpa [accepted, selected, hashed] using checked)
                rw [← same]
                exact hash_eval p op hashed
            | some opt =>
              cases opt with
              | none => simp [accepted, selected] at checked
              | some b =>
                have same : b = c.output := byteEq (by simpa [accepted, selected] using checked)
                rw [← same]
                exact local_eval p op selected
          have tail : Residual p cs := fun d member => truth d (List.mem_cons_of_mem _ member)
          simpa [eval, Operation.actual_eq_eval, answer, width] using ih c.output tail rest
        · contradiction
      · contradiction

theorem checkPedersen_sound {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : Residual p calls) (ok : checkPedersen input calls = .ok note) :
    Related (pedersenPrimitives p) input note :=
  run_sound (Plan.replayPedersen_sound (program := plan input) truth ok)

/-- The selected recovery plan uses only 16-byte expansion personalizations,
    so even its residual-operation premise forgets the old expansion field. -/
theorem residual_replace {p q : Primitives} (aead : p.aead = q.aead)
    (pkd : p.pkd = q.pkd) (mul : p.mul = q.mul) (calls : List Call) : Residual p calls ↔ Residual q calls := by
  have same (c : Call) (op : Operation) (covered : localPedersenAnswer op = none)
      (hash : concreteAnswer op = none) :
      op.eval (pedersenPrimitives p) = some c.output ↔ op.eval (pedersenPrimitives q) = some c.output := by
    cases op <;> simp_all [localPedersenAnswer, concreteAnswer, Operation.eval, pedersenPrimitives,
      concretePrimitives]
  constructor <;> intro h c member op hp hh v role data
  · exact (same c op hp hh).mp (h c member op hp hh v role data)
  · exact (same c op hp hh).mpr (h c member op hp hh v role data)

theorem related_replace {p q : Primitives} (aead : p.aead = q.aead)
    (pkd : p.pkd = q.pkd) (mul : p.mul = q.mul) (input : Input) (note : Note) :
    Related (pedersenPrimitives p) input note ↔ Related (pedersenPrimitives q) input note := by
  have width : "Zcash_ExpandSeed".utf8ByteSize = 16 := by decide
  simp [Related, OutgoingClause, PlaintextClause, SeedClause, CommitmentClause, EphemeralClause,
    pedersenPrimitives, concretePrimitives, aead, pkd, mul, width]

end Zcash.Pools.Sapling.Recovery
