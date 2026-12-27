module

public import Zcash.Pools.Sapling.Recovery.Keys
public import Zcash.Pools.Sapling.Recovery.PedersenProofs
import all Zcash.Pools.Sapling.Recovery.PedersenProofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

abbrev AuthenticatedDecryption := ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray

/-- The selected V2 plan has only these two externally interpreted sites.
    No native recipient, multiplication, hash or commitment is a premise. -/
def KeyResidual (aead : AuthenticatedDecryption) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, op.decryption = true → op.Valid → c.role = op.role →
    c.input = op.input →
      (match op with
      | .Out key ciphertext | .Note key ciphertext => aead key (zeros 12) ByteArray.empty ciphertext
      | _ => none) = some c.output

private theorem owned_eval (p : Primitives) (op : Operation) {answer : Option ByteArray}
    (ok : recoveryAnswer op = some answer) : op.eval (keyPrimitives p) = answer := by
  cases op <;> simp_all [recoveryAnswer, keyAnswer, localPedersenAnswer, Operation.eval,
    keyPrimitives, pedersenPrimitives]

private theorem hash_eval_keys (p : Primitives) (op : Operation) {answer : ByteArray}
    (ok : concreteAnswer op = some answer) : op.eval (keyPrimitives p) = some answer := by
  have h := hash_eval p op ok
  cases op <;> simp_all [concreteAnswer, keyPrimitives, Operation.eval]

/-- Owned sites need an implementation equation even on refusal. Only an
    unowned site needs an interpretation of the supplied answer. -/
def Covers (more : Answers) (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, op.decryption = true → op.Valid → c.role = op.role →
    c.input = op.input → op.eval (keyPrimitives p) = (more op).getD (some c.output)

theorem KeyResidual.covers {p : Primitives} {calls : List Call} (truth : KeyResidual p.aead calls) :
    Covers (fun _ => none) p calls := by
  intro c mem op dec valid role input
  have h := truth c mem op dec valid role input
  cases op <;> first | contradiction | exact h

private def compares (more : Answers) (op : Operation) (supplied : ByteArray) : Bool :=
  match selectedAnswer more op with
  | some answer => answer.any (· == supplied)
  | none => (concreteAnswer op).all (· == supplied)

private theorem compares_iff {p : Primitives} {more : Answers} {calls : List Call} {c : Call} (op : Operation)
    (truth : Covers more p calls) (member : c ∈ calls)
    (domain : op.Valid) (role : c.role = op.role) (input : c.input = op.input) :
    compares more op c.output = true ↔ op.eval (keyPrimitives p) = some c.output := by
  by_cases dec : op.decryption = true
  · have eq := truth c member op dec domain role input
    have hash : concreteAnswer op = none := by cases op <;> first | rfl | contradiction
    rw [eq]
    cases extra : more op with
    | none => simp [compares, selectedAnswer, dec, extra, hash]
    | some ans => cases ans <;> simp [compares, selectedAnswer, dec, extra]
  · cases owned : recoveryAnswer op with
    | none =>
      cases hashed : concreteAnswer op with
      | none => cases op <;> simp_all [recoveryAnswer, keyAnswer, localPedersenAnswer,
          concreteAnswer, Operation.decryption]
      | some b => simp [compares, selectedAnswer, dec, owned, hashed, hash_eval_keys p op hashed]
    | some ans =>
      rw [owned_eval p op owned]
      cases ans <;> simp [compares, selectedAnswer, dec, owned]

/-- Successful execution with the exact ordered requests and answers on this
    declared wire domain. Completeness is relative to those same calls, not
    merely to the existence of some note equal to the returned note. -/
def Plan.ExactTrace (p : Primitives) (a : α) : Plan α → List Call → Prop
  | .done b, [] => b = a
  | .request op next, c :: cs =>
    (op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width) ∧
      op.eval p = some c.output ∧ (next c.output).ExactTrace p a cs
  | _, _ => False

theorem Plan.replaySelected_iff {p : Primitives} {more : Answers} {calls : List Call} {a : α} {program : Plan α}
    (truth : Covers more p calls) :
    program.replayKeysM (m := Id) (fun _ _ _ => ()) calls more = .ok a ↔
      program.ExactTrace (keyPrimitives p) a calls := by
  induction program generalizing calls with
  | done b =>
    cases calls with
    | nil => exact ⟨Except.ok.inj, congrArg Except.ok⟩
    | cons c cs => simp [replayKeysM, ExactTrace, pure]
  | failed e => simp [replayKeysM, ExactTrace, pure]
  | request op next ih =>
    cases calls with
    | nil => simp [replayKeysM, ExactTrace, pure]
    | cons c cs =>
      by_cases good : op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width
      · have tail : Covers more p cs := fun d member => truth d (List.mem_cons_of_mem _ member)
        have same := compares_iff op truth (by simp) good.1 good.2.1 good.2.2.1
        have run : (.request op next : Plan α).replayKeysM (m := Id) (fun _ _ _ => ()) (c :: cs) more =
            if compares more op c.output then (next c.output).replayKeysM (m := Id) (fun _ _ _ => ()) cs more
            else .error .transcript := by
          rw [replayKeysM, ite_eq_left good, compares]
          cases selectedAnswer more op <;> rfl
        rw [run]
        by_cases agreed : compares more op c.output = true
        · simpa only [agreed, ite_true, ExactTrace, good, same.mp agreed, true_and] using ih c.output tail
        · simp [agreed, ExactTrace, ← same]
      · simp [replayKeysM, ExactTrace, good, pure]

theorem Plan.replayKeys_iff {p : Primitives} {calls : List Call} {a : α} {program : Plan α}
    (truth : KeyResidual p.aead calls) :
    program.replayKeysM (m := Id) (fun _ _ _ => ()) calls = .ok a ↔
      program.ExactTrace (keyPrimitives p) a calls :=
  Plan.replaySelected_iff (KeyResidual.covers (p := p) truth)

theorem Plan.ExactTrace.eval {p : Primitives} {calls : List Call} {a : α} {program : Plan α}
    (trace : program.ExactTrace p a calls) : program.eval p = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp_all [ExactTrace, Plan.eval]
  | failed e => simp [ExactTrace] at trace
  | request op next ih =>
    cases calls with
    | nil => simp [ExactTrace] at trace
    | cons c cs =>
      obtain ⟨⟨_, _, _, width⟩, answer, tail⟩ := trace
      simpa [Plan.eval, Operation.actual_eq_eval, answer, width] using ih c.output tail

theorem checkKeys_exact {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p.aead calls) : checkKeys input calls = .ok note ↔
      (plan input).ExactTrace (keyPrimitives p) note calls := Plan.replayKeys_iff truth

theorem checkKeys_sound {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p.aead calls) (ok : checkKeys input calls = .ok note) :
    Related (keyPrimitives p) input note := run_sound ((checkKeys_exact truth).mp ok).eval

theorem Plan.ExactTrace.replay {p : Primitives} {calls : List Call} {a : α} {program : Plan α}
    (trace : program.ExactTrace p a calls) : program.replay calls = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp_all [ExactTrace, Plan.replay]
  | failed e => simp [ExactTrace] at trace
  | request op next ih =>
    cases calls with
    | nil => simp [ExactTrace] at trace
    | cons c cs =>
      obtain ⟨⟨domain, role, input, width⟩, answer, tail⟩ := trace
      have localCheck : op.localCheck c.output = true := by
        cases op <;> simp_all [Operation.localCheck, Operation.eval, hash256_model]
      simpa [Plan.replay, domain, role, input, width, localCheck] using ih c.output tail

theorem checkSelected_sound {p : Primitives} {more : Answers} {input : Input} {calls : List Call} {note : Note}
    (covered : Covers more p calls) (ok : checkKeys input calls more = .ok note) :
    Related (keyPrimitives p) input note ∧ check input calls = .ok note := by
  have exactCalls : (plan input).ExactTrace (keyPrimitives p) note calls :=
    (Plan.replaySelected_iff covered).mp ok
  exact ⟨run_sound exactCalls.eval, exactCalls.replay⟩

theorem checkKeys_replay {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p.aead calls) (ok : checkKeys input calls = .ok note) :
    check input calls = .ok note := ((checkKeys_exact truth).mp ok).replay

theorem keyPrimitives_replace (p : Primitives) (pkd : ByteArray → Option ByteArray)
    (mul : ByteArray → ByteArray → Option ByteArray) :
    keyPrimitives {p with pkd, mul} = keyPrimitives p := rfl

theorem related_keys_replace {p q : Primitives} (aead : p.aead = q.aead) (input : Input) (note : Note) :
    Related (keyPrimitives p) input note ↔ Related (keyPrimitives q) input note := by
  have width : "Zcash_ExpandSeed".utf8ByteSize = 16 := by decide
  simp [Related, OutgoingClause, PlaintextClause, SeedClause, CommitmentClause, EphemeralClause,
    keyPrimitives, pedersenPrimitives, concretePrimitives, aead, width]

open Statement Statement.Jubjub in
/-- A reached successful DiversifyHash binds this diversifier to a nonzero
    subgroup point, not to an arbitrary or later searched base. -/
theorem diversifyLocal_recipient {d q : ByteArray} (ok : diversifyLocal d = some q) :
    ∃ p : Represented, Recipient p ∧ encode p = q := by
  unfold diversifyLocal at ok
  split at ok
  · obtain ⟨point, found, output⟩ := Option.map_eq_some_iff.mp ok
    have subgroup := Zcash.Primitives.Jubjub.GroupHash.groupHash_subgroup found
    exact ⟨⟨point, subgroup.1⟩, ⟨subgroup, Zcash.Primitives.Jubjub.GroupHash.groupHash_nonzero found⟩, output⟩
  · contradiction

open Statement Statement.Jubjub in
def KeyEquations (input : Input) (note : Note) (w : Witness) : Prop :=
  ∃ (s : PrivateScalar) (pkd gd : Represented),
    w.esk = le 32 s.val ∧ number w.esk = s.val ∧ Recipient pkd ∧ encode pkd = note.pkd ∧
    Recipient gd ∧ encode gd = w.gd ∧
    w.shared = encode (agree s pkd) ∧ wire input.ephemeralKey = encode (derivePublic s gd)

open Statement Statement.Jubjub in
private theorem keyEquations_of_clauses {p : Primitives} {input : Input} {note : Note} {w : Witness}
    (admission : admitBytes note.pkd = some note.pkd)
    (shared : mulBytes (le 32 (8 * number w.esk)) note.pkd = some w.shared)
    (seed : SeedClause (keyPrimitives p) input note w)
    (epk : mulBytes w.esk w.gd = some (wire input.ephemeralKey)) : KeyEquations input note w := by
  obtain ⟨pkd, rec, enc, _⟩ := admitBytes_iff.mp admission
  obtain ⟨eh, _, _, _, exactEsk, _, _, _, hd, _⟩ := seed
  obtain ⟨gd, gr, ge⟩ := diversifyLocal_recipient hd
  let s : PrivateScalar := ⟨number eh % scalarModulus, Nat.mod_lt _ (by decide)⟩
  have wireEsk : w.esk = le 32 s.val := exactEsk.symm
  have scalar : number w.esk = s.val := (congrArg number wireEsk).trans
    (number_le 32 s.val (s.isLt.trans (by decide)))
  rw [scalar, ← enc] at shared
  rw [wireEsk, ← ge] at epk
  exact ⟨s, pkd, gd, wireEsk, scalar, rec, enc, gr, ge,
    Option.some.inj (shared.symm.trans (mulBytes_agree s pkd)),
    Option.some.inj (epk.symm.trans (mulBytes_derivePublic s gd))⟩

/-- Both multiplications use the scalar and points derived in the same V2
    recovery; the generated epk is compared with the original wire word. -/
theorem Related.keyEquations {p : Primitives} {input : Input} {note : Note}
    (recovered : Related (keyPrimitives p) input note) :
    ∃ w, OutgoingClause (keyPrimitives p) input note w ∧ PlaintextClause (keyPrimitives p) input note w ∧
      SeedClause (keyPrimitives p) input note w ∧ CommitmentClause (keyPrimitives p) input note w ∧
      EphemeralClause (keyPrimitives p) input note w ∧ KeyEquations input note w := by
  obtain ⟨w, ho, hp, hs, hc, he⟩ := recovered
  refine ⟨w, ho, hp, hs, hc, he, ?_⟩
  apply keyEquations_of_clauses (p := p) (input := input) (note := note) (w := w)
  · have admission := ho.2.2.2.2.2.2.2.2
    simpa only [keyPrimitives] using admission
  · have shared := hp.2.1
    simpa only [keyPrimitives] using shared
  · exact hs
  · simpa only [EphemeralClause, keyPrimitives] using he

theorem ock_original_epk {cv cmu a b : ByteArray} :
    (Operation.Ock cv cmu a).input = (Operation.Ock cv cmu b).input ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (fun bytes : ByteArray => bytes.data.toList) h
    simp only [Operation.input, ByteArray.toList_data_append, List.append_cancel_left_eq] at e
    exact ByteArray.ext_iff.mpr (Array.toList_inj.mp e)
  · rintro rfl; rfl

theorem kdf_original_epk {shared a b : ByteArray} :
    (Operation.Kdf shared a).input = (Operation.Kdf shared b).input ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (fun bytes : ByteArray => bytes.data.toList) h
    simp only [Operation.input, ByteArray.toList_data_append, List.append_cancel_left_eq] at e
    exact ByteArray.ext_iff.mpr (Array.toList_inj.mp e)
  · rintro rfl; rfl

end Zcash.Pools.Sapling.Recovery
