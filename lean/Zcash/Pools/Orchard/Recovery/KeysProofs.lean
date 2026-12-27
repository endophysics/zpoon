module

public import Zcash.Pools.Orchard.Recovery.Keys
public import Zcash.Pools.Orchard.Recovery.ConcreteProofs
import all Zcash.Pools.Orchard.Recovery.ConcreteProofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The selected V3 route still interprets AEAD, hash-to-curve at DiversifyHash,
    and Sinsemilla, fixed-base multiplication, addition and x extraction at
    NoteCommit. It does not interpret recipient decoding or key multiplication. -/
def KeyResidual (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, op.residual = true → op.Valid → c.role = op.role →
    c.input = op.input → op.eval (keyPrimitives p) = some c.output

private theorem owned_eval (p : Primitives) (op : Operation) {answer : Option ByteArray}
    (ok : keyAnswer op = some answer) : op.eval (keyPrimitives p) = answer := by
  cases op <;> simp_all [keyAnswer, Operation.eval, keyPrimitives]

private theorem hash_eval_keys (p : Primitives) (op : Operation) {answer : ByteArray}
    (ok : concreteAnswer op = some answer) : op.eval (keyPrimitives p) = some answer := by
  have h := answer_eval p op ok
  cases op <;> simp_all [concreteAnswer, keyPrimitives, Operation.eval]

/-- An owned result is interpreted independently of the supplied answer,
    even at a mathematical failure. Only an unowned site uses that answer. -/
def Covers (more : Answers) (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, op.residual = true → op.Valid → c.role = op.role →
    c.input = op.input → op.eval (keyPrimitives p) = (more op).getD (some c.output)

theorem KeyResidual.covers {p : Primitives} {calls : List Call} (truth : KeyResidual p calls) :
    Covers (fun _ => none) p calls := truth

private def compares (more : Answers) (op : Operation) (supplied : ByteArray) : Bool :=
  match selectedAnswer more op with
  | some answer => answer.any (· == supplied)
  | none => (concreteAnswer op).all (· == supplied)

private theorem byteEq_iff {a b : ByteArray} : (a == b) = true ↔ a = b := by
  constructor
  · exact byteEq
  · rintro rfl
    exact (beq_self_eq_true a.data)

private theorem compares_iff {p : Primitives} {more : Answers} {calls : List Call} {c : Call} (op : Operation)
    (truth : Covers more p calls) (member : c ∈ calls)
    (domain : op.Valid) (role : c.role = op.role) (input : c.input = op.input) :
    compares more op c.output = true ↔ op.eval (keyPrimitives p) = some c.output := by
  by_cases site : op.residual = true
  · have eq := truth c member op site domain role input
    have hash : concreteAnswer op = none := by cases op <;> first | rfl | contradiction
    rw [eq]
    cases extra : more op with
    | none => simp [compares, selectedAnswer, site, extra, hash]
    | some ans => cases ans <;> simp [compares, selectedAnswer, site, extra]
  · cases owned : keyAnswer op with
    | none =>
      cases hashed : concreteAnswer op with
      | none => cases op <;> simp_all [keyAnswer, concreteAnswer, Operation.residual]
      | some b => simp [compares, selectedAnswer, site, owned, hashed, hash_eval_keys p op hashed]
    | some ans =>
      rw [owned_eval p op owned]
      cases ans <;> simp [compares, selectedAnswer, site, owned]

/-- Successful execution with the exact ordered requests and answers on the
    declared wire domain. -/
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
    (truth : KeyResidual p calls) :
    program.replayKeysM (m := Id) (fun _ _ _ => ()) calls = .ok a ↔
      program.ExactTrace (keyPrimitives p) a calls := Plan.replaySelected_iff truth.covers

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
      simpa [Plan.eval, answer, width] using ih c.output tail

theorem checkSelected_sound {p : Primitives} {more : Answers} {input : Input} {calls : List Call} {note : Note}
    (covered : Covers more p calls) (ok : checkKeys input calls more = .ok note) :
    Related (keyPrimitives p) input note := by
  have exactCalls : (plan input).ExactTrace (keyPrimitives p) note calls :=
    (Plan.replaySelected_iff covered).mp ok
  exact run_sound exactCalls.eval

theorem checkKeys_exact {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p calls) : checkKeys input calls = .ok note ↔
      (plan input).ExactTrace (keyPrimitives p) note calls := Plan.replayKeys_iff truth

theorem checkKeys_sound {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p calls) (ok : checkKeys input calls = .ok note) :
    Related (keyPrimitives p) input note := run_sound ((checkKeys_exact truth).mp ok).eval

theorem keyResidual_replace (p : Primitives) (decodePoint : ByteArray → Option ByteArray)
    (pointMul : ByteArray → ByteArray → Option ByteArray) (calls : List Call) :
    KeyResidual {p with decodePoint, pointMul} calls ↔ KeyResidual p calls := Iff.rfl

theorem related_keys_replace (p : Primitives) (decodePoint : ByteArray → Option ByteArray)
    (pointMul : ByteArray → ByteArray → Option ByteArray) (input : Input) (note : Note) :
    Related (keyPrimitives {p with decodePoint, pointMul}) input note ↔ Related (keyPrimitives p) input note := Iff.rfl

open Statement Zcash.Primitives.Pallas Zcash.Types in
theorem admitBytes_validPoint {raw out : ByteArray} (ok : admitBytes raw = some out) :
    out.size = 64 ∧ validPoint raw out = true := by
  obtain ⟨p, nz, rfl, rfl⟩ := admitBytes_iff.mp ok
  obtain ⟨x, y⟩ := affineBytes_readback p
  have wire : le 32 p.representation.toNat = encode p := rfl
  have nonzero : encode p ≠ zeros 32 := by
    intro eq
    have read := (decodeBytes_iff (zeros 32) p).mpr eq
    have z : decodeBytes (zeros 32) = some .identity := decodeBytes_encode .identity
    exact nz (Option.some.inj (read.symm.trans z))
  have repr : encode p = le 32 (p.coordinates.1.val + p.coordinates.2.val % 2 * 2^255) := by
    rw [← wire, representation_value, toSW_x, toSW_y, toField_val, toField_val]
  refine ⟨affineBytes_size p, ?_⟩
  cases p with
  | identity => exact (nz rfl).elim
  | affine u v equation hu hv =>
    have curve : (v.val * v.val) % pallasQ = (u.val * u.val * u.val + 5) % pallasQ := congrArg Fin.val equation
    have nonzeroB : (encode (.affine u v equation hu hv) != zeros 32) = true := by
      simp [bne, nonzero]
    have reprB : (encode (.affine u v equation hu hv) ==
        le 32 (u.val + v.val % 2 * 2^255)) = true := byteEq_iff.mpr repr
    simp only [validPoint, Id.run, pure, x, y, Point.coordinates, nonzeroB,
      show baseModulus = pallasQ from rfl, decide_eq_true u.isLt, decide_eq_true v.isLt,
      curve, beq_self_eq_true, reprB, Bool.true_and]

open Statement Zcash.Primitives.Pallas in
/-- No cofactor is applied; the strictly admitted scalar is common to the
    two selected multiplications, and the original epk is their wire target. -/
theorem Related.keyEquations {p : Primitives} {input : Input} {note : Note}
    (recovered : Related (keyPrimitives p) input note) :
    ∃ (w : Witness) (s : PrivateScalar) (pkd gd : Point),
      OutgoingClause (keyPrimitives p) input note w ∧ PlaintextClause (keyPrimitives p) input note w ∧
      SeedClause (keyPrimitives p) input note w ∧ CommitmentClause (keyPrimitives p) input note w ∧
      EphemeralClause (keyPrimitives p) input note w ∧
      w.esk = le 32 s.val.val ∧ pkd ≠ .identity ∧ encode pkd = note.pkd ∧
      w.affine = affineBytes pkd ∧ encode gd = w.gd ∧
      w.shared = encode (agree s pkd) ∧ wire input.ephemeralKey = encode (derivePublic s gd) := by
  obtain ⟨w, ho, hp, hs, hc, he⟩ := recovered
  obtain ⟨pkd, nz, enc, affine⟩ := admitBytes_iff.mp ho.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s, pk, scalar, pkBytes, shared⟩ := mulBytes_iff.mp hp.2.1
  obtain ⟨s', gd, scalar', gdBytes, epk⟩ := mulBytes_iff.mp he
  have same := Option.some.inj ((privateScalar_iff.mpr scalar).symm.trans (privateScalar_iff.mpr scalar'))
  cases same
  have point := Option.some.inj (((decodeBytes_iff _ _).mpr pkBytes).symm.trans ((decodeBytes_iff _ _).mpr enc))
  cases point
  exact ⟨w, s, pkd, gd, ho, hp, hs, hc, he, scalar, nz, enc, affine.symm, gdBytes, shared.symm, epk.symm⟩

theorem ock_original_epk {cv cmx a b : ByteArray} :
    (Operation.Ock cv cmx a).input = (Operation.Ock cv cmx b).input ↔ a = b := by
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

end Zcash.Pools.Orchard.Recovery
