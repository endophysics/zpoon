module

public import Zcash.Pools.Orchard.Recovery.V2
public import Zcash.Pools.Orchard.Recovery.LocalExecProofs
import all Init.Data.String.Defs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.V2

open Zcash.Encoding.Fields

private theorem answer_eval (req : Request) (valid : req.Valid) :
    req.answer = req.eval primitives := by
  cases req with
  | common op => exact LocalExec.answer_eval LocalExec.outsideProfile op valid
  | rcm seed rho =>
    have personal : "Zcash_ExpandSeed".utf8ByteSize = 16 := by decide
    simp [Request.answer, Request.eval, primitives, localPrimitives, keyPrimitives,
      concretePrimitives, personal, Zcash.Primitives.Blake2b512.hash_eq_model]

/-- The modeled execution uses the typed mathematical primitives; the actual
    executor separately checks exact request and response framing. -/
def Plan.eval (p : Primitives) : Plan α → Except Error α
  | .done a => .ok a
  | .failed e => .error e
  | .request req next =>
    match req.eval p with
    | none => .error req.failure
    | some out => if out.size = req.width then eval p (next out) else .error .transcript

private def Domained : Plan α → Prop
  | .done _ | .failed _ => True
  | .request req next => req.Valid ∧ ∀ b, b.size = req.width → Domained (next b)

private theorem domain_guard (condition : Bool) (e : Error) (next : Unit → Plan α) :
    Domained ((Plan.require condition e).bind next) ↔
      (condition = true → Domained (next ())) := by
  cases condition <;> simp [Plan.require, Plan.bind, Domained]

private theorem wire_width (w : Zcash.Types.Hash32) : (wire w).size = 32 := by
  simp [wire]

set_option maxHeartbeats 600000 in
private theorem plan_domained (i : Input) : Domained (plan i) := by
  simp only [plan, Plan.ask, Bind.bind, Pure.pure, Plan.bind, domain_guard,
    Domained, Request.Valid, Request.width, Operation.Valid, Operation.width,
    wire_width, le_size, true_and, and_true]
  intro widths _
  obtain ⟨noteWidth, outgoingWidth⟩ := Bool.and_eq_true_iff.mp widths
  have noteWidth : i.encCiphertext.size = 580 := eq_of_beq noteWidth
  have outgoingWidth : i.outCiphertext.size = 80 := eq_of_beq outgoingWidth
  intro ock ockWidth
  refine ⟨⟨ockWidth, outgoingWidth⟩, ?_⟩
  intro out outWidth _
  have pkd : (part out 0 32).size = 32 := by simp [part, outWidth]
  have esk : (part out 32 32).size = 32 := by simp [part, outWidth]
  refine ⟨pkd, ?_⟩
  intro _ _ _
  refine ⟨⟨esk, pkd⟩, ?_⟩
  intro shared sharedWidth _
  refine ⟨sharedWidth, ?_⟩
  intro kdf kdfWidth
  refine ⟨⟨kdfWidth, noteWidth⟩, ?_⟩
  intro plain plainWidth _
  have seed : (part plain 20 32).size = 32 := by simp [part, plainWidth]
  have d : (part plain 1 11).size = 11 := by simp [part, plainWidth]
  have value : (part plain 12 8).size = 8 := by simp [part, plainWidth]
  refine ⟨seed, ?_⟩
  intro _ _ _
  refine ⟨d, ?_⟩
  intro gd gdWidth _
  refine ⟨seed, ?_⟩
  intro _ _
  refine ⟨seed, ?_⟩
  intro _ _
  refine ⟨⟨gdWidth, pkd, value⟩, ?_⟩
  intro _ _ _
  exact ⟨⟨esk, gdWidth⟩, fun _ _ _ => trivial⟩

private theorem execute_eval {program : Plan α} (d : Domained program) (before : List Call) :
    LocalExec.verdict (execute program before) = program.eval primitives := by
  induction program generalizing before with
  | done a => rfl
  | failed e => rfl
  | request req next ih =>
    obtain ⟨valid, domain⟩ := d
    simp only [execute, decide_eq_true valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Plan.eval, ← answer_eval req valid]
    cases req.answer with
    | none => rfl
    | some bytes =>
      by_cases width : bytes.size = req.width
      · simpa [width] using ih bytes (domain bytes width) (⟨req.role, req.input, bytes⟩ :: before)
      · simp [width, LocalExec.verdict]

private instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))
  rfl := by intro bytes; change (bytes.data == bytes.data) = true; simp

private theorem guard_ok {p : Primitives} {condition : Bool} {err : Error}
    {next : Unit → Plan α} {a : α}
    (h : ((Plan.require condition err).bind next).eval p = .ok a) :
    condition = true ∧ (next ()).eval p = .ok a := by
  cases condition <;> simp_all [Plan.require, Plan.bind, Plan.eval]

private theorem request_ok {p : Primitives} {req : Request} {next : ByteArray → Plan α} {a : α}
    (h : (Plan.request req next).eval p = .ok a) :
    ∃ b, req.eval p = some b ∧ b.size = req.width ∧ (next b).eval p = .ok a := by
  cases out : req.eval p with
  | none => simp [Plan.eval, out] at h
  | some b =>
    by_cases width : b.size = req.width
    · exact ⟨b, rfl, width, by simpa [Plan.eval, out, width] using h⟩
    · simp [Plan.eval, out, width] at h

set_option maxHeartbeats 1400000 in
private theorem eval_sound {p : Primitives} {i : Input} {n : Note}
    (h : (plan i).eval p = .ok n) : Related p i n := by
  simp only [plan, Plan.ask, Bind.bind, Pure.pure, Plan.bind] at h
  obtain ⟨widths, h⟩ := guard_ok h
  obtain ⟨action, h⟩ := guard_ok h
  obtain ⟨ock, ockEq, ockSize, h⟩ := request_ok h
  obtain ⟨out, outEq, outSize, h⟩ := request_ok h
  obtain ⟨scalar, h⟩ := guard_ok h
  obtain ⟨affine, affEq, affSize, h⟩ := request_ok h
  obtain ⟨onCurve, h⟩ := guard_ok h
  obtain ⟨shared, sharedEq, sharedSize, h⟩ := request_ok h
  obtain ⟨sharedNonidentity, h⟩ := guard_ok h
  obtain ⟨kdf, kdfEq, kdfSize, h⟩ := request_ok h
  obtain ⟨plain, plainEq, plainSize, h⟩ := request_ok h
  obtain ⟨version, h⟩ := guard_ok h
  obtain ⟨eskHash, eskHashEq, eskHashSize, h⟩ := request_ok h
  obtain ⟨eskEq, h⟩ := guard_ok h
  obtain ⟨gd, gdEq, gdSize, h⟩ := request_ok h
  obtain ⟨gdNonidentity, h⟩ := guard_ok h
  obtain ⟨psiHash, psiHashEq, psiHashSize, h⟩ := request_ok h
  obtain ⟨rcmHash, rcmHashEq, rcmHashSize, h⟩ := request_ok h
  obtain ⟨commit, commitEq, _, h⟩ := request_ok h
  obtain ⟨commitMatch, h⟩ := guard_ok h
  obtain ⟨epk, epkEq, _, h⟩ := request_ok h
  obtain ⟨epkMatch, h⟩ := guard_ok h
  obtain ⟨noteWidth, outWidth⟩ : i.encCiphertext.size = 580 ∧ i.outCiphertext.size = 80 := by
    simpa using widths
  obtain ⟨eskNonzero, eskCanonical⟩ :
      0 < number (part out 32 32) ∧ number (part out 32 32) < scalarModulus := by
    simpa using scalar
  obtain ⟨epkEq', epkNonidentity⟩ : epk = wire i.ephemeralKey ∧ wire i.ephemeralKey ≠ zeros 32 := by
    simpa using epkMatch
  let psi := le 32 (number psiHash % baseModulus)
  let rcm := le 32 (number rcmHash % scalarModulus)
  have hn : n = ⟨plain, part out 0 32⟩ := (Except.ok.inj h).symm
  subst n
  refine ⟨of_decide_eq_true action, ⟨out, ock, part out 32 32, affine, shared, kdf, gd, psi, rcm⟩,
    ?_, ?_, ?_, ?_, epkNonidentity, ?_⟩
  · exact ⟨outWidth, (Option.some.inj ockEq).symm, ockSize, outSize, outEq, rfl, rfl,
      eskNonzero, eskCanonical, affEq, affSize, onCurve⟩
  · have lead : plain[0]! = 2 := eq_of_beq version
    exact ⟨noteWidth, sharedEq, sharedSize, by simpa using sharedNonidentity,
      (Option.some.inj kdfEq).symm, kdfSize, plainSize, congrArg UInt8.toNat lead, plainEq⟩
  · exact ⟨eskHash, psiHash, rcmHash, (Option.some.inj eskHashEq).symm, eskHashSize,
      eq_of_beq eskEq, Option.some.inj gdEq, gdSize, by simpa using gdNonidentity,
      (Option.some.inj psiHashEq).symm, psiHashSize, rfl, (Option.some.inj rcmHashEq).symm,
      rcmHashSize, rfl⟩
  · exact commitEq.trans (congrArg some (eq_of_beq commitMatch))
  · exact epkEq.trans (congrArg some epkEq')

set_option maxHeartbeats 1000000 in
private theorem related_eval {p : Primitives} {i : Input} {n : Note}
    (h : Related p i n) : (plan i).eval p = .ok n := by
  obtain ⟨action, w, ho, hp, hs, hc, epkNonidentity, he⟩ := h
  rcases ho with ⟨outWidth, ockEq, ockWidth, outgoingWidth, outgoingEq,
    pkdEq, eskEq, eskPositive, eskBound, pointEq, pointWidth, pointValid⟩
  rcases hp with ⟨noteWidth, sharedEq, sharedWidth, sharedNonidentity, kdfEq, kdfWidth,
    plainWidth, version, plainEq⟩
  rcases hs with ⟨eskHash, psiHash, rcmHash, eskHashEq, eskHashWidth,
    eskCheck, gdEq, gdWidth, gdNonidentity, psiHashEq, psiHashWidth, psiEq,
    rcmHashEq, rcmHashWidth, rcmEq⟩
  cases n with
  | mk plaintext pkd =>
    simp only [Note.diversifier, Note.seed, Note.version] at *
    have versionByte : plaintext[0]! = 2 := UInt8.toNat_inj.mp (by simpa using version)
    simp only [CommitmentClause, EphemeralClause, Note.valueBytes] at hc he
    simp only [String.toUTF8] at *
    simp [plainWidth] at versionByte
    simp [plan, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind, Plan.eval,
      Request.eval, Request.width, Operation.eval, Operation.width, outWidth, noteWidth, action,
      ← ockEq, ockWidth, outgoingEq, outgoingWidth, ← pkdEq, ← eskEq, eskPositive, eskBound,
      pointEq, pointWidth, pointValid, sharedEq, sharedWidth, sharedNonidentity, ← kdfEq, kdfWidth,
      plainEq, plainWidth, ← eskHashEq, eskHashWidth, eskCheck, gdEq, gdWidth, gdNonidentity,
      ← psiHashEq, psiHashWidth, ← psiEq, ← rcmHashEq, rcmHashWidth, ← rcmEq, hc, he,
      wire_width, epkNonidentity, versionByte]

/-- Soundness and completeness against the independent source clauses, for
    the fully local primitive interpretations actually selected by `recover`. -/
theorem recover_iff (i : Input) (n : Note) :
    (∃ cs, recover i = .ok (n, cs)) ↔ Related primitives i n := by
  have semantics : LocalExec.verdict (recover i) = (plan i).eval primitives :=
    execute_eval (plan_domained i) []
  rw [← show (plan i).eval primitives = .ok n ↔ Related primitives i n from ⟨eval_sound, related_eval⟩,
    ← semantics]
  cases recover i with
  | error e => simp [LocalExec.verdict]
  | ok pair => rcases pair with ⟨a, cs⟩; simp [LocalExec.verdict]

theorem recover_sound {i : Input} {n : Note} {cs : List Call} (h : recover i = .ok (n, cs)) :
    Related primitives i n := (recover_iff i n).mp ⟨cs, h⟩

theorem recover_complete {i : Input} {n : Note} (h : Related primitives i n) :
    ∃ cs, recover i = .ok (n, cs) := (recover_iff i n).mpr h

/-- Every trace entry is a typed primitive observation, in actual dependency
    order and with the exact input and output bytes. -/
def Plan.ExactTrace (p : Primitives) : Plan α → α → List Call → Prop
  | .done value, result, [] => value = result
  | .request req next, result, c :: cs =>
    req.Valid ∧ c.role = req.role ∧ c.input = req.input ∧ c.output.size = req.width ∧
      req.eval p = some c.output ∧ (next c.output).ExactTrace p result cs
  | _, _, _ => False

def ExactTrace (p : Primitives) (i : Input) (n : Note) (cs : List Call) : Prop :=
  (plan i).ExactTrace p n cs

private theorem execute_trace {program : Plan α} {a : α} {calls before : List Call}
    (h : execute program before = .ok (a, calls)) :
    ∃ cs, calls = before.reverse ++ cs ∧ program.ExactTrace primitives a cs := by
  induction program generalizing calls before with
  | done b => cases h; exact ⟨[], by simp, rfl⟩
  | failed e => cases h
  | request req next ih =>
    by_cases valid : req.Valid
    · cases answer : req.answer with
      | none => simp [execute, valid, answer] at h
      | some b =>
        by_cases width : b.size = req.width
        · have rest : execute (next b) (⟨req.role, req.input, b⟩ :: before) = .ok (a, calls) := by
            simpa [execute, valid, answer, width] using h
          obtain ⟨cs, eq, tail⟩ := ih b rest
          exact ⟨⟨req.role, req.input, b⟩ :: cs,
            by simpa [List.reverse_cons, List.append_assoc] using eq,
            ⟨valid, rfl, rfl, width, (answer_eval req valid).symm.trans answer, tail⟩⟩
        · simp [execute, valid, answer, width] at h
    · simp [execute, valid] at h

theorem recover_trace {i : Input} {n : Note} {cs : List Call} (h : recover i = .ok (n, cs)) :
    ExactTrace primitives i n cs := by
  obtain ⟨trace, eq, exactTrace⟩ := execute_trace (before := []) h
  simpa using eq ▸ exactTrace

/-- An installation projection cannot obtain a version from any caller
    summary; it reads byte zero of the authenticated plaintext. -/
theorem related_project_version {p : Primitives} {i : Input} {n : Note}
    (h : Related p i n) (index : Nat) : (n.project index).plaintextVersion = 2 := by
  obtain ⟨_, _, _, plain, _, _, _, _⟩ := h
  exact plain.2.2.2.2.2.2.2.1

theorem related_encoding {p : Primitives} {i : Input} {n : Note} (h : Related p i n) :
    n.plaintext.size = 564 ∧ n.diversifier.size = 11 ∧ n.pkd.size = 32 ∧ n.value < 2 ^ 64 ∧
      n.seed.size = 32 ∧ n.memo.size = 512 ∧ n.version = 2 := by
  have version := related_project_version h 0
  obtain ⟨_, _, out, plain, _, _, _, _⟩ := h
  have size := plain.2.2.2.2.2.2.1
  have outgoing := out.2.2.2.1
  have pkd := out.2.2.2.2.2.1
  have width : n.valueBytes.size = 8 := by simp [Note.valueBytes, part, size]
  have range := littleEndianValue_in_range n.valueBytes 0 8
  refine ⟨size, ?_, ?_, ?_, ?_, ?_, version⟩
  · simp [Note.diversifier, part, size]
  · simp [pkd, part, outgoing]
  · simpa only [Note.value, number, width] using (show
      littleEndianValue n.valueBytes 0 8 < 2 ^ 64 from range)
  · simp [Note.seed, part, size]
  · simp [Note.memo, part, size]

/-- A ciphertext cannot be accepted by both source versions. The common
    outgoing and note decryptions determine the same plaintext before the
    two distinct version requirements, regardless of commitment randomness. -/
theorem related_action_disjoint {p : Primitives} {i : Input} {v2 v3 : Note}
    (hv2 : Related p i v2) (hv3 : Recovery.Related p i v3) : False := by
  have lead2 := related_project_version hv2 0
  have lead3 := Recovery.related_project_version hv3 0
  obtain ⟨_, w2, o2, p2, _, _, _, _⟩ := hv2
  obtain ⟨w3, o3, p3, _, _, _⟩ := hv3
  obtain ⟨_, ock2, _, _, out2, pkd2, esk2, _, _, _, _, _⟩ := o2
  obtain ⟨_, ock3, _, _, out3, pkd3, esk3, _, _, _, _, _⟩ := o3
  rw [ock2.trans ock3.symm] at out2
  have out := Option.some.inj (out2.symm.trans out3)
  have pkd := pkd2.trans ((congrArg (fun b => part b 0 32) out).trans pkd3.symm)
  have esk := esk2.trans ((congrArg (fun b => part b 32 32) out).trans esk3.symm)
  obtain ⟨_, shared2, _, _, kdf2, _, _, _, plain2⟩ := p2
  obtain ⟨_, shared3, _, kdf3, _, _, _, plain3⟩ := p3
  rw [esk, pkd] at shared2
  have shared := Option.some.inj (shared2.symm.trans shared3)
  have kdf : w2.kdf = w3.kdf := by rw [kdf2, kdf3, shared]
  rw [kdf] at plain2
  have plain := Option.some.inj (plain2.symm.trans plain3)
  change v2.version = 2 at lead2
  change v3.version = 3 at lead3
  have leads : v2.version = v3.version := by simp [Note.version, plain]
  exact (by decide : (2 : Nat) ≠ 3) (lead2.symm.trans (leads.trans lead3))

end Zcash.Pools.Orchard.Recovery.V2
