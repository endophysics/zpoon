module
import all Init.Data.String.Defs

public import Zcash.Pools.Sapling.Recovery.Local
public import Zcash.Pools.Sapling.Recovery.AeadProofs
public import Zcash.Pools.Sapling.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery.Local

private instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))
  rfl := by intro bytes; change (bytes.data == bytes.data) = true; simp

theorem answer_model (op : Operation) : answer op = op.eval localPrimitives := by
  cases op <;> simp [answer, Operation.actual_eq_eval, concreteAnswer, Operation.eval,
    localPrimitives, Zcash.Primitives.Blake2b512.hash_eq_model]

/-- The locally retained calls are precisely the successful primitive steps
of the dependent plan, in order, and with no primitive truth assumptions. -/
theorem execute_trace {p : Plan α} {a : α} {rev calls : List Call} :
    execute p rev = .ok (a, calls) ↔
      ∃ cs, p.ExactTrace localPrimitives a cs ∧ calls = rev.reverse ++ cs := by
  induction p generalizing rev calls with
  | done b =>
    constructor
    · intro h
      cases h
      exact ⟨[], rfl, by simp⟩
    · rintro ⟨cs, trace, rfl⟩
      cases cs with
      | nil => simpa [Plan.ExactTrace, execute] using trace
      | cons c cs => simp [Plan.ExactTrace] at trace
  | failed e => simp [execute, Plan.ExactTrace]
  | request op next ih =>
    constructor
    · intro h
      by_cases good : op.Valid
      · cases reply : answer op with
        | none => simp [execute, good, reply] at h
        | some b =>
          by_cases width : b.size = op.width
          · have h' := (ih b).mp (by simpa [execute, good, reply, width] using h)
            obtain ⟨cs, trace, rfl⟩ := h'
            let c : Call := ⟨op.role, op.input, b⟩
            exact ⟨c :: cs, ⟨⟨good, rfl, rfl, width⟩, (answer_model op).symm.trans reply, trace⟩,
              by simp [c, List.reverse_cons, List.append_assoc]⟩
          · simp [execute, good, reply, width] at h
      · simp [execute, good] at h
    · rintro ⟨cs, trace, rfl⟩
      cases cs with
      | nil => simp [Plan.ExactTrace] at trace
      | cons c cs =>
        obtain ⟨⟨good, role, input, width⟩, reply, tail⟩ := trace
        cases c with
        | mk cr ci b =>
          change cr = op.role at role
          change ci = op.input at input
          subst cr ci
          have step := (ih b (rev := ⟨op.role, op.input, b⟩ :: rev)
            (calls := rev.reverse ++ ⟨op.role, op.input, b⟩ :: cs)).mpr
              ⟨cs, tail, by simp [List.reverse_cons, List.append_assoc]⟩
          simpa [execute, good, (answer_model op).trans reply, width] using step

/-- Independently characterize the real prefix up to the first refusal. An
owned `none` is witnessed without requiring any future requests or answers. -/
inductive Stops : Plan α → Error → Option String → List Call → Prop where
  | failed (e) : Stops (.failed e) e none []
  | domain {op next} : ¬ op.Valid → Stops (.request op next) .transcript (some op.role) []
  | failure {op next} : op.Valid → op.eval localPrimitives = none →
      Stops (.request op next) (Plan.failure op) (some op.role) []
  | width {op next b} : op.Valid → op.eval localPrimitives = some b → b.size ≠ op.width →
      Stops (.request op next) .transcript (some op.role) []
  | request {op next b e role cs} : op.Valid → op.eval localPrimitives = some b → b.size = op.width →
      Stops (next b) e role cs → Stops (.request op next) e role (⟨op.role, op.input, b⟩ :: cs)

theorem execute_stop {p : Plan α} {rev : List Call} {s : Stop} (h : execute p rev = .error s) :
    ∃ cs, Stops p s.stage s.operation cs ∧ s.calls = rev.reverse ++ cs := by
  induction p generalizing rev with
  | done b => simp [execute] at h
  | failed e =>
    simp only [execute, Except.error.injEq] at h
    subst s
    exact ⟨[], .failed e, by simp⟩
  | request op next ih =>
    by_cases valid : op.Valid
    · cases reply : answer op with
      | none =>
        simp [execute, valid, reply] at h
        subst s
        exact ⟨[], .failure valid ((answer_model op).symm.trans reply), by simp⟩
      | some b =>
        by_cases width : b.size = op.width
        · obtain ⟨cs, stopped, recorded⟩ := ih b (rev := ⟨op.role, op.input, b⟩ :: rev)
              (by simpa [execute, valid, reply, width] using h)
          exact ⟨_, .request valid ((answer_model op).symm.trans reply) width stopped,
            by simpa [List.reverse_cons, List.append_assoc] using recorded⟩
        · simp [execute, valid, reply, width] at h
          subst s
          exact ⟨[], .width valid ((answer_model op).symm.trans reply) width, by simp⟩
    · simp [execute, valid] at h
      subst s
      exact ⟨[], .domain valid, by simp⟩

private theorem evalV1_sound {p : Primitives} {input : Input} {note : Note}
    (h : (planV1 input).eval p = .ok note) : RelatedV1 p input note := by
  simp only [planV1, Plan.withPlaintext, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind] at h
  repeat' (split at h <;> try simp_all [Plan.bind, Plan.eval, Operation.actual_eq_eval, Operation.eval, Operation.width])
  subst note
  rename_i widths ockSize xOut out hOut outSize scalar xCanonical canonical hCanonical canonicalSize canonicalEq
    xShared shared hShared sharedSize kdfSize xPlain plain hPlain plainSize version rcmBound
    xGd gd hGd gdSize xCommit commit hCommit commitSize commitEq
    xEpk epk hEpk epkSize epkEq
  let ock := hash256 ockPersonal (zeros 32 ++ wire input.cv ++ wire input.cmu ++ wire input.ephemeralKey)
  let kdf := hash256 kdfPersonal (shared ++ wire input.ephemeralKey)
  refine ⟨⟨out, ock, part out 32 32, shared, kdf, gd, part plain 20 32⟩, ?_⟩
  simp_all [OutgoingClause, PlaintextV1, RandomnessV1, CommitmentClause, EphemeralClause,
    Note.diversifier, Note.valueBytes, Note.version, ock, kdf]

private theorem evalV1_complete {p : Primitives} {input : Input} {note : Note}
    (h : RelatedV1 p input note) : (planV1 input).eval p = .ok note := by
  obtain ⟨w, ho, hp, hs, hc, he⟩ := h
  rcases ho with ⟨outWidth, ockEq, ockWidth, outgoingWidth, outgoingEq,
    pkdEq, eskEq, eskBound, pointEq⟩
  rcases hp with ⟨noteWidth, sharedEq, sharedWidth, kdfEq, kdfWidth,
    plainWidth, version, plainEq⟩
  rcases hs with ⟨rcmEq, rcmBound, gdEq, gdWidth⟩
  cases note with
  | mk plaintext pkd =>
    simp only [Note.diversifier, Note.version] at *
    have versionByte : plaintext[0]! = 1 := UInt8.toNat_inj.mp (by simpa using version)
    simp only [CommitmentClause, Note.valueBytes] at hc
    simp only [EphemeralClause] at he
    have pkdWidth : pkd.size = 32 := by simp [pkdEq, part, outgoingWidth]
    have wireSize (x : Zcash.Types.Hash32) : (wire x).size = 32 := by
      simp [wire, le, Zcash.Encoding.Fields.appendLE_size]
    simp [plainWidth] at versionByte
    simp [planV1, Plan.withPlaintext, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind,
      Plan.eval, Operation.actual_eq_eval, Operation.eval, Operation.width, outWidth, noteWidth,
      ← ockEq, ockWidth, outgoingEq, outgoingWidth, ← pkdEq, pkdWidth, ← eskEq, eskBound,
      pointEq, sharedEq, sharedWidth, ← kdfEq, kdfWidth, plainEq, plainWidth,
      ← rcmEq, rcmBound, gdEq, gdWidth, hc, he, versionByte, wireSize]

theorem eval_iff_related (p : Primitives) (version : Version) (input : Input) (note : Note) :
    (program version input).eval p = .ok note ↔ Related p version input note :=
  match version with
  | .v1 => ⟨evalV1_sound, evalV1_complete⟩
  | .v2 => run_iff_related

theorem recover_sound {v : Version} {i : Input} {n : Note} {calls : List Call}
    (ok : recover v i = .ok (n, calls)) :
    (program v i).ExactTrace localPrimitives n calls ∧ Related localPrimitives v i n := by
  obtain ⟨cs, trace, rfl⟩ := execute_trace.mp ok
  exact ⟨trace, (eval_iff_related ..).mp trace.eval⟩

theorem recover_refused {v : Version} {i : Input} {s : Stop}
    (refused : recover v i = .error s) : Stops (program v i) s.stage s.operation s.calls := by
  obtain ⟨cs, stopped, eq⟩ := execute_stop refused
  simpa [eq] using stopped

open Zcash.Primitives.ChaCha20Poly1305.EthLib.Models in
/-- Both protocol ciphertexts carry the complete RFC 8439 authentication tag.
The nonce and associated data are fixed by the recovery algorithm. -/
def RfcPlaintext (key wire plaintext : ByteArray) : Prop :=
  (Rfc8439.aeadDecrypt [] key.data.toList (zeros 12).data.toList
    (wire.data.toList.take (wire.size - 16)) (wire.data.toList.drop (wire.size - 16))).map
    List.toByteArray = some plaintext

theorem related_authenticates {v : Version} {i : Input} {n : Note}
    (h : Related localPrimitives v i n) :
    ∃ w, OutgoingClause localPrimitives i n w ∧
      RfcPlaintext w.ock i.outCiphertext w.outgoing ∧
      RfcPlaintext w.kdf i.encCiphertext n.plaintext := by
  have facts : ∃ w, OutgoingClause localPrimitives i n w ∧ i.encCiphertext.size = 580 ∧
      w.kdf.size = 32 ∧ localPrimitives.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext := by
    cases v with
    | v1 =>
      obtain ⟨w, out, plain, _, _⟩ := h
      exact ⟨w, out, plain.1, plain.2.2.2.2.1, plain.2.2.2.2.2.2.2⟩
    | v2 =>
      obtain ⟨w, out, plain, _, _, _⟩ := h
      exact ⟨w, out, plain.1, plain.2.2.2.2.1, plain.2.2.2.2.2.2.2⟩
  obtain ⟨w, out, encSize, kdfSize, noteAead⟩ := facts
  refine ⟨w, out, ?_, ?_⟩
  · have eq := Option.some.inj (aeadAnswer_model (.Out w.ock i.outCiphertext) ⟨out.2.2.1, out.1⟩)
    exact eq.symm.trans out.2.2.2.2.1
  · have eq := Option.some.inj (aeadAnswer_model (.Note w.kdf i.encCiphertext) ⟨kdfSize, encSize⟩)
    exact eq.symm.trans noteAead

/-- Existing transcript comparison accepts the local V2 conversation, without
claiming that it is an observation from the SDK. -/
theorem exactTrace_replays {p : Primitives} {program : Plan α} {a : α} {calls : List Call}
    (trace : program.ExactTrace p a calls) : program.replay calls = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp_all [Plan.ExactTrace, Plan.replay]
  | failed e => simp [Plan.ExactTrace] at trace
  | request op next ih =>
    cases calls with
    | nil => simp [Plan.ExactTrace] at trace
    | cons c cs =>
      obtain ⟨⟨valid, role, input, width⟩, eq, tail⟩ := trace
      have checked : op.localCheck c.output = true := by
        cases op <;> simp_all [Operation.localCheck, Operation.eval, hash256_model]
      simpa [Plan.replay, valid, role, input, width, checked] using ih c.output tail

/-- Both policies yield the original full 564 bytes and all 512 memo bytes;
the summary is always indexed with the policy's version. -/
theorem related_sizes {p : Primitives} {v : Version} {i : Input} {n : Note}
    (h : Related p v i n) : n.plaintext.size = 564 ∧ n.pkd.size = 32 ∧ n.memo.size = 512 ∧
      n.version = v.tag := by
  have unpack : ∃ w, OutgoingClause p i n w ∧ n.plaintext.size = 564 ∧ n.version = v.tag := by
    cases v with
    | v1 =>
      obtain ⟨w, ho, hp, _⟩ := h
      exact ⟨w, ho, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
    | v2 =>
      obtain ⟨w, ho, hp, _⟩ := h
      exact ⟨w, ho, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  obtain ⟨w, ho, size, version⟩ := unpack
  refine ⟨size, ?_, by simp [Note.memo, part, size], version⟩
  simp [ho.2.2.2.2.2.1, part, ho.2.2.2.1]

end Zcash.Pools.Sapling.Recovery.Local
