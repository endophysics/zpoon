module

public import Zcash.Pools.Sapling.Recovery.LocalProofs
import all Init.Data.String.Defs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery.Local

private theorem trace_done {p : Primitives} {a b : α} :
    (∃ cs, (Plan.done b).ExactTrace p a cs) ↔ b = a := by
  constructor
  · rintro ⟨cs, h⟩
    cases cs <;> simp_all [Plan.ExactTrace]
  · exact fun h => ⟨[], h⟩

private theorem trace_request {p : Primitives} {a : α} {op : Operation} {next : ByteArray → Plan α} :
    (∃ cs, (Plan.request op next).ExactTrace p a cs) ↔
      ∃ b, op.eval p = some b ∧ op.Valid ∧ b.size = op.width ∧ ∃ cs, (next b).ExactTrace p a cs := by
  constructor
  · rintro ⟨cs, h⟩
    cases cs with
    | nil => exact h.elim
    | cons c cs => exact ⟨c.output, h.2.1, h.1.1, h.1.2.2.2, cs, h.2.2⟩
  · rintro ⟨b, reply, domain, width, cs, tail⟩
    exact ⟨⟨op.role, op.input, b⟩ :: cs, ⟨domain, rfl, rfl, width⟩, reply, tail⟩

private theorem le_width (n v : Nat) : (le n v).size = n := by
  simp [le, Zcash.Encoding.Fields.appendLE_size]

private theorem wire_width (v : Zcash.Types.Hash32) : (wire v).size = 32 :=
  le_width _ _

private theorem withPlaintext_trace {p : Primitives} {i : Input} {n : Note} {w : Witness}
    {next : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Plan α} {a : α}
    (out : OutgoingClause p i n w) (encWidth : i.encCiphertext.size = 580)
    (shared : p.mul (le 32 (8 * number w.esk)) n.pkd = some w.shared) (sharedWidth : w.shared.size = 32)
    (kdf : w.kdf = hash256 kdfPersonal (w.shared ++ wire i.ephemeralKey)) (kdfWidth : w.kdf.size = 32)
    (plainWidth : n.plaintext.size = 564)
    (plain : p.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext)
    (tail : ∃ cs, (next (wire i.cmu) (wire i.ephemeralKey) n.pkd w.esk n.plaintext).ExactTrace p a cs) :
    ∃ cs, (Plan.withPlaintext i next).ExactTrace p a cs := by
  obtain ⟨outWidth, ock, ockWidth, outgoingWidth, outgoing, pkd, esk, scalar, point⟩ := out
  have pkdWidth : n.pkd.size = 32 := by simp [pkd, part, outgoingWidth]
  simpa [Plan.withPlaintext, Plan.require, Plan.ask, Bind.bind, Plan.bind,
    trace_request, Operation.eval, Operation.Valid, Operation.width, wire_width, le_width,
    outWidth, encWidth, ← ock, ockWidth, outgoingWidth, outgoing, ← pkd, pkdWidth, ← esk,
    scalar, point, shared, sharedWidth, ← kdf, kdfWidth, plainWidth, plain] using tail

private theorem trace_v1 {p : Primitives} {i : Input} {n : Note} (h : RelatedV1 p i n) :
    ∃ cs, (planV1 i).ExactTrace p n cs := by
  obtain ⟨w, out, ⟨enc, shared, sharedWidth, kdf, kdfWidth, size, version, plain⟩,
    ⟨rcm, bounded, gd, gdWidth⟩, commit, epk⟩ := h
  have width : n.pkd.size = 32 := by simp [out.2.2.2.2.2.1, part, out.2.2.2.1]
  have eskWidth : w.esk.size = 32 := by simp [out.2.2.2.2.2.2.1, part, out.2.2.2.1]
  have byte : n.plaintext[0]! = 1 := UInt8.toNat_inj.mp (by simpa [Note.version] using version)
  cases n with
  | mk plaintext pkd =>
    apply withPlaintext_trace out enc shared sharedWidth kdf kdfWidth size plain
    change plaintext.size = 564 at size
    change pkd.size = 32 at width
    simp only [CommitmentClause, EphemeralClause, Note.diversifier, Note.valueBytes] at gd commit epk
    have rcmWidth : w.rcm.size = 32 := by simp [rcm, part, size]
    have diversifierWidth : (part plaintext 1 11).size = 11 := by simp [part, size]
    have valueWidth : (part plaintext 12 8).size = 8 := by simp [part, size]
    simp [size] at byte
    simp [Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind,
      trace_request, trace_done, Operation.eval, Operation.Valid, Operation.width,
      ← rcm, bounded, gd, gdWidth, commit, epk, size, byte, width, eskWidth,
      rcmWidth, diversifierWidth, valueWidth, wire_width]

private theorem trace_v2 {p : Primitives} {i : Input} {n : Note} (h : Recovery.Related p i n) :
    ∃ cs, (plan i).ExactTrace p n cs := by
  obtain ⟨w, out, ⟨enc, shared, sharedWidth, kdf, kdfWidth, size, version, plain⟩,
    ⟨eh, rh, ehEq, ehWidth, esk, rhEq, rhWidth, rcm, gd, gdWidth⟩, commit, epk⟩ := h
  have width : n.pkd.size = 32 := by simp [out.2.2.2.2.2.1, part, out.2.2.2.1]
  have eskWidth : w.esk.size = 32 := by rw [← esk]; exact le_width _ _
  have byte : n.plaintext[0]! = 2 := UInt8.toNat_inj.mp (by simpa [Note.version] using version)
  cases n with
  | mk plaintext pkd =>
    apply withPlaintext_trace out enc shared sharedWidth kdf kdfWidth size plain
    change plaintext.size = 564 at size
    change pkd.size = 32 at width
    simp only [CommitmentClause, EphemeralClause, Note.diversifier, Note.seed, Note.valueBytes,
      String.toUTF8] at ehEq rhEq gd commit epk
    have seedWidth : (part plaintext 20 32).size = 32 := by simp [part, size]
    have diversifierWidth : (part plaintext 1 11).size = 11 := by simp [part, size]
    have valueWidth : (part plaintext 12 8).size = 8 := by simp [part, size]
    simp [size] at byte
    simp [Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind, trace_request, trace_done,
      Operation.eval, Operation.Valid, Operation.width, String.toUTF8, ← ehEq, ehWidth, esk, ← rhEq, rhWidth,
      ← rcm, gd, gdWidth, commit, epk, size, byte, width, eskWidth, seedWidth,
      diversifierWidth, valueWidth, wire_width]

/-- The independent authenticated plaintext and primitive clauses construct the
ordered, width-checked trace; no run or transcript is an input. -/
theorem related_trace {p : Primitives} {v : Version} {i : Input} {n : Note}
    (source : Related p v i n) : ∃ cs, (program v i).ExactTrace p n cs :=
  match v with
  | .v1 => trace_v1 source
  | .v2 => trace_v2 source

/-- The concrete local interpreter recovers the very note in the source relation. -/
theorem recover_complete {v : Version} {i : Input} {n : Note}
    (source : Related localPrimitives v i n) : ∃ cs, recover v i = .ok (n, cs) := by
  obtain ⟨cs, trace⟩ := related_trace source
  exact ⟨cs, execute_trace.mpr ⟨cs, trace, rfl⟩⟩

end Zcash.Pools.Sapling.Recovery.Local
