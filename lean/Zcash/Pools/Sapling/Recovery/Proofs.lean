module
import all Init.Data.String.Defs

public import Zcash.Pools.Sapling.Recovery.Exec
public import Zcash.Primitives.Blake2b256.Proofs
public import Zcash.Encoding.Fields.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery
theorem hash256_model (p : Zcash.Primitives.Blake2b256.Personalization) (msg : ByteArray) :
    hash256Exec p msg = hash256 p msg := by
  simp [hash256Exec, hash256, Zcash.Primitives.Blake2b256.hash_eq_model]

theorem Operation.actual_eq_eval (op : Operation) (p : Primitives) : op.actual p = op.eval p := by
  cases op <;> simp [Operation.actual, Operation.eval, hash256_model]


private theorem byteEq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))

private instance : LawfulBEq ByteArray where
  eq_of_beq := byteEq
  rfl := by intro bytes; change (bytes.data == bytes.data) = true; simp

theorem run_sound {p : Primitives} {input : Input} {note : Note}
    (h : run p input = .ok note) : Related p input note := by
  simp only [run, plan, Plan.withPlaintext, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind] at h
  repeat' (split at h <;> try simp_all [Plan.bind, Plan.eval, Operation.actual_eq_eval, Operation.eval, Operation.width])
  subst note
  rename_i widths ockSize xOut out hOut outSize scalar xCanonical canonical hCanonical canonicalSize canonicalEq
    xShared shared hShared sharedSize kdfSize xPlain plain hPlain plainSize version
    eskSize eskEq rcmSize xGd gd hGd gdSize xCommit commit hCommit commitSize commitEq
    xEpk epk hEpk epkSize epkEq
  let ock := hash256 ockPersonal (zeros 32 ++ wire input.cv ++ wire input.cmu ++ wire input.ephemeralKey)
  let kdf := hash256 kdfPersonal (shared ++ wire input.ephemeralKey)
  let rcm := le 32 (number (p.blake512 "Zcash_ExpandSeed".toUTF8
    (part plain 20 32 ++ ByteArray.empty.push 4)) % scalarModulus)
  change ∃ w, OutgoingClause p input _ w ∧ _
  refine ⟨⟨out, ock, part out 32 32, shared, kdf, gd, rcm⟩, ?_⟩
  simp_all [OutgoingClause, PlaintextClause, SeedClause, CommitmentClause,
    EphemeralClause, Note.diversifier, Note.seed, Note.valueBytes, Note.version, ock, kdf, rcm]

theorem related_complete {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) : run p input = .ok note := by
  change ∃ w, OutgoingClause p input note w ∧ _ at h
  obtain ⟨w, ho, hp, hs, hc, he⟩ := h
  rcases ho with ⟨outWidth, ockEq, ockWidth, outgoingWidth, outgoingEq,
    pkdEq, eskEq, eskBound, pointEq⟩
  rcases hp with ⟨noteWidth, sharedEq, sharedWidth, kdfEq, kdfWidth,
    plainWidth, version, plainEq⟩
  rcases hs with ⟨eskHash, rcmHash, eskHashEq, eskHashWidth, eskCheck,
    rcmHashEq, rcmHashWidth, rcmEq, gdEq, gdWidth⟩
  cases note with
  | mk plaintext pkd =>
    simp only [Note.diversifier, Note.seed, Note.version] at *
    have versionByte : plaintext[0]! = 2 := UInt8.toNat_inj.mp (by simpa using version)
    simp only [CommitmentClause, EphemeralClause, Note.valueBytes] at hc he
    have pkdWidth : pkd.size = 32 := by simp [pkdEq, part, outgoingWidth]
    have wireSize (x : Zcash.Types.Hash32) : (wire x).size = 32 := by
      simp [wire, le, Zcash.Encoding.Fields.appendLE_size]
    simp only [String.toUTF8] at *
    simp [plainWidth] at versionByte
    simp [run, plan, Plan.withPlaintext, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind,
      Plan.eval, Operation.actual_eq_eval, Operation.eval, Operation.width, outWidth, noteWidth, ← ockEq,
      ockWidth, outgoingEq, outgoingWidth, ← pkdEq, pkdWidth, ← eskEq, eskBound,
      pointEq, sharedEq, sharedWidth, ← kdfEq, kdfWidth, plainEq, plainWidth,
      ← eskHashEq, eskHashWidth, eskCheck, ← rcmHashEq, rcmHashWidth,
      ← rcmEq, gdEq, gdWidth, hc, he, versionByte, wireSize]

theorem run_iff_related {p : Primitives} {input : Input} {note : Note} :
    run p input = .ok note ↔ Related p input note := ⟨run_sound, related_complete⟩

/-- Decryption and the deterministic key agreement determine the full note. -/
theorem related_deterministic {p : Primitives} {input : Input} {a b : Note}
    (ha : Related p input a) (hb : Related p input b) : a = b := by
  have ra := related_complete ha
  have rb := related_complete hb
  exact Except.ok.inj (ra.symm.trans rb)

theorem related_project_version {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) (index : Nat) :
    (note.project index).plaintextVersion = 2 := by
  obtain ⟨_, _, plain, _, _, _⟩ := h
  exact plain.2.2.2.2.2.2.1

private theorem roundtrip (b : ByteArray) : b = le b.size (number b) := by
  have field : Zcash.Encoding.Fields.LESpec b.size ⟨b, 0, b.size⟩ (number b)
      ⟨b, b.size, b.size⟩ :=
    ⟨⟨⟨Nat.zero_le _, Nat.le_refl _⟩, by simp [Zcash.Encoding.Fields.Cursor.advance], Nat.le_refl _⟩, rfl⟩
  have encoded : b.extract 0 b.size = le b.size (number b) :=
    Zcash.Encoding.Fields.appendLE_extract_of_spec field
  rwa [ByteArray.extract_zero_size] at encoded

/-- All bytes, including the memo, are retained. The value is unsigned; the
later completion stage owns the consensus monetary range. -/
theorem related_encoding {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) (index : Nat) :
    note.plaintext.size = 564 ∧ note.diversifier.size = 11 ∧ note.pkd.size = 32 ∧
    note.valueBytes = le 8 note.value ∧ note.value < 2 ^ 64 ∧
    note.seed.size = 32 ∧ note.memo.size = 512 ∧
    (note.project index).recipient.size = 43 ∧
    (note.project index).outputIndex = index ∧ (note.project index).value = Int.ofNat note.value ∧
    (note.project index).plaintextVersion = 2 := by
  have version := related_project_version h index
  obtain ⟨w, out, plain, _, _, _⟩ := h
  have size := plain.2.2.2.2.2.1
  have outgoing := out.2.2.2.1
  have pkd := out.2.2.2.2.2.1
  have width : note.valueBytes.size = 8 := by simp [Note.valueBytes, part, size]
  have range := Zcash.Encoding.Fields.littleEndianValue_in_range note.valueBytes 0 8
  have encoded := roundtrip note.valueBytes
  rw [width] at encoded
  refine ⟨size, ?_, ?_, encoded, ?_, ?_, ?_, ?_, rfl, rfl, version⟩
  · simp [Note.diversifier, part, size]
  · simp [pkd, part, outgoing]
  · simpa only [Note.value, number, width] using (show
      Zcash.Encoding.Fields.littleEndianValue note.valueBytes 0 8 < 2^64 from range)
  · simp [Note.seed, part, size]
  · simp [Note.memo, part, size]
  · simp [Note.project, Note.diversifier, pkd, part, size, outgoing]

end Zcash.Pools.Sapling.Recovery
