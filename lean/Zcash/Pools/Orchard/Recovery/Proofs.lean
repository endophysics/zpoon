module
import all Init.Data.String.Defs

public import Zcash.Pools.Orchard.Recovery.Exec
public import Zcash.Encoding.Fields.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The outgoing and note decryptions determine the complete note; no
injectivity assumption on any hash or group operation is needed. -/
theorem related_deterministic {p : Primitives} {input : Input} {a b : Note}
    (ha : Related p input a) (hb : Related p input b) : a = b := by
  change ∃ w, OutgoingClause p input a w ∧ _ at ha
  change ∃ w, OutgoingClause p input b w ∧ _ at hb
  obtain ⟨wa, oa, pa, _, _, _⟩ := ha
  obtain ⟨wb, ob, pb, _, _, _⟩ := hb
  obtain ⟨_, oaKey, _, _, oaDecrypt, oaPkd, oaEsk, _, _, _, _, _⟩ := oa
  obtain ⟨_, obKey, _, _, obDecrypt, obPkd, obEsk, _, _, _, _, _⟩ := ob
  have key : wa.ock = wb.ock := oaKey.trans obKey.symm
  have outgoing : wa.outgoing = wb.outgoing := by
    rw [key] at oaDecrypt
    exact Option.some.inj (oaDecrypt.symm.trans obDecrypt)
  have pkd : a.pkd = b.pkd := by rw [oaPkd, obPkd, outgoing]
  have esk : wa.esk = wb.esk := by rw [oaEsk, obEsk, outgoing]
  obtain ⟨_, paShared, _, paKey, _, _, _, paDecrypt⟩ := pa
  obtain ⟨_, pbShared, _, pbKey, _, _, _, pbDecrypt⟩ := pb
  have shared : wa.shared = wb.shared := by
    rw [esk, pkd] at paShared
    exact Option.some.inj (paShared.symm.trans pbShared)
  have noteKey : wa.kdf = wb.kdf := by rw [paKey, pbKey, shared]
  have plaintext : a.plaintext = b.plaintext := by
    rw [noteKey] at paDecrypt
    exact Option.some.inj (paDecrypt.symm.trans pbDecrypt)
  cases a; cases b; simp_all

theorem run_deterministic {p : Primitives} {input : Input} {a b : Note}
    (ha : run p input = .ok a) (hb : run p input = .ok b) : a = b := by
  exact Except.ok.inj (ha.symm.trans hb)

private theorem byteEq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))

theorem run_sound {p : Primitives} {input : Input} {note : Note}
    (h : run p input = .ok note) : Related p input note := by
  simp only [run, plan, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind] at h
  repeat' (split at h <;> try simp_all [Plan.bind, Plan.eval, Operation.eval, Operation.width])
  subst note
  rename_i widths ockSize xOut out hOut outSize scalar xAff affine hAff affSize onCurve
    xShared shared hShared sharedSize kdfSize xPlain plain hPlain plainSize version
    eskSize eskEq gdSize psiSize rcmSize xCommit commit hCommit commitSize commitEq
    xEpk epk hEpk epkSize epkEq
  let ock := p.blake256 "Zcash_Orchardock".toUTF8
    (zeros 32 ++ wire input.cv ++ wire input.cmx ++ wire input.ephemeralKey)
  let kdf := p.blake256 "Zcash_OrchardKDF".toUTF8 (shared ++ wire input.ephemeralKey)
  let gd := diversifyPrimitive p (part plain 1 11)
  let psi := le 32 (number (p.blake512 "Zcash_ExpandSeed".toUTF8
    (part plain 20 32 ++ ByteArray.empty.push 9 ++ wire input.nullifier)) % baseModulus)
  let rcm := le 32 (number (p.blake512 "Zcash_ExpandSeed".toUTF8
    (part plain 20 32 ++ ByteArray.empty.push 11 ++ gd ++ part out 0 32 ++
      part plain 12 8 ++ wire input.nullifier ++ psi)) % scalarModulus)
  change ∃ w, OutgoingClause p input _ w ∧ _
  refine ⟨⟨out, ock, part out 32 32, affine, shared, kdf, gd, psi, rcm⟩, ?_⟩
  simp_all [OutgoingClause, PlaintextClause, SeedClause, CommitmentClause,
    EphemeralClause, Note.diversifier, Note.seed, Note.valueBytes, Note.version,
    ock, kdf, gd, psi, rcm]
  simp [byteEq eskEq, byteEq commitEq, byteEq epkEq]

private instance : LawfulBEq ByteArray where
  eq_of_beq := byteEq
  rfl := by intro bytes; change (bytes.data == bytes.data) = true; simp

theorem related_complete {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) : run p input = .ok note := by
  change ∃ w, OutgoingClause p input note w ∧ _ at h
  obtain ⟨w, ho, hp, hs, hc, he⟩ := h
  rcases ho with ⟨outWidth, ockEq, ockWidth, outgoingWidth, outgoingEq,
    pkdEq, eskEq, eskPositive, eskBound, pointEq, pointWidth, pointValid⟩
  rcases hp with ⟨noteWidth, sharedEq, sharedWidth, kdfEq, kdfWidth,
    plainWidth, version, plainEq⟩
  rcases hs with ⟨eskHash, psiHash, rcmHash, eskHashEq, eskHashWidth,
    eskCheck, gdEq, gdWidth, psiHashEq, psiHashWidth, psiEq, rcmHashEq,
    rcmHashWidth, rcmEq⟩
  cases note with
  | mk plaintext pkd =>
    simp only [Note.diversifier, Note.seed, Note.valueBytes, Note.version] at *
    have versionByte : plaintext[0]! = 3 := UInt8.toNat_inj.mp (by simpa using version)
    simp only [CommitmentClause, EphemeralClause, Note.valueBytes] at hc he
    have wireSize (x : Zcash.Types.Hash32) : (wire x).size = 32 := by
      simp [wire, le, Zcash.Encoding.Fields.appendLE_size]
    simp only [String.toUTF8] at *
    simp [plainWidth] at versionByte
    simp [run, plan, Plan.require, Plan.ask, Bind.bind, Pure.pure, Plan.bind,
      Plan.eval, Operation.eval, Operation.width, outWidth, noteWidth, ← ockEq,
      ockWidth, outgoingEq, outgoingWidth, ← pkdEq, ← eskEq, eskPositive, eskBound,
      pointEq, pointWidth, pointValid, sharedEq, sharedWidth, ← kdfEq, kdfWidth,
      plainEq, plainWidth, ← eskHashEq, eskHashWidth, eskCheck, gdEq, gdWidth,
      ← psiHashEq, psiHashWidth, ← psiEq, ← rcmHashEq, rcmHashWidth, ← rcmEq, hc, he,
      wireSize, versionByte]

theorem run_iff_related {p : Primitives} {input : Input} {note : Note} :
    run p input = .ok note ↔ Related p input note :=
  ⟨run_sound, related_complete⟩

/-- A related note carries the selected Ironwood lead byte into the exact
completion projection, rather than a provider-supplied version. -/
theorem related_project_version {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) (index : Nat) :
    (note.project index).plaintextVersion = 3 := by
  change ∃ w, OutgoingClause p input note w ∧ _ at h
  obtain ⟨_, _, plain, _, _, _⟩ := h
  exact plain.2.2.2.2.2.2.1

private theorem roundtrip (b : ByteArray) : b = le b.size (number b) := by
  have field : Zcash.Encoding.Fields.LESpec b.size ⟨b, 0, b.size⟩ (number b)
      ⟨b, b.size, b.size⟩ :=
    ⟨⟨⟨Nat.zero_le _, Nat.le_refl _⟩, by simp [Zcash.Encoding.Fields.Cursor.advance], Nat.le_refl _⟩, rfl⟩
  have encoded : b.extract 0 b.size = le b.size (number b) :=
    Zcash.Encoding.Fields.appendLE_extract_of_spec field
  rwa [ByteArray.extract_zero_size] at encoded

/-- The value bytes used in the V3 randomness and commitment are exactly
the LE64 encoding of the projected unsigned quantity. Completion, not this
codec, owns the network-specific money range. -/
theorem related_encoding {p : Primitives} {input : Input} {note : Note}
    (h : Related p input note) (index : Nat) :
    note.plaintext.size = 564 ∧ note.diversifier.size = 11 ∧ note.pkd.size = 32 ∧
    note.valueBytes = le 8 note.value ∧ note.value < 2 ^ 64 ∧
    note.seed.size = 32 ∧ note.memo.size = 512 ∧
    (note.project index).recipient.size = 43 ∧
    (note.project index).outputIndex = index ∧ (note.project index).value = Int.ofNat note.value ∧
    (note.project index).plaintextVersion = 3 := by
  have version := related_project_version h index
  change ∃ w, OutgoingClause p input note w ∧ _ at h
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

theorem projected_deterministic {p : Primitives} {input : Input} {a b : Note}
    (ha : Related p input a) (hb : Related p input b) (index : Nat) :
    a.project index = b.project index := congrArg (·.project index) (related_deterministic ha hb)

end Zcash.Pools.Orchard.Recovery
