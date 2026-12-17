module

public import Init.Data.ByteArray.Lemmas
public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Header.Wire.Exec
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Header.Wire

open Zcash.Encoding.Fields
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure


/-- Prefix header execution is equivalent to the independent raw-header grammar. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ RawHeaderWireSpec cursor view next := by
  constructor
  · intro decoded
    cases versionDecoded : Zcash.Encoding.Words.readUInt32 cursor with
    | error error => simp [decodePrefix, versionDecoded] at decoded
    | ok versionResult =>
      rcases versionResult with ⟨rawVersion, afterVersion⟩
      cases parentDecoded : Zcash.Encoding.Words.readHash32 afterVersion with
      | error error => simp [decodePrefix, versionDecoded, parentDecoded] at decoded
      | ok parentResult =>
        rcases parentResult with ⟨parentHash, afterParent⟩
        cases merkleDecoded : Zcash.Encoding.Words.readHash32 afterParent with
        | error error => simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded] at decoded
        | ok merkleResult =>
          rcases merkleResult with ⟨merkleRoot, afterMerkle⟩
          cases commitmentDecoded : Zcash.Encoding.Words.readHash32 afterMerkle with
          | error error =>
            simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
              commitmentDecoded] at decoded
          | ok commitmentResult =>
            rcases commitmentResult with ⟨commitment, afterCommitment⟩
            cases timeDecoded : Zcash.Encoding.Words.readUInt32 afterCommitment with
            | error error =>
              simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
                commitmentDecoded, timeDecoded] at decoded
            | ok timeResult =>
              rcases timeResult with ⟨time, afterTime⟩
              cases bitsDecoded : Zcash.Encoding.Words.readUInt32 afterTime with
              | error error =>
                simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
                  commitmentDecoded, timeDecoded, bitsDecoded] at decoded
              | ok bitsResult =>
                rcases bitsResult with ⟨nBits, afterBits⟩
                cases nonceDecoded : readBytes 32 afterBits with
                | error error =>
                  simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
                    commitmentDecoded, timeDecoded, bitsDecoded, nonceDecoded] at decoded
                | ok nonceResult =>
                  rcases nonceResult with ⟨nonce, afterNonce⟩
                  cases lengthDecoded : readCompactSize64 afterNonce with
                  | error error =>
                    simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
                      commitmentDecoded, timeDecoded, bitsDecoded, nonceDecoded,
                      lengthDecoded] at decoded
                  | ok lengthResult =>
                    rcases lengthResult with ⟨solutionLength, afterLength⟩
                    cases solutionDecoded : readBytes solutionLength afterLength with
                    | error error =>
                      simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded,
                        commitmentDecoded, timeDecoded, bitsDecoded, nonceDecoded,
                        lengthDecoded, solutionDecoded] at decoded
                    | ok solutionResult =>
                      rcases solutionResult with ⟨solution, afterSolution⟩
                      let parsed : View :=
                        { cursor
                          span := { start := cursor.position, stop := afterSolution.position }
                          rawVersion
                          parentHash
                          merkleRoot
                          commitment
                          time
                          nBits
                          nonce
                          solution }
                      have same : (parsed, afterSolution) = (view, next) := by
                        simpa [parsed, decodePrefix, versionDecoded, parentDecoded,
                          merkleDecoded, commitmentDecoded, timeDecoded, bitsDecoded,
                          nonceDecoded, lengthDecoded, solutionDecoded] using decoded
                      obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                      subst view
                      subst next
                      dsimp [parsed]
                      have solutionBytes : BytesSpec solutionLength afterLength solution afterSolution :=
                        (readBytes_iff solutionLength afterLength solution afterSolution).mp
                          solutionDecoded
                      have solutionLengthEq : solution.length = solutionLength :=
                        bytesSpec_length solutionBytes
                      refine ⟨rfl, rfl, rfl, afterVersion, afterParent, afterMerkle,
                        afterCommitment, afterTime, afterBits, afterNonce, afterLength,
                        (Zcash.Encoding.Words.readUInt32_iff cursor rawVersion afterVersion).mp
                          versionDecoded,
                        (Zcash.Encoding.Words.readHash32_iff afterVersion parentHash afterParent).mp
                          parentDecoded,
                        (Zcash.Encoding.Words.readHash32_iff afterParent merkleRoot afterMerkle).mp
                          merkleDecoded,
                        (Zcash.Encoding.Words.readHash32_iff afterMerkle commitment afterCommitment).mp
                          commitmentDecoded,
                        (Zcash.Encoding.Words.readUInt32_iff afterCommitment time afterTime).mp
                          timeDecoded,
                        (Zcash.Encoding.Words.readUInt32_iff afterTime nBits afterBits).mp
                          bitsDecoded,
                        (readBytes_iff 32 afterBits nonce afterNonce).mp nonceDecoded, ?_, ?_⟩
                      · simpa [solutionLengthEq] using
                          (readCompactSize64_iff afterNonce solutionLength afterLength).mp lengthDecoded
                      · simpa [solutionLengthEq] using solutionBytes
  · intro specified
    rcases view with ⟨viewCursor, span, rawVersion, parentHash, merkleRoot, commitment,
      time, nBits, nonce, solution⟩
    rcases span with ⟨start, stop⟩
    rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterParent, afterMerkle,
      afterCommitment, afterTime, afterBits, afterNonce, afterLength, versionSpec, parentSpec,
      merkleSpec, commitmentSpec, timeSpec, bitsSpec, nonceSpec, lengthSpec, solutionSpec⟩
    change viewCursor = cursor at cursorEq
    change start = cursor.position at startEq
    change stop = next.position at stopEq
    subst viewCursor
    subst start
    subst stop
    have versionDecoded : Zcash.Encoding.Words.readUInt32 cursor = .ok (rawVersion, afterVersion) :=
      (Zcash.Encoding.Words.readUInt32_iff cursor rawVersion afterVersion).mpr versionSpec
    have parentDecoded : Zcash.Encoding.Words.readHash32 afterVersion = .ok (parentHash, afterParent) :=
      (Zcash.Encoding.Words.readHash32_iff afterVersion parentHash afterParent).mpr parentSpec
    have merkleDecoded : Zcash.Encoding.Words.readHash32 afterParent = .ok (merkleRoot, afterMerkle) :=
      (Zcash.Encoding.Words.readHash32_iff afterParent merkleRoot afterMerkle).mpr merkleSpec
    have commitmentDecoded : Zcash.Encoding.Words.readHash32 afterMerkle =
        .ok (commitment, afterCommitment) :=
      (Zcash.Encoding.Words.readHash32_iff afterMerkle commitment afterCommitment).mpr commitmentSpec
    have timeDecoded : Zcash.Encoding.Words.readUInt32 afterCommitment = .ok (time, afterTime) :=
      (Zcash.Encoding.Words.readUInt32_iff afterCommitment time afterTime).mpr timeSpec
    have bitsDecoded : Zcash.Encoding.Words.readUInt32 afterTime = .ok (nBits, afterBits) :=
      (Zcash.Encoding.Words.readUInt32_iff afterTime nBits afterBits).mpr bitsSpec
    have nonceDecoded : readBytes 32 afterBits = .ok (nonce, afterNonce) :=
      (readBytes_iff 32 afterBits nonce afterNonce).mpr nonceSpec
    have lengthDecoded : readCompactSize64 afterNonce = .ok (solution.length, afterLength) :=
      (readCompactSize64_iff afterNonce solution.length afterLength).mpr lengthSpec
    have solutionDecoded : readBytes solution.length afterLength = .ok (solution, next) :=
      (readBytes_iff solution.length afterLength solution next).mpr solutionSpec
    simp [decodePrefix, versionDecoded, parentDecoded, merkleDecoded, commitmentDecoded,
      timeDecoded, bitsDecoded, nonceDecoded, lengthDecoded, solutionDecoded]

/-- Every raw-header grammar instance preserves the source backing bytes and
bounded-view limit through its exact endpoint. -/
theorem RawHeaderWireSpec.next_eq {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    next = { cursor with position := next.position } := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterParent, afterMerkle,
    afterCommitment, afterTime, afterBits, afterNonce, afterLength, version, parent, merkle,
    commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  have bytesEq : next.bytes = cursor.bytes :=
    solution.1.bytes_eq.trans
      (length.consumes.bytes_eq.trans
        (nonce.1.bytes_eq.trans
          (bitsLE.1.bytes_eq.trans
            (timeLE.1.bytes_eq.trans
              (commitmentLE.1.bytes_eq.trans
                (merkleLE.1.bytes_eq.trans
                  (parentLE.1.bytes_eq.trans versionLE.1.bytes_eq)))))))
  have limitEq : next.limit = cursor.limit :=
    solution.1.limit_eq.trans
      (length.consumes.limit_eq.trans
        (nonce.1.limit_eq.trans
          (bitsLE.1.limit_eq.trans
            (timeLE.1.limit_eq.trans
              (commitmentLE.1.limit_eq.trans
                (merkleLE.1.limit_eq.trans
                  (parentLE.1.limit_eq.trans versionLE.1.limit_eq)))))))
  cases cursor
  cases next
  simp_all

/-- Exact header execution is equivalent to exact raw-header framing. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      RawHeaderWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    cases prefixDecoded : decodePrefix cursor with
    | error error => simp [decodeExact, prefixDecoded] at decoded
    | ok prefixResult =>
      rcases prefixResult with ⟨parsed, next⟩
      by_cases exact : next.position = cursor.limit
      · have viewEq : parsed = view := by
          simpa [decodeExact, prefixDecoded, exact] using decoded
        subst view
        have source := (decodePrefix_view_iff cursor parsed next).mp prefixDecoded
        have nextEq : next = { cursor with position := cursor.limit } := by
          calc
            next = { cursor with position := next.position } := source.next_eq
            _ = { cursor with position := cursor.limit } := by rw [exact]
        rw [← nextEq]
        exact source
      · simp [decodeExact, prefixDecoded, exact] at decoded
  · intro specified
    have decodedPrefix :
        decodePrefix cursor = .ok (view, { cursor with position := cursor.limit }) :=
      (decodePrefix_view_iff cursor view _).mpr specified
    simp [decodeExact, decodedPrefix]

/-- The independent source grammar has a unique view and returned cursor for a
fixed starting cursor. -/
theorem RawHeaderWireSpec.unique {cursor : Cursor} {view view' : View} {next next' : Cursor}
    (left : RawHeaderWireSpec cursor view next) (right : RawHeaderWireSpec cursor view' next') :
    view = view' ∧ next = next' := by
  have decoded := (decodePrefix_view_iff cursor view next).mpr left
  have decoded' := (decodePrefix_view_iff cursor view' next').mpr right
  rw [decoded] at decoded'
  injection decoded' with same
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩


/-- The grammar retains the caller's source cursor exactly. -/
theorem RawHeaderWireSpec.cursor_eq {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.cursor = cursor :=
  specified.1

/-- The header span starts at the supplied cursor. -/
theorem RawHeaderWireSpec.start_eq {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.span.start = cursor.position :=
  specified.2.1

/-- The header span stops at its exact returned cursor position. -/
theorem RawHeaderWireSpec.stop_eq {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.span.stop = next.position :=
  specified.2.2.1

/-- The raw grammar exposes every ordered field relation without interpreting
the version, target, commitment, nonce, or solution. -/
theorem RawHeaderWireSpec.field_preservation {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    ∃ afterVersion afterParent afterMerkle afterCommitment afterTime afterBits afterNonce afterLength,
      Zcash.Encoding.Words.UInt32WireSpec cursor view.rawVersion afterVersion ∧
      Zcash.Encoding.Words.Hash32WireSpec afterVersion view.parentHash afterParent ∧
      Zcash.Encoding.Words.Hash32WireSpec afterParent view.merkleRoot afterMerkle ∧
      Zcash.Encoding.Words.Hash32WireSpec afterMerkle view.commitment afterCommitment ∧
      Zcash.Encoding.Words.UInt32WireSpec afterCommitment view.time afterTime ∧
      Zcash.Encoding.Words.UInt32WireSpec afterTime view.nBits afterBits ∧
      BytesSpec 32 afterBits view.nonce afterNonce ∧
      CompactSize64Spec afterNonce view.solution.length afterLength ∧
      BytesSpec view.solution.length afterLength view.solution next := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterParent, afterMerkle,
    afterCommitment, afterTime, afterBits, afterNonce, afterLength, version, parent, merkle,
    commitment, time, bits, nonce, length, solution⟩
  exact ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits,
    afterNonce, afterLength, version, parent, merkle, commitment, time, bits, nonce, length,
    solution⟩

/-- Every raw header consumes exactly its fixed prefix, canonical solution
length, and opaque solution. -/
theorem RawHeaderWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    cursor.Consumes next (encodedLength view.solution.length) := by
  rcases specified.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  have consumed :=
    Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans
          (Cursor.Consumes.trans
            (Cursor.Consumes.trans
              (Cursor.Consumes.trans
                (Cursor.Consumes.trans
                  (Cursor.Consumes.trans versionLE.1 parentLE.1)
                  merkleLE.1)
                commitmentLE.1)
              timeLE.1)
            bitsLE.1)
          nonce.1)
        length.consumes)
      solution.1
  simpa [encodedLength, fixedPrefixLength, Nat.add_assoc] using consumed


/-- Every raw header advances by at least the 140-byte fixed prefix and one
canonical CompactSize byte, independently of its opaque solution length. -/
theorem RawHeaderWireSpec.advances {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : cursor.AdvancesAtLeast next 141 := by
  have consumed := specified.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  have widthPositive := Zcash.Encoding.Fields.compactSizeWidth_positive view.solution.length
  unfold encodedLength fixedPrefixLength
  omega

/-- The exact consumed header span is valid in the original backing array. -/
theorem RawHeaderWireSpec.span_valid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.span.ValidFor view.bytes := by
  have consumed := specified.consumes
  unfold Span.ValidFor View.bytes
  rw [specified.cursor_eq, specified.start_eq, specified.stop_eq]
  exact ⟨consumed.advances.position_le,
    consumed.bytes_eq ▸ Nat.le_trans consumed.nextValid.1 consumed.nextValid.2⟩

/-- The source span has exactly the canonical raw-header length. -/
theorem RawHeaderWireSpec.header_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    view.span.length = encodedLength view.solution.length := by
  calc
    view.span.length = next.position - cursor.position := by
      unfold Span.length
      rw [specified.start_eq, specified.stop_eq]
    _ = encodedLength view.solution.length := by
      rw [specified.consumes.position_eq]
      simp

/-- The nonce is exactly 32 opaque source bytes within the header span. -/
theorem RawHeaderWireSpec.nonce_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.nonce.length = 32 := by
  rcases specified.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  exact bytesSpec_length nonce

/-- The declared canonical solution length is connected to the terminal opaque
source span, preserving the complete length-and-payload relation. -/
theorem RawHeaderWireSpec.solution_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    ∃ afterNonce afterLength, CompactSize64Spec afterNonce view.solution.length afterLength ∧
      BytesSpec view.solution.length afterLength view.solution next := by
  rcases specified.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  exact ⟨afterNonce, afterLength, length, solution⟩

/-- The Equihash input prefix ends after the time and bits fields, immediately
before the opaque nonce, at exactly 108 bytes from the header cursor. -/
theorem RawHeaderWireSpec.equihash_input_prefix {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    ∃ afterBits, cursor.Consumes afterBits equihashInputPrefixLength ∧
      afterBits.position = view.nonce.start := by
  rcases specified.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  refine ⟨afterBits, ?_, nonce.2.1.symm⟩
  simpa [equihashInputPrefixLength, Nat.add_assoc] using
    Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans
          (Cursor.Consumes.trans
            (Cursor.Consumes.trans versionLE.1 parentLE.1)
            merkleLE.1)
          commitmentLE.1)
        timeLE.1)
      bitsLE.1

/-- The standard `(200,9)` Equihash parameters select 1,344 opaque solution
bytes and the resulting 1,487-byte header. -/
theorem expectedSolutionLength_200_9 : ExpectedSolutionLength 200 9 1_344 :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem encodedLength_200_9 : encodedLength 1_344 = 1_487 := by
  decide

/-- The fixed historical `(48,5)` parameters select 36 opaque solution bytes
and the resulting 177-byte header. -/
theorem expectedSolutionLength_48_5 : ExpectedSolutionLength 48 5 36 :=
  Or.inr ⟨rfl, rfl, rfl⟩

theorem encodedLength_48_5 : encodedLength 36 = 177 := by
  decide

/-- The signed interpretation retains enough information to reconstruct the
original unsigned source word exactly. -/
theorem signedVersion_lossless (rawVersion : UInt32) :
    Int.ofNat rawVersion.toNat =
      if 0 ≤ signedVersion rawVersion then signedVersion rawVersion
      else signedVersion rawVersion + 4_294_967_296 := by
  by_cases small : rawVersion.toNat < 2_147_483_648
  · simp [signedVersion, small]
  · have lower : 2_147_483_648 ≤ rawVersion.toNat := Nat.le_of_not_gt small
    have upper : rawVersion.toNat < 4_294_967_296 := by
      simpa [UInt32.size] using rawVersion.toNat_lt_size
    have upperInt : (rawVersion.toNat : Int) < 4_294_967_296 := Int.ofNat_lt.mpr upper
    simp [signedVersion, small]
    omega


end Zcash.Header.Wire
