import Zcash.Header.Wire.LocalityProofs

namespace Zcash.Header.Wire

open Zcash.Encoding.Fields
open Zcash.Types

/-- Opaque appending preserves its supplied byte prefix. -/
theorem appendBytes_prefix (out bytes : ByteArray) :
    appendBytes out bytes = out ++ appendBytes ByteArray.empty bytes := by
  simp [appendBytes]

/-- Hash wire appending preserves its supplied byte prefix. -/
theorem appendHash_prefix (out : ByteArray) (hash : Hash32) :
    Hash32.appendWireBytes out hash =
      out ++ Hash32.appendWireBytes ByteArray.empty hash := by
  exact appendLE_prefix out 32 hash.toNat

/-- Header writing appends exactly the canonical header bytes after any existing
prefix, without inspecting that prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  rcases value with ⟨rawVersion, parentHash, merkleRoot, commitment, time, nBits, nonce, solution⟩
  let a := Zcash.Transaction.V1.appendUInt32 leading rawVersion
  let b := Hash32.appendWireBytes a parentHash
  let c := Hash32.appendWireBytes b merkleRoot
  let d := Hash32.appendWireBytes c commitment
  let e := Zcash.Transaction.V1.appendUInt32 d time
  let f := Zcash.Transaction.V1.appendUInt32 e nBits
  let g := appendBytes f nonce
  let h := appendCompactSize64 g solution.size
  let i := appendBytes h solution
  let a₀ := Zcash.Transaction.V1.appendUInt32 ByteArray.empty rawVersion
  let b₀ := Hash32.appendWireBytes a₀ parentHash
  let c₀ := Hash32.appendWireBytes b₀ merkleRoot
  let d₀ := Hash32.appendWireBytes c₀ commitment
  let e₀ := Zcash.Transaction.V1.appendUInt32 d₀ time
  let f₀ := Zcash.Transaction.V1.appendUInt32 e₀ nBits
  let g₀ := appendBytes f₀ nonce
  let h₀ := appendCompactSize64 g₀ solution.size
  let i₀ := appendBytes h₀ solution
  have aEq : a = leading ++ a₀ := by
    exact Zcash.Transaction.V1.appendUInt32_prefix leading rawVersion
  have bEq : b = leading ++ b₀ := by
    calc
      b = Hash32.appendWireBytes a parentHash := rfl
      _ = (leading ++ a₀) ++ Hash32.appendWireBytes ByteArray.empty parentHash := by
        rw [aEq, appendHash_prefix]
      _ = leading ++ (a₀ ++ Hash32.appendWireBytes ByteArray.empty parentHash) :=
        ByteArray.append_assoc
      _ = leading ++ b₀ := by
        rw [← appendHash_prefix]
  have cEq : c = leading ++ c₀ := by
    calc
      c = Hash32.appendWireBytes b merkleRoot := rfl
      _ = (leading ++ b₀) ++ Hash32.appendWireBytes ByteArray.empty merkleRoot := by
        rw [bEq, appendHash_prefix]
      _ = leading ++ (b₀ ++ Hash32.appendWireBytes ByteArray.empty merkleRoot) :=
        ByteArray.append_assoc
      _ = leading ++ c₀ := by
        rw [← appendHash_prefix]
  have dEq : d = leading ++ d₀ := by
    calc
      d = Hash32.appendWireBytes c commitment := rfl
      _ = (leading ++ c₀) ++ Hash32.appendWireBytes ByteArray.empty commitment := by
        rw [cEq, appendHash_prefix]
      _ = leading ++ (c₀ ++ Hash32.appendWireBytes ByteArray.empty commitment) :=
        ByteArray.append_assoc
      _ = leading ++ d₀ := by
        rw [← appendHash_prefix]
  have eEq : e = leading ++ e₀ := by
    calc
      e = Zcash.Transaction.V1.appendUInt32 d time := rfl
      _ = (leading ++ d₀) ++ Zcash.Transaction.V1.appendUInt32 ByteArray.empty time := by
        rw [dEq, Zcash.Transaction.V1.appendUInt32_prefix]
      _ = leading ++ (d₀ ++ Zcash.Transaction.V1.appendUInt32 ByteArray.empty time) :=
        ByteArray.append_assoc
      _ = leading ++ e₀ := by
        rw [← Zcash.Transaction.V1.appendUInt32_prefix]
  have fEq : f = leading ++ f₀ := by
    calc
      f = Zcash.Transaction.V1.appendUInt32 e nBits := rfl
      _ = (leading ++ e₀) ++ Zcash.Transaction.V1.appendUInt32 ByteArray.empty nBits := by
        rw [eEq, Zcash.Transaction.V1.appendUInt32_prefix]
      _ = leading ++ (e₀ ++ Zcash.Transaction.V1.appendUInt32 ByteArray.empty nBits) :=
        ByteArray.append_assoc
      _ = leading ++ f₀ := by
        rw [← Zcash.Transaction.V1.appendUInt32_prefix]
  have gEq : g = leading ++ g₀ := by
    calc
      g = appendBytes f nonce := rfl
      _ = (leading ++ f₀) ++ appendBytes ByteArray.empty nonce := by
        rw [fEq, appendBytes_prefix]
      _ = leading ++ (f₀ ++ appendBytes ByteArray.empty nonce) := ByteArray.append_assoc
      _ = leading ++ g₀ := by rw [← appendBytes_prefix]
  have hEq : h = leading ++ h₀ := by
    calc
      h = appendCompactSize64 g solution.size := rfl
      _ = (leading ++ g₀) ++ appendCompactSize64 ByteArray.empty solution.size := by
        rw [gEq, appendCompactSize64_prefix]
      _ = leading ++ (g₀ ++ appendCompactSize64 ByteArray.empty solution.size) :=
        ByteArray.append_assoc
      _ = leading ++ h₀ := by rw [← appendCompactSize64_prefix]
  have iEq : i = leading ++ i₀ := by
    calc
      i = appendBytes h solution := rfl
      _ = (leading ++ h₀) ++ appendBytes ByteArray.empty solution := by
        rw [hEq, appendBytes_prefix]
      _ = leading ++ (h₀ ++ appendBytes ByteArray.empty solution) := ByteArray.append_assoc
      _ = leading ++ i₀ := by rw [← appendBytes_prefix]
  change i = leading ++ i₀
  exact iEq

private theorem appendBytes_spec_with_suffix (out payload suffix : ByteArray) :
    BytesSpec payload.size
      { bytes := appendBytes out payload ++ suffix
        position := out.size
        limit := (appendBytes out payload).size + suffix.size }
      { start := out.size, stop := (appendBytes out payload).size }
      { bytes := appendBytes out payload ++ suffix
        position := (appendBytes out payload).size
        limit := (appendBytes out payload).size + suffix.size } := by
  refine ⟨?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp [appendBytes, ByteArray.size_append]
      omega
    · simp [appendBytes, ByteArray.size_append]
  · simp [Cursor.advance, appendBytes, ByteArray.size_append]
  · simp [appendBytes, ByteArray.size_append]

set_option maxHeartbeats 800000 in
private theorem header_value_spec_with_suffix (leading suffix : ByteArray) (value : Value)
    (wellFormed : value.WellFormed) :
    ∃ view,
      RawHeaderWireSpec
        { bytes := leading ++ append ByteArray.empty value ++ suffix
          position := leading.size
          limit := (leading ++ append ByteArray.empty value ++ suffix).size }
        view
        { bytes := leading ++ append ByteArray.empty value ++ suffix
          position := (leading ++ append ByteArray.empty value).size
          limit := (leading ++ append ByteArray.empty value ++ suffix).size } ∧
        view.materialize = value := by
  rcases value with ⟨rawVersion, parentHash, merkleRoot, commitment, time, nBits, nonce, solution⟩
  rcases wellFormed with ⟨nonceLength, solutionBound⟩
  let value : Value :=
    { rawVersion, parentHash, merkleRoot, commitment, time, nBits, nonce, solution }
  let versionBytes := Zcash.Transaction.V1.appendUInt32 ByteArray.empty rawVersion
  let parentBytes := Hash32.appendWireBytes ByteArray.empty parentHash
  let merkleBytes := Hash32.appendWireBytes ByteArray.empty merkleRoot
  let commitmentBytes := Hash32.appendWireBytes ByteArray.empty commitment
  let timeBytes := Zcash.Transaction.V1.appendUInt32 ByteArray.empty time
  let bitsBytes := Zcash.Transaction.V1.appendUInt32 ByteArray.empty nBits
  let lengthBytes := appendCompactSize64 ByteArray.empty solution.size
  let p1 := leading ++ versionBytes
  let p2 := p1 ++ parentBytes
  let p3 := p2 ++ merkleBytes
  let p4 := p3 ++ commitmentBytes
  let p5 := p4 ++ timeBytes
  let p6 := p5 ++ bitsBytes
  let p7 := p6 ++ nonce
  let p8 := p7 ++ lengthBytes
  let p9 := p8 ++ solution
  let frame := leading ++ append ByteArray.empty value ++ suffix
  let start : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let stop : Cursor := { bytes := frame, position := p9.size, limit := frame.size }
  let nonceSpan : Span := { start := p6.size, stop := p7.size }
  let solutionSpan : Span := { start := p8.size, stop := p9.size }
  have hashBound (hash : Hash32) : hash.toNat < 256 ^ 32 := by
    have power : 2 ^ 256 = 256 ^ 32 := by decide
    rw [← power]
    exact hash.isLt
  have uint32Bound (word : UInt32) : word.toNat < 256 ^ 4 := by
    simpa [UInt32.size] using word.toNat_lt_size
  have appendEmptyExpanded :
      append ByteArray.empty value =
        ((((((((versionBytes ++ parentBytes) ++ merkleBytes) ++ commitmentBytes) ++ timeBytes) ++
          bitsBytes) ++ nonce) ++ lengthBytes) ++ solution) := by
    change appendBytes
      (appendCompactSize64
        (appendBytes
          (Zcash.Transaction.V1.appendUInt32
            (Zcash.Transaction.V1.appendUInt32
              (Hash32.appendWireBytes
                (Hash32.appendWireBytes
                  (Hash32.appendWireBytes
                    (Zcash.Transaction.V1.appendUInt32 ByteArray.empty rawVersion)
                    parentHash)
                  merkleRoot)
                commitment)
              time)
            nBits)
          nonce)
        solution.size)
      solution =
      ((((((((versionBytes ++ parentBytes) ++ merkleBytes) ++ commitmentBytes) ++ timeBytes) ++
        bitsBytes) ++ nonce) ++ lengthBytes) ++ solution)
    rw [Zcash.Transaction.V1.appendUInt32_prefix, appendHash_prefix, appendHash_prefix,
      appendHash_prefix, Zcash.Transaction.V1.appendUInt32_prefix,
      Zcash.Transaction.V1.appendUInt32_prefix, appendBytes_prefix,
      appendCompactSize64_prefix, appendBytes_prefix]
    simp [appendBytes, versionBytes, parentBytes, merkleBytes, commitmentBytes, timeBytes,
      bitsBytes, lengthBytes]
  have frameEq : frame = p9 ++ suffix := by
    dsimp [frame, p9, p8, p7, p6, p5, p4, p3, p2, p1]
    rw [appendEmptyExpanded]
    simp only [ByteArray.append_assoc]
  have headerEnd : leading ++ append ByteArray.empty value = p9 := by
    dsimp [p9, p8, p7, p6, p5, p4, p3, p2, p1]
    rw [appendEmptyExpanded]
    simp only [ByteArray.append_assoc]
  have versionPrefix : appendLE leading 4 rawVersion.toNat = p1 := by
    dsimp [p1, versionBytes, Zcash.Transaction.V1.appendUInt32]
    exact appendLE_prefix leading 4 rawVersion.toNat
  have parentPrefix : appendLE p1 32 parentHash.toNat = p2 := by
    dsimp [p2, parentBytes]
    exact appendLE_prefix p1 32 parentHash.toNat
  have merklePrefix : appendLE p2 32 merkleRoot.toNat = p3 := by
    dsimp [p3, merkleBytes]
    exact appendLE_prefix p2 32 merkleRoot.toNat
  have commitmentPrefix : appendLE p3 32 commitment.toNat = p4 := by
    dsimp [p4, commitmentBytes]
    exact appendLE_prefix p3 32 commitment.toNat
  have timePrefix : appendLE p4 4 time.toNat = p5 := by
    dsimp [p5, timeBytes, Zcash.Transaction.V1.appendUInt32]
    exact appendLE_prefix p4 4 time.toNat
  have bitsPrefix : appendLE p5 4 nBits.toNat = p6 := by
    dsimp [p6, bitsBytes, Zcash.Transaction.V1.appendUInt32]
    exact appendLE_prefix p5 4 nBits.toNat
  have noncePrefix : appendBytes p6 nonce = p7 := by
    dsimp [p7]
    simp [appendBytes, ByteArray.fastAppend_eq]
  have lengthPrefix : appendCompactSize64 p7 solution.size = p8 := by
    dsimp [p8, lengthBytes]
    exact appendCompactSize64_prefix p7 solution.size
  have solutionPrefix : appendBytes p8 solution = p9 := by
    dsimp [p9]
    simp [appendBytes, ByteArray.fastAppend_eq]
  let tail1 := parentBytes ++ merkleBytes ++ commitmentBytes ++ timeBytes ++ bitsBytes ++ nonce ++
    lengthBytes ++ solution ++ suffix
  let tail2 := merkleBytes ++ commitmentBytes ++ timeBytes ++ bitsBytes ++ nonce ++ lengthBytes ++
    solution ++ suffix
  let tail3 := commitmentBytes ++ timeBytes ++ bitsBytes ++ nonce ++ lengthBytes ++ solution ++ suffix
  let tail4 := timeBytes ++ bitsBytes ++ nonce ++ lengthBytes ++ solution ++ suffix
  let tail5 := bitsBytes ++ nonce ++ lengthBytes ++ solution ++ suffix
  let tail6 := nonce ++ lengthBytes ++ solution ++ suffix
  let tail7 := lengthBytes ++ solution ++ suffix
  let tail8 := solution ++ suffix
  have versionRaw := appendLE_spec_with_suffix leading 4 rawVersion.toNat tail1
    (uint32Bound rawVersion)
  have parentRaw := appendLE_spec_with_suffix p1 32 parentHash.toNat tail2 (hashBound parentHash)
  have merkleRaw := appendLE_spec_with_suffix p2 32 merkleRoot.toNat tail3 (hashBound merkleRoot)
  have commitmentRaw := appendLE_spec_with_suffix p3 32 commitment.toNat tail4 (hashBound commitment)
  have timeRaw := appendLE_spec_with_suffix p4 4 time.toNat tail5 (uint32Bound time)
  have bitsRaw := appendLE_spec_with_suffix p5 4 nBits.toNat tail6 (uint32Bound nBits)
  have nonceRaw := appendBytes_spec_with_suffix p6 nonce tail7
  have lengthRaw := appendCompactSize64_spec_with_suffix p7 solution.size tail8 solutionBound
  have solutionRaw := appendBytes_spec_with_suffix p8 solution suffix
  have p1Frame : p1 ++ tail1 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, p5, p4, p3, p2, p1, tail1]
    simp only [ByteArray.append_assoc]
  have p2Frame : p2 ++ tail2 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, p5, p4, p3, p2, tail2]
    simp only [ByteArray.append_assoc]
  have p3Frame : p3 ++ tail3 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, p5, p4, p3, tail3]
    simp only [ByteArray.append_assoc]
  have p4Frame : p4 ++ tail4 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, p5, p4, tail4]
    simp only [ByteArray.append_assoc]
  have p5Frame : p5 ++ tail5 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, p5, tail5]
    simp only [ByteArray.append_assoc]
  have p6Frame : p6 ++ tail6 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, p6, tail6]
    simp only [ByteArray.append_assoc]
  have p7Frame : p7 ++ tail7 = frame := by
    rw [frameEq]
    dsimp [p9, p8, p7, tail7]
    simp only [ByteArray.append_assoc]
  have p8Frame : p8 ++ tail8 = frame := by
    rw [frameEq]
    dsimp [p9, p8, tail8]
    simp only [ByteArray.append_assoc]
  have p9Frame : p9 ++ suffix = frame := frameEq.symm
  have p1Position : leading.size + 4 = p1.size := by
    rw [← versionPrefix, appendLE_size]
  have p2Position : p1.size + 32 = p2.size := by
    rw [← parentPrefix, appendLE_size]
  have p3Position : p2.size + 32 = p3.size := by
    rw [← merklePrefix, appendLE_size]
  have p4Position : p3.size + 32 = p4.size := by
    rw [← commitmentPrefix, appendLE_size]
  have p5Position : p4.size + 4 = p5.size := by
    rw [← timePrefix, appendLE_size]
  have p6Position : p5.size + 4 = p6.size := by
    rw [← bitsPrefix, appendLE_size]
  have p8Position : p7.size + compactSizeWidth solution.size = p8.size := by
    rw [← lengthPrefix, appendCompactSize64_size]
  have p1Limit : p1.size + tail1.size = frame.size := by
    rw [← ByteArray.size_append, p1Frame]
  have p2Limit : p2.size + tail2.size = frame.size := by
    rw [← ByteArray.size_append, p2Frame]
  have p3Limit : p3.size + tail3.size = frame.size := by
    rw [← ByteArray.size_append, p3Frame]
  have p4Limit : p4.size + tail4.size = frame.size := by
    rw [← ByteArray.size_append, p4Frame]
  have p5Limit : p5.size + tail5.size = frame.size := by
    rw [← ByteArray.size_append, p5Frame]
  have p6Limit : p6.size + tail6.size = frame.size := by
    rw [← ByteArray.size_append, p6Frame]
  have p7Limit : p7.size + tail7.size = frame.size := by
    rw [← ByteArray.size_append, p7Frame]
  have p8Limit : p8.size + tail8.size = frame.size := by
    rw [← ByteArray.size_append, p8Frame]
  have p9Limit : p9.size + suffix.size = frame.size := by
    rw [← ByteArray.size_append, p9Frame]
  have versionSpec : LESpec 4
      { bytes := frame, position := leading.size, limit := frame.size } rawVersion.toNat
      { bytes := frame, position := p1.size, limit := frame.size } := by
    rw [versionPrefix, p1Frame, p1Limit, p1Position] at versionRaw
    exact versionRaw
  have parentSpec : LESpec 32
      { bytes := frame, position := p1.size, limit := frame.size } parentHash.toNat
      { bytes := frame, position := p2.size, limit := frame.size } := by
    rw [parentPrefix, p2Frame, p2Limit, p2Position] at parentRaw
    exact parentRaw
  have merkleSpec : LESpec 32
      { bytes := frame, position := p2.size, limit := frame.size } merkleRoot.toNat
      { bytes := frame, position := p3.size, limit := frame.size } := by
    rw [merklePrefix, p3Frame, p3Limit, p3Position] at merkleRaw
    exact merkleRaw
  have commitmentSpec : LESpec 32
      { bytes := frame, position := p3.size, limit := frame.size } commitment.toNat
      { bytes := frame, position := p4.size, limit := frame.size } := by
    rw [commitmentPrefix, p4Frame, p4Limit, p4Position] at commitmentRaw
    exact commitmentRaw
  have timeSpec : LESpec 4
      { bytes := frame, position := p4.size, limit := frame.size } time.toNat
      { bytes := frame, position := p5.size, limit := frame.size } := by
    rw [timePrefix, p5Frame, p5Limit, p5Position] at timeRaw
    exact timeRaw
  have bitsSpec : LESpec 4
      { bytes := frame, position := p5.size, limit := frame.size } nBits.toNat
      { bytes := frame, position := p6.size, limit := frame.size } := by
    rw [bitsPrefix, p6Frame, p6Limit, p6Position] at bitsRaw
    exact bitsRaw
  have nonceSpec : BytesSpec 32
      { bytes := frame, position := p6.size, limit := frame.size } nonceSpan
      { bytes := frame, position := p7.size, limit := frame.size } := by
    rw [noncePrefix, p7Frame, p7Limit] at nonceRaw
    simpa only [nonceLength] using nonceRaw
  have lengthSpec : CompactSize64Spec
      { bytes := frame, position := p7.size, limit := frame.size } solution.size
      { bytes := frame, position := p8.size, limit := frame.size } := by
    rw [lengthPrefix, p8Frame, p8Limit, p8Position] at lengthRaw
    exact lengthRaw
  have solutionSpec : BytesSpec solution.size
      { bytes := frame, position := p8.size, limit := frame.size } solutionSpan
      { bytes := frame, position := p9.size, limit := frame.size } := by
    rw [solutionPrefix, p9Frame, p9Limit] at solutionRaw
    exact solutionRaw
  have solutionLength : solutionSpan.length = solution.size := by
    dsimp [solutionSpan]
    rw [← solutionPrefix]
    simpa using bytesSpec_length solutionRaw
  have nonceFrame : frame = p6 ++ (nonce ++ (lengthBytes ++ solution ++ suffix)) := by
    rw [frameEq]
    dsimp [p9, p8, p7]
    simp only [ByteArray.append_assoc]
  have solutionFrame : frame = p8 ++ (solution ++ suffix) := by
    rw [frameEq]
    dsimp [p9]
    exact ByteArray.append_assoc
  have nonceExtract : nonceSpan.extract frame = nonce := by
    dsimp [nonceSpan]
    rw [nonceFrame]
    calc
      (p6 ++ (nonce ++ (lengthBytes ++ solution ++ suffix))).extract p6.size p7.size =
          (nonce ++ (lengthBytes ++ solution ++ suffix)).extract 0 nonce.size := by
        dsimp [p7]
        simpa only [Nat.add_zero, ByteArray.size_append] using ByteArray.extract_append_size_add
          (a := p6) (b := nonce ++ (lengthBytes ++ solution ++ suffix)) (i := 0)
          (j := nonce.size)
      _ = nonce := ByteArray.extract_append_eq_left (a := nonce)
        (b := lengthBytes ++ solution ++ suffix) rfl
  have solutionExtract : solutionSpan.extract frame = solution := by
    dsimp [solutionSpan]
    rw [solutionFrame]
    calc
      (p8 ++ (solution ++ suffix)).extract p8.size p9.size =
          (solution ++ suffix).extract 0 solution.size := by
        dsimp [p9]
        simpa only [Nat.add_zero, ByteArray.size_append] using ByteArray.extract_append_size_add
          (a := p8) (b := solution ++ suffix) (i := 0) (j := solution.size)
      _ = solution := ByteArray.extract_append_eq_left (a := solution) (b := suffix) rfl
  refine ⟨
    { cursor := start
      span := { start := leading.size, stop := p9.size }
      rawVersion
      parentHash
      merkleRoot
      commitment
      time
      nBits
      nonce := nonceSpan
      solution := solutionSpan }, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_,
      { bytes := frame, position := p1.size, limit := frame.size },
      { bytes := frame, position := p2.size, limit := frame.size },
      { bytes := frame, position := p3.size, limit := frame.size },
      { bytes := frame, position := p4.size, limit := frame.size },
      { bytes := frame, position := p5.size, limit := frame.size },
      { bytes := frame, position := p6.size, limit := frame.size },
      { bytes := frame, position := p7.size, limit := frame.size },
      { bytes := frame, position := p8.size, limit := frame.size }, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [headerEnd]
    · exact ⟨rawVersion.toNat, versionSpec, UInt32.ofNat_toNat.symm⟩
    · exact ⟨parentHash.toNat, parentSpec, by simp⟩
    · exact ⟨merkleRoot.toNat, merkleSpec, by simp⟩
    · exact ⟨commitment.toNat, commitmentSpec, by simp⟩
    · exact ⟨time.toNat, timeSpec, UInt32.ofNat_toNat.symm⟩
    · exact ⟨nBits.toNat, bitsSpec, UInt32.ofNat_toNat.symm⟩
    · exact nonceSpec
    · simpa only [solutionLength] using lengthSpec
    · rw [headerEnd, ← frameEq]
      simpa only [solutionLength] using solutionSpec
  · change
      { rawVersion, parentHash, merkleRoot, commitment, time, nBits,
        nonce := nonceSpan.extract frame, solution := solutionSpan.extract frame } = value
    rw [nonceExtract, solutionExtract]


/-- The checked encoder succeeds exactly on the stated fixed-nonce and
full-u64-solution value domain. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ bytes = append ByteArray.empty value := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed, eq_comm]

/-- Every canonical checked encoding, with arbitrary retained leading and
trailing bytes, has a raw source view at its exact header interval. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (wellFormed : value.WellFormed) :
    ∃ view,
      RawHeaderWireSpec
        { bytes := append leading value ++ suffix
          position := leading.size
          limit := (append leading value ++ suffix).size }
        view
        { bytes := append leading value ++ suffix
          position := (append leading value).size
          limit := (append leading value ++ suffix).size } ∧
        view.materialize = value := by
  rcases header_value_spec_with_suffix leading suffix value wellFormed with
    ⟨view, specified, materialized⟩
  refine ⟨view, ?_, materialized⟩
  rw [append_prefix leading value]
  simpa only [ByteArray.empty_append, ByteArray.append_assoc] using specified

/-- Every raw source view materializes to a value accepted by the checked
encoder's representability domain. -/
theorem RawHeaderWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) : view.materialize.WellFormed := by
  obtain ⟨⟨nonceValid, _⟩, ⟨solutionValid, _⟩⟩ := specified.opaque_spans
  obtain ⟨_, _, length, _⟩ := specified.solution_length
  constructor
  · change (view.nonce.extract view.bytes).size = 32
    rw [Span.extract_size nonceValid, specified.nonce_length]
  · change (view.solution.extract view.bytes).size ≤ maxCompactSize64
    rw [Span.extract_size solutionValid]
    exact CompactSize64Spec_value_range length

/-- A raw header source view reconstructs to the exact canonical bytes of its
materialized value. -/
theorem RawHeaderWireSpec.append_reconstruct {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    append ByteArray.empty view.materialize = view.span.extract view.bytes := by
  rcases specified.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := versionLE.1.bytes_eq
  have afterParentBytes : afterParent.bytes = cursor.bytes :=
    parentLE.1.bytes_eq.trans afterVersionBytes
  have afterMerkleBytes : afterMerkle.bytes = cursor.bytes :=
    merkleLE.1.bytes_eq.trans afterParentBytes
  have afterCommitmentBytes : afterCommitment.bytes = cursor.bytes :=
    commitmentLE.1.bytes_eq.trans afterMerkleBytes
  have afterTimeBytes : afterTime.bytes = cursor.bytes :=
    timeLE.1.bytes_eq.trans afterCommitmentBytes
  have afterBitsBytes : afterBits.bytes = cursor.bytes :=
    bitsLE.1.bytes_eq.trans afterTimeBytes
  have afterNonceBytes : afterNonce.bytes = cursor.bytes :=
    nonce.1.bytes_eq.trans afterBitsBytes
  have afterLengthBytes : afterLength.bytes = cursor.bytes :=
    length.consumes.bytes_eq.trans afterNonceBytes
  have versionExtract :
      cursor.bytes.extract cursor.position afterVersion.position =
        Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.rawVersion := by
    exact Zcash.Transaction.V1.appendUInt32_extract_of_spec
      ⟨versionRaw, versionLE, versionEq⟩ |>.symm
  have parentExtract :
      cursor.bytes.extract afterVersion.position afterParent.position =
        Hash32.appendWireBytes ByteArray.empty view.parentHash := by
    simpa [Hash32.appendWireBytes, afterVersionBytes] using
      Zcash.Transaction.V1.Hash32WireSpec.source_extract_eq_appendLE
        ⟨parentRaw, parentLE, parentEq⟩
  have merkleExtract :
      cursor.bytes.extract afterParent.position afterMerkle.position =
        Hash32.appendWireBytes ByteArray.empty view.merkleRoot := by
    simpa [Hash32.appendWireBytes, afterParentBytes] using
      Zcash.Transaction.V1.Hash32WireSpec.source_extract_eq_appendLE
        ⟨merkleRaw, merkleLE, merkleEq⟩
  have commitmentExtract :
      cursor.bytes.extract afterMerkle.position afterCommitment.position =
        Hash32.appendWireBytes ByteArray.empty view.commitment := by
    simpa [Hash32.appendWireBytes, afterMerkleBytes] using
      Zcash.Transaction.V1.Hash32WireSpec.source_extract_eq_appendLE
        ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  have timeExtract :
      cursor.bytes.extract afterCommitment.position afterTime.position =
        Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.time := by
    simpa [afterCommitmentBytes] using
      Zcash.Transaction.V1.appendUInt32_extract_of_spec ⟨timeRaw, timeLE, timeEq⟩ |>.symm
  have bitsExtract :
      cursor.bytes.extract afterTime.position afterBits.position =
        Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.nBits := by
    simpa [afterTimeBytes] using
      Zcash.Transaction.V1.appendUInt32_extract_of_spec ⟨bitsRaw, bitsLE, bitsEq⟩ |>.symm
  have nonceExtract :
      cursor.bytes.extract afterBits.position afterNonce.position =
        view.nonce.extract view.bytes := by
    simpa [View.bytes, specified.cursor_eq, afterBitsBytes] using (bytesSpec_extract nonce).symm
  have lengthExtract :
      cursor.bytes.extract afterNonce.position afterLength.position =
        appendCompactSize64 ByteArray.empty view.solution.length := by
    simpa [afterNonceBytes] using appendCompactSize64_extract_of_spec length
  have solutionExtract :
      cursor.bytes.extract afterLength.position next.position =
        view.solution.extract view.bytes := by
    simpa [View.bytes, specified.cursor_eq, afterLengthBytes] using (bytesSpec_extract solution).symm
  have solutionValid : view.solution.ValidFor view.bytes := by
    have valid := bytesSpec_span_valid solution
    rw [afterLengthBytes] at valid
    simpa [View.bytes, specified.cursor_eq] using valid
  have solutionSize : (view.solution.extract view.bytes).size = view.solution.length :=
    Span.extract_size solutionValid |>.trans (bytesSpec_length solution)
  have versionPosition := versionLE.1.position_eq
  have parentPosition := parentLE.1.position_eq
  have merklePosition := merkleLE.1.position_eq
  have commitmentPosition := commitmentLE.1.position_eq
  have timePosition := timeLE.1.position_eq
  have bitsPosition := bitsLE.1.position_eq
  have noncePosition := nonce.1.position_eq
  have lengthPosition := length.consumes.position_eq
  have solutionPosition := solution.1.position_eq
  have versionToEnd : afterVersion.position ≤ next.position := by omega
  have parentToEnd : afterParent.position ≤ next.position := by omega
  have merkleToEnd : afterMerkle.position ≤ next.position := by omega
  have commitmentToEnd : afterCommitment.position ≤ next.position := by omega
  have timeToEnd : afterTime.position ≤ next.position := by omega
  have bitsToEnd : afterBits.position ≤ next.position := by omega
  have nonceToEnd : afterNonce.position ≤ next.position := by omega
  have lengthToEnd : afterLength.position ≤ next.position := by omega
  have splitVersion :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterVersion.position ++
          cursor.bytes.extract afterVersion.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterVersion.position (by omega) versionToEnd
  have splitParent :
      cursor.bytes.extract afterVersion.position next.position =
        cursor.bytes.extract afterVersion.position afterParent.position ++
          cursor.bytes.extract afterParent.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterParent.position (by omega) parentToEnd
  have splitMerkle :
      cursor.bytes.extract afterParent.position next.position =
        cursor.bytes.extract afterParent.position afterMerkle.position ++
          cursor.bytes.extract afterMerkle.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterMerkle.position (by omega) merkleToEnd
  have splitCommitment :
      cursor.bytes.extract afterMerkle.position next.position =
        cursor.bytes.extract afterMerkle.position afterCommitment.position ++
          cursor.bytes.extract afterCommitment.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterCommitment.position (by omega) commitmentToEnd
  have splitTime :
      cursor.bytes.extract afterCommitment.position next.position =
        cursor.bytes.extract afterCommitment.position afterTime.position ++
          cursor.bytes.extract afterTime.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterTime.position (by omega) timeToEnd
  have splitBits :
      cursor.bytes.extract afterTime.position next.position =
        cursor.bytes.extract afterTime.position afterBits.position ++
          cursor.bytes.extract afterBits.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterBits.position (by omega) bitsToEnd
  have splitNonce :
      cursor.bytes.extract afterBits.position next.position =
        cursor.bytes.extract afterBits.position afterNonce.position ++
          cursor.bytes.extract afterNonce.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterNonce.position (by omega) nonceToEnd
  have splitLength :
      cursor.bytes.extract afterNonce.position next.position =
        cursor.bytes.extract afterNonce.position afterLength.position ++
          cursor.bytes.extract afterLength.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterLength.position (by omega) lengthToEnd
  have encodedExpanded :
      append ByteArray.empty view.materialize =
        ((((((((Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.rawVersion ++
          Hash32.appendWireBytes ByteArray.empty view.parentHash) ++
          Hash32.appendWireBytes ByteArray.empty view.merkleRoot) ++
          Hash32.appendWireBytes ByteArray.empty view.commitment) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.time) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.nBits) ++
          view.nonce.extract view.bytes) ++
          appendCompactSize64 ByteArray.empty view.solution.length) ++
          view.solution.extract view.bytes) := by
    unfold View.materialize append
    rw [appendBytes_prefix, appendCompactSize64_prefix, appendBytes_prefix,
      Zcash.Transaction.V1.appendUInt32_prefix, Zcash.Transaction.V1.appendUInt32_prefix,
      appendHash_prefix, appendHash_prefix, appendHash_prefix,
      Zcash.Transaction.V1.appendUInt32_prefix]
    simp [appendBytes, ByteArray.fastAppend_eq, solutionSize]
  have reconstructed :
      cursor.bytes.extract cursor.position next.position =
        ((((((((Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.rawVersion ++
          Hash32.appendWireBytes ByteArray.empty view.parentHash) ++
          Hash32.appendWireBytes ByteArray.empty view.merkleRoot) ++
          Hash32.appendWireBytes ByteArray.empty view.commitment) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.time) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.nBits) ++
          view.nonce.extract view.bytes) ++
          appendCompactSize64 ByteArray.empty view.solution.length) ++
          view.solution.extract view.bytes) := by
    calc
      cursor.bytes.extract cursor.position next.position =
          cursor.bytes.extract cursor.position afterVersion.position ++
            (cursor.bytes.extract afterVersion.position afterParent.position ++
              (cursor.bytes.extract afterParent.position afterMerkle.position ++
                (cursor.bytes.extract afterMerkle.position afterCommitment.position ++
                  (cursor.bytes.extract afterCommitment.position afterTime.position ++
                    (cursor.bytes.extract afterTime.position afterBits.position ++
                      (cursor.bytes.extract afterBits.position afterNonce.position ++
                        (cursor.bytes.extract afterNonce.position afterLength.position ++
                          cursor.bytes.extract afterLength.position next.position))))))) := by
        rw [splitVersion, splitParent, splitMerkle, splitCommitment, splitTime, splitBits,
          splitNonce, splitLength]
      _ = ((((((((Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.rawVersion ++
          Hash32.appendWireBytes ByteArray.empty view.parentHash) ++
          Hash32.appendWireBytes ByteArray.empty view.merkleRoot) ++
          Hash32.appendWireBytes ByteArray.empty view.commitment) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.time) ++
          Zcash.Transaction.V1.appendUInt32 ByteArray.empty view.nBits) ++
          view.nonce.extract view.bytes) ++
          appendCompactSize64 ByteArray.empty view.solution.length) ++
          view.solution.extract view.bytes) := by
        rw [versionExtract, parentExtract, merkleExtract, commitmentExtract, timeExtract,
          bitsExtract, nonceExtract, lengthExtract, solutionExtract]
        simp only [← ByteArray.append_assoc]
  calc
    append ByteArray.empty view.materialize =
        cursor.bytes.extract cursor.position next.position := encodedExpanded.trans reconstructed.symm
    _ = view.span.extract view.bytes := by
      simp [Span.extract, View.bytes, specified.start_eq, specified.stop_eq, specified.cursor_eq]

/-- The checked encoder reproduces exactly the header interval parsed by a raw
source witness. -/
theorem RawHeaderWireSpec.encode_original {cursor : Cursor} {view : View} {next : Cursor}
    (specified : RawHeaderWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.cursor.bytes) := by
  apply (encode_eq_some_iff _ _).mpr
  refine ⟨specified.materialize_wellFormed, ?_⟩
  exact specified.append_reconstruct.symm

/-- Exact decoding of a canonical checked encoding recovers its source view and
materialized value. -/
theorem decode_encode (value : Value) (wellFormed : value.WellFormed) :
    ∃ view,
      decodeExact
        { bytes := append ByteArray.empty value, position := 0,
          limit := (append ByteArray.empty value).size } = .ok view ∧
        view.materialize = value := by
  rcases wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value wellFormed with
    ⟨view, specified, materialized⟩
  refine ⟨view, ?_, materialized⟩
  apply (decodeExact_view_iff _ _).mpr
  simpa using specified

/-- Exact decoding of every successful checked encoding recovers its value. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view,
      decodeExact { bytes, position := 0, limit := bytes.size } = .ok view ∧
        view.materialize = value := by
  rcases (encode_eq_some_iff value bytes).mp encoded with ⟨wellFormed, bytesEq⟩
  subst bytes
  exact decode_encode value wellFormed

/-- Header-version admission is a separate threshold predicate; it is not a
condition of the raw wire grammar. -/
theorem versionAtLeastFour_iff (rawVersion : UInt32) :
    VersionAtLeastFour rawVersion ↔ 4 ≤ signedVersion rawVersion :=
  Iff.rfl
end Zcash.Header.Wire
