module

public import Zcash.Pools.Orchard.NoteTree.Codec
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Codec

open Zcash.Encoding.Fields
open Statement (pallasQ encodeBase encodeBase_value)

attribute [local simp] pure throw MonadExceptOf.throw Except.pure
private theorem runOk (value : α) (next : α → Except Error β) :
    (Except.ok value >>= next) = next value := rfl

private theorem runError (error : Error) (next : α → Except Error β) :
    (Except.error error >>= next) = Except.error error := rfl

attribute [local simp] runOk runError

private theorem cap_succ (h : Nat) : capacity (h + 1) = 2 * capacity h := by
  simp [capacity, Nat.pow_succ, Nat.mul_comm]

private theorem position_bound (tip : Tip α h) : tip.position < capacity h := by
  induction tip with
  | leaf => exact Nat.zero_lt_succ _
  | left child ih => rw [cap_succ]; simp only [Tip.position]; omega
  | right sibling child ih => rw [cap_succ]; simp only [Tip.position]; omega

private theorem parity_bound (base : Bottom) : base.parity < 2 := by
  cases base <;> simp [Bottom.parity]

/-- The SDK's optional member is present exactly on the least significant
position bit. In particular, the SDK reader's parity-normalized alternatives
are excluded by the authored format, even if they contain enough siblings. -/
theorem bottom_parity (tip : Tip Node (h + 1)) : (bottom tip).parity = tip.position % 2 := by
  induction h with
  | zero =>
    cases tip with
    | left child => cases child; rfl
    | right sibling child => cases child; rfl
  | succ h ih =>
    cases tip with
    | left child => exact ih child
    | right sibling child =>
      simp only [bottom, Tip.position, cap_succ, ih child]
      omega

/-- Upper ommers correspond one-for-one to set bits above level zero. -/
theorem upperCount_bits (tip : Tip Node (h + 1)) :
    upperCount tip = upperBits h (tip.position / 2) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases tip with
    | left child =>
      have bounded := position_bound child
      rw [cap_succ] at bounded
      have lower : ¬capacity h ≤ child.position / 2 := by omega
      rw [upperCount, Tip.position, upperBits, ite_eq_right lower]
      exact ih child
    | right sibling child =>
      have hp : (capacity (h + 1) + child.position) / 2 = capacity h + child.position / 2 := by
        rw [cap_succ]; omega
      simp [upperCount, Tip.position, upperBits, hp, ih child]

/-- In the SDK's `past_ommer_count`, exactly the set position bits request
past siblings. This is the upper-vector portion of that popcount. -/
theorem upperCount_popcount (tip : Tip Node (h + 1)) :
    upperCount tip = (List.range h).countP (fun i => tip.position.testBit (i + 1)) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases tip with
    | left child =>
      have high := Nat.testBit_lt_two_pow (position_bound child)
      simp only [upperCount, Tip.position, List.range_succ, List.countP_append,
        List.countP_singleton, high, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih child
    | right sibling child =>
      have high : (capacity (h + 1) + child.position).testBit (h + 1) = true := by
        have childBound := position_bound child
        change child.position < 2 ^ (h + 1) at childBound
        rw [capacity, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow childBound]
        rfl
      have low : (List.range h).countP (fun i => (capacity (h + 1) + child.position).testBit (i + 1)) =
          (List.range h).countP (fun i => child.position.testBit (i + 1)) := by
        apply List.countP_congr
        intro i mem
        have hi := List.mem_range.mp mem
        rw [capacity, Nat.testBit_two_pow_add_gt (by omega : i + 1 < h + 1)]
      simp only [upperCount, Tip.position, List.range_succ, List.countP_append,
        List.countP_singleton, high, ite_true, low, ih child]

/-- The node's canonical little-endian bytes carry exactly the existing
`Hash32` identity, not its reversed display spelling. -/
theorem nodeBytes_hash32 {node : Node} {cursor next : Cursor} :
    NodeBytes node cursor next ↔ Encoding.Words.Hash32WireSpec cursor (encodeBase node) next := by
  constructor
  · intro spec
    exact ⟨node.val, spec, rfl⟩
  · intro spec
    rcases Encoding.Words.Hash32WireSpec.raw_eq_toNat spec with ⟨raw, wire, value⟩
    have canonical : (encodeBase node).toNat = node.val := encodeBase_value node
    rw [canonical] at value
    change LESpec 32 cursor node.val next
    rw [value]
    exact wire

private theorem upperCount_bound (tip : Tip Node (h + 1)) : upperCount tip ≤ h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    cases tip with
    | left child => exact Nat.le_succ_of_le (ih child)
    | right sibling child => exact Nat.succ_le_succ (ih child)

/-- The decoded count is bounded through capacity, rather than one below it. -/
theorem count_bound (frontier : Frontier Node depth) : frontier.count ≤ capacity depth := by
  cases frontier with
  | none => exact Nat.zero_le _
  | some tip => exact position_bound tip

private theorem bind_ok {α β : Type} {x : Except Error α} {k : α → Except Error β} {v : β} :
    (x >>= k) = .ok v ↔ ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x <;> simp

private theorem readNat_iff {width value : Nat} {cursor next : Cursor} :
    readNat width cursor = .ok (value, next) ↔ LESpec width cursor value next := by
  rw [← readLE_iff]
  unfold readNat
  cases readLE width cursor <;> simp [Except.mapError]

private theorem readNode_iff {node : Node} {cursor next : Cursor} :
    readNode cursor = .ok (node, next) ↔ NodeBytes node cursor next := by
  unfold readNode
  rw [bind_ok]
  constructor
  · rintro ⟨⟨value, after⟩, raw, checked⟩
    dsimp at checked
    split at checked
    · obtain ⟨sameNode, sameCursor⟩ : (⟨value, by assumption⟩ : Node) = node ∧ after = next := by
        simpa using checked
      rw [← sameNode, ← sameCursor]
      exact readNat_iff.mp raw
    · contradiction
  · intro spec
    exact ⟨(node.val, next), readNat_iff.mpr spec, by simp [node.isLt]⟩

private theorem readBottom_iff {position : Nat} {cursor next : Cursor} {base : Bottom} :
    readBottom position cursor = .ok (base, next) ↔
      base.parity = position % 2 ∧ BottomBytes base cursor next := by
  unfold readBottom
  simp only [bind_ok, Prod.exists, readNode_iff, readNat_iff]
  constructor
  · rintro ⟨left, afterLeft, leftSpec, tag, afterTag, flag, checked⟩
    by_cases zero : tag = 0
    · subst tag
      by_cases even : position % 2 = 0
      · have result : Bottom.even left = base ∧ afterTag = next := by
          simpa [even] using checked
        rcases result with ⟨rfl, rfl⟩
        exact ⟨even.symm, afterLeft, leftSpec, flag⟩
      · simp [even] at checked
    · by_cases one : tag = 1
      · subst tag
        by_cases odd : position % 2 = 1
        · obtain ⟨right, afterRight, rightSpec, result⟩ :
              ∃ right afterRight, NodeBytes right afterTag afterRight ∧
                Bottom.odd left right = base ∧ afterRight = next := by
            simpa [odd, bind_ok, Prod.exists, readNode_iff] using checked
          rcases result with ⟨rfl, rfl⟩
          exact ⟨odd.symm, afterLeft, afterTag, leftSpec, flag, rightSpec⟩
        · simp [odd] at checked
      · simp [zero, one] at checked
  · rintro ⟨parity, wire⟩
    cases base with
    | even leaf =>
      rcases wire with ⟨afterLeaf, leafSpec, flag⟩
      exact ⟨leaf, afterLeaf, leafSpec, 0, next, flag, by simp [← parity, Bottom.parity]⟩
    | odd left right =>
      rcases wire with ⟨afterLeft, afterTag, leftSpec, flag, rightSpec⟩
      exact ⟨left, afterLeft, leftSpec, 1, afterTag, flag, by
        simp [← parity, Bottom.parity, readNode_iff.mpr rightSpec]⟩

private theorem readUpper_iff {h pos : Nat} {base : Bottom} {cursor next : Cursor}
    {tip : Tip Node (h + 1)} (bounded : pos < capacity h) :
    readUpper base.tip h pos cursor = .ok (tip, next) ↔
      bottom tip = base ∧ tip.position = 2 * pos + base.parity ∧ UpperBytes tip cursor next := by
  induction h generalizing pos cursor next with
  | zero =>
    have hp : pos = 0 := by change pos < 1 at bounded; omega
    subst pos
    cases tip with
    | left child => cases child; cases base <;> simp [readUpper, bottom, Bottom.tip,
        Bottom.parity, Tip.position, UpperBytes, eq_comm]
    | right sibling child => cases child; cases base <;> simp [readUpper, bottom, Bottom.tip,
        Bottom.parity, Tip.position, UpperBytes, capacity, eq_comm]
  | succ h ih =>
    rw [cap_succ] at bounded
    cases tip with
    | left child =>
      have childBound := position_bound child
      rw [cap_succ] at childBound
      by_cases higher : capacity h ≤ pos
      · simp only [readUpper, ite_eq_left higher, bind_ok, Prod.exists, bottom, Tip.position, UpperBytes]
        constructor
        · rintro ⟨_, _, _, _, _, _, impossible⟩
          cases impossible
        · intro wrong
          have := wrong.2.1
          omega
      · simp only [readUpper, ite_eq_right higher, bind_ok, Prod.exists, bottom, Tip.position, UpperBytes]
        constructor
        · rintro ⟨tip, after, read, equal⟩
          cases equal
          exact (ih (by omega)).mp read
        · intro spec
          exact ⟨child, next, (ih (by omega)).mpr spec, rfl⟩
    | right sibling child =>
      by_cases higher : capacity h ≤ pos
      · have lowBound : pos - capacity h < capacity h := by omega
        simp only [readUpper, ite_eq_left higher, bind_ok, Prod.exists, bottom, Tip.position, UpperBytes]
        rw [cap_succ]
        constructor
        · rintro ⟨tip, afterChild, readChild, node, afterNode, readSibling, equal⟩
          cases equal
          rcases (ih lowBound).mp readChild with ⟨baseEq, position, childSpec⟩
          exact ⟨baseEq, by omega, afterChild, childSpec, readNode_iff.mp readSibling⟩
        · rintro ⟨baseEq, position, afterChild, childSpec, siblingSpec⟩
          exact ⟨child, afterChild, (ih lowBound).mpr ⟨baseEq, by omega, childSpec⟩,
            sibling, next, readNode_iff.mpr siblingSpec, rfl⟩
      · simp only [readUpper, ite_eq_right higher, bind_ok, Prod.exists, bottom, Tip.position, UpperBytes]
        rw [cap_succ]
        have := parity_bound base
        constructor
        · rintro ⟨_, _, _, impossible⟩
          cases impossible
        · intro wrong
          have := wrong.2.1
          omega

private def OccupiedBytes (tip : Tip Node (h + 1)) (cursor next : Cursor) : Prop :=
  ∃ afterPos afterBottom afterCount,
    LESpec 8 cursor tip.position afterPos ∧
    BottomBytes (bottom tip) afterPos afterBottom ∧
    LESpec 1 afterBottom (upperCount tip) afterCount ∧ UpperBytes tip afterCount next

private theorem readOccupied_iff {tip : Tip Node (h + 1)} {cursor next : Cursor} (height : h ≤ 252) :
    readOccupied h cursor = .ok (tip, next) ↔ OccupiedBytes tip cursor next := by
  unfold readOccupied
  simp only [bind_ok, Prod.exists, readNat_iff]
  constructor
  · rintro ⟨pos, afterPos, posSpec, parsed⟩
    have bound : pos < capacity (h + 1) := by
      by_cases beyond : capacity (h + 1) ≤ pos
      · simp [beyond] at parsed
      · exact Nat.lt_of_not_ge beyond
    rw [ite_eq_right (Nat.not_le.mpr bound)] at parsed
    simp only [bind_ok, Prod.exists, readNat_iff, readBottom_iff] at parsed
    rcases parsed with ⟨base, afterBottom, ⟨parity, bottomSpec⟩, count, afterCount, countSpec, parsed⟩
    have small : ¬253 ≤ count := by
      intro big
      simp [big] at parsed
    have correct : count = upperBits h (pos / 2) := by
      by_cases same : count = upperBits h (pos / 2)
      · exact same
      · simp [small, same] at parsed
    have posUpper : pos / 2 < capacity h := by
      rw [cap_succ] at bound
      omega
    rw [ite_eq_right small, ite_eq_right (not_not_intro correct)] at parsed
    rcases (readUpper_iff (tip := tip) posUpper).mp parsed with ⟨baseEq, tipPos, upperSpec⟩
    have posEq : tip.position = pos := by omega
    rw [← posEq, ← upperCount_bits tip] at correct
    exact ⟨afterPos, afterBottom, afterCount, posEq.symm ▸ posSpec, baseEq.symm ▸ bottomSpec,
      correct ▸ countSpec, upperSpec⟩
  · rintro ⟨afterPos, afterBottom, afterCount, posSpec, bottomSpec, countSpec, upperSpec⟩
    have posBound := position_bound tip
    have posUpper : tip.position / 2 < capacity h := by
      rw [cap_succ] at posBound
      omega
    have countBound := upperCount_bound tip
    have small : ¬253 ≤ upperCount tip := by
      omega
    have bottomRead := readBottom_iff.mpr ⟨bottom_parity tip, bottomSpec⟩
    have geometry : tip.position = 2 * (tip.position / 2) + (bottom tip).parity := by
      rw [bottom_parity tip]
      omega
    have upperRead := (readUpper_iff (tip := tip) posUpper).mpr ⟨rfl, geometry, upperSpec⟩
    refine ⟨tip.position, afterPos, posSpec, ?_⟩
    rw [ite_eq_right (Nat.not_le.mpr posBound), bind_ok]
    refine ⟨(bottom tip, afterBottom), bottomRead, ?_⟩
    rw [bind_ok]
    refine ⟨(upperCount tip, afterCount), readNat_iff.mpr countSpec, ?_⟩
    simpa [small, ← upperCount_bits tip] using upperRead

private def FrontierBytes : Frontier Node depth → Cursor → Cursor → Prop
  | none, cursor, next => LESpec 1 cursor 0 next
  | some tip, cursor, next => ∃ afterTag, LESpec 1 cursor 1 afterTag ∧
      OccupiedBytes tip afterTag next

private theorem readFrontier_iff {frontier : Frontier Node depth} {cursor next : Cursor} :
    readFrontier cursor = .ok (frontier, next) ↔ FrontierBytes frontier cursor next := by
  unfold readFrontier
  simp only [bind_ok, Prod.exists, readNat_iff]
  constructor
  · rintro ⟨tag, afterTag, tagSpec, readBody⟩
    by_cases zero : tag = 0
    · subst tag
      have eq : none = frontier ∧ afterTag = next := by simpa using readBody
      rcases eq with ⟨rfl, rfl⟩
      exact tagSpec
    · by_cases one : tag = 1
      · subst tag
        rw [ite_eq_right (by decide : ¬(1 : Nat) = 0), ite_eq_left (rfl : (1 : Nat) = 1), bind_ok] at readBody
        rcases readBody with ⟨⟨tip, after⟩, parsed, same⟩
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at same
        rcases same with ⟨rfl, rfl⟩
        exact ⟨afterTag, tagSpec, (readOccupied_iff (h := depth - 1) (by decide)).mp parsed⟩
      · simp [zero, one] at readBody
  · intro specified
    cases frontier with
    | none => exact ⟨0, next, specified, by simp⟩
    | some tip =>
      rcases specified with ⟨afterTag, flag, spec⟩
      have parsed := (readOccupied_iff (h := depth - 1) (by decide)).mpr spec
      exact ⟨1, afterTag, flag, by simp [parsed]⟩

private theorem format_iff {frontier : Frontier Node depth} {bytes : ByteArray} :
    Format bytes frontier ↔ FrontierBytes frontier (start bytes) (finish bytes) := by
  constructor
  · intro format
    cases format with
    | empty tag => exact tag
    | occupied tag pos base count upper => exact ⟨_, tag, _, _, _, pos, base, count, upper⟩
  · intro spec
    cases frontier with
    | none => exact .empty spec
    | some tip =>
      rcases spec with ⟨_, tag, _, _, _, pos, base, count, upper⟩
      exact .occupied tag pos base count upper

private theorem bottom_consumes {base : Bottom} {cursor next : Cursor}
    (spec : BottomBytes base cursor next) : cursor.Consumes next (33 + 32 * base.parity) := by
  cases base with
  | even leaf =>
    rcases spec with ⟨_, leafSpec, flag⟩
    exact leafSpec.1.trans flag.1
  | odd left right =>
    rcases spec with ⟨_, _, leftSpec, flag, rightSpec⟩
    exact (leftSpec.1.trans flag.1).trans rightSpec.1

private theorem upper_consumes {tip : Tip Node (h + 1)} {cursor next : Cursor}
    (valid : cursor.Valid) (spec : UpperBytes tip cursor next) :
    cursor.Consumes next (32 * upperCount tip) := by
  induction h generalizing next with
  | zero =>
    change cursor = next at spec
    subst next
    exact Cursor.Consumes.refl valid
  | succ h ih =>
    cases tip with
    | left child => exact ih spec
    | right sibling child =>
      rcases spec with ⟨after, prev, node⟩
      simpa [upperCount, Nat.mul_add] using (ih prev).trans node.1

private def encodedSize : Frontier Node depth → Nat
  | none => 1
  | some tip => 43 + 32 * (bottom tip).parity + 32 * upperCount tip

private theorem frontier_consumes {frontier : Frontier Node depth} {cursor next : Cursor}
    (spec : FrontierBytes frontier cursor next) : cursor.Consumes next (encodedSize frontier) := by
  cases frontier with
  | none => exact spec.1
  | some tip =>
    rcases spec with ⟨_, tag, _, _, _, pos, base, count, upper⟩
    have exactWidth := (((tag.1.trans pos.1).trans (bottom_consumes base)).trans count.1).trans
      (upper_consumes count.1.valid upper)
    have widths : 1 + 8 + (33 + 32 * (bottom tip).parity) + 1 + 32 * upperCount tip =
        encodedSize (some tip) := by
      change _ = 43 + 32 * (bottom tip).parity + 32 * upperCount tip
      omega
    exact widths ▸ exactWidth

/-- Every specified nonempty encoding has a 43-byte minimum and 32 more
bytes per occupied position bit (including the separated level-zero sibling). -/
theorem format_size_occupied {bytes : ByteArray} {tip : Tip Node depth}
    (spec : Format bytes (some tip)) :
    bytes.size = 43 + 32 * (tip.position % 2 + upperBits (depth - 1) (tip.position / 2)) := by
  have size := (frontier_consumes (format_iff.mp spec)).position_eq
  change bytes.size = 0 + (43 + 32 * (bottom tip).parity + 32 * upperCount tip) at size
  simp only [depth, Nat.reduceSub] at *
  rw [bottom_parity (h := 31) tip, upperCount_bits (h := 31) tip] at size
  rw [Nat.mul_add]
  omega

/-- An exact encoding is nonempty and fits the fixed byte budget. -/
theorem format_size {bytes : ByteArray} {frontier : Frontier Node depth}
    (spec : Format bytes frontier) : 0 < bytes.size ∧ bytes.size ≤ maxBytes := by
  cases frontier with
  | none =>
    have size : bytes.size = 1 := (frontier_consumes (format_iff.mp spec)).position_eq
    simp [size, maxBytes, depth]
  | some tip =>
    have size : bytes.size = 43 + 32 * (bottom tip).parity + 32 * upperCount tip := by
      simpa only [finish, start, encodedSize, Nat.zero_add] using
        (frontier_consumes (format_iff.mp spec)).position_eq
    have upper := upperCount_bound tip
    have parity := parity_bound (bottom tip)
    change upperCount tip ≤ 31 at upper
    rw [size]
    unfold maxBytes depth
    omega

/-- Exact acceptance is equivalent to the independent operational-format
relation, including the bounded geometry and canonical field values. -/
theorem decode_iff {bytes : ByteArray} {frontier : Frontier Node depth} :
    decode bytes = .ok frontier ↔ Format bytes frontier := by
  constructor
  · intro result
    unfold decode at result
    split at result
    · contradiction
    split at result
    · contradiction
    rw [bind_ok] at result
    obtain ⟨⟨value, next⟩, parsed, finishRead⟩ := result
    have spec := readFrontier_iff.mp parsed
    have consumed := frontier_consumes spec
    by_cases exactSize : next.position = bytes.size
    · have valueEq : value = frontier := by simpa [exactSize] using finishRead
      have exactEnd : next = finish bytes := by
        have sameBytes : next.bytes = bytes := consumed.bytes_eq
        have sameLimit : next.limit = bytes.size := consumed.limit_eq
        cases next
        simp_all [finish]
      rw [valueEq, exactEnd] at spec
      exact format_iff.mpr spec
    · simp [exactSize] at finishRead
  · intro specified
    have size := format_size specified
    have parsed := readFrontier_iff.mpr (format_iff.mp specified)
    simp [decode, Nat.ne_of_gt size.1, Nat.not_lt_of_ge size.2, parsed, finish]

/-- Readback of the occupied position yields one more leaf, including at the
maximum encoded position `0xffffffff`. -/
theorem decode_count_readback {bytes : ByteArray} {tip : Tip Node depth}
    (decoded : decode bytes = .ok (some tip)) :
    Frontier.count (some tip) = littleEndianValue bytes 1 8 + 1 := by
  cases decode_iff.mp decoded with
  | occupied tag pos _ _ _ =>
    have offset := tag.1.position_eq
    have same := tag.1.bytes_eq
    change _ = 1 at offset
    change _ = bytes at same
    change tip.position + 1 = _
    rw [pos.2, offset, same]

private def Writes (emit : ByteArray → ByteArray) (rel : Cursor → Cursor → Prop) : Prop :=
  ∀ out suffix,
    let bytes := emit out ++ suffix
    rel ⟨bytes, out.size, bytes.size⟩ ⟨bytes, (emit out).size, bytes.size⟩

private theorem writesLE {width value : Nat} (bound : value < 256 ^ width) :
    Writes (fun out => appendLE out width value) (fun cursor next => LESpec width cursor value next) := by
  intro out suffix
  simpa only [ByteArray.size_append, appendLE_size] using appendLE_spec_with_suffix out width value suffix bound

private theorem writesNode (node : Node) :
    Writes (fun out => appendLE out 32 node.val) (NodeBytes node) :=
  writesLE (Nat.lt_trans node.isLt (by decide : pallasQ < 256 ^ 32))

private theorem writesThen {f g : ByteArray → ByteArray} {P Q : Cursor → Cursor → Prop}
    (first : Writes f P) (second : Writes g Q)
    (preserves : ∀ out, g out = out ++ g ByteArray.empty) :
    Writes (fun out => g (f out)) (fun cursor next => ∃ mid, P cursor mid ∧ Q mid next) := by
  intro out suffix
  let bytes := g (f out) ++ suffix
  refine ⟨⟨bytes, (f out).size, bytes.size⟩, ?_, second (f out) suffix⟩
  have eq : bytes = f out ++ (g ByteArray.empty ++ suffix) := by
    simp only [bytes, preserves (f out), ByteArray.append_assoc]
  change P ⟨bytes, out.size, bytes.size⟩ ⟨bytes, (f out).size, bytes.size⟩
  rw [eq]
  exact first out _

private theorem preservesThen {f g : ByteArray → ByteArray}
    (first : ∀ out, f out = out ++ f ByteArray.empty)
    (second : ∀ out, g out = out ++ g ByteArray.empty) (out : ByteArray) :
    g (f out) = out ++ g (f ByteArray.empty) := by
  rw [second (f out), second (f ByteArray.empty), first out, ByteArray.append_assoc]

private theorem appendBottom_prefix (base : Bottom) (out : ByteArray) :
    appendBottom out base = out ++ appendBottom ByteArray.empty base := by
  cases base with
  | even leaf =>
    exact preservesThen (fun out => appendLE_prefix out 32 leaf.val)
      (fun out => appendLE_prefix out 1 0) out
  | odd left right =>
    exact preservesThen
      (preservesThen (fun out => appendLE_prefix out 32 left.val) (fun out => appendLE_prefix out 1 1))
      (fun out => appendLE_prefix out 32 right.val) out

private theorem appendUpper_prefix (tip : Tip Node (h + 1)) (out : ByteArray) :
    appendUpper out tip = out ++ appendUpper ByteArray.empty tip := by
  induction h generalizing out with
  | zero => simp [appendUpper]
  | succ h ih =>
    cases tip with
    | left child => exact ih child out
    | right sibling child =>
      exact preservesThen (f := fun out => appendUpper out child)
        (g := fun out => appendLE out 32 sibling.val) (ih child) (fun out => appendLE_prefix out 32 sibling.val) out

private theorem writesBottom (base : Bottom) : Writes (fun out => appendBottom out base) (BottomBytes base) := by
  have zero : 0 < 256 ^ 1 := by decide
  have one : 1 < 256 ^ 1 := by decide
  cases base with
  | even leaf =>
    exact writesThen (f := fun out => appendLE out 32 leaf.val)
      (g := fun out => appendLE out 1 0) (writesNode leaf) (writesLE zero) (fun out => appendLE_prefix out 1 0)
  | odd left right =>
    intro out suffix
    have leftTag := writesThen (f := fun out => appendLE out 32 left.val)
      (g := fun out => appendLE out 1 1) (writesNode left) (writesLE one) (fun out => appendLE_prefix out 1 1)
    rcases (writesThen (f := fun out => appendLE (appendLE out 32 left.val) 1 1)
        (g := fun out => appendLE out 32 right.val) leftTag (writesNode right)
        (fun out => appendLE_prefix out 32 right.val)) out suffix
      with ⟨afterTag, ⟨afterLeft, leftSpec, flag⟩, rightSpec⟩
    exact ⟨afterLeft, afterTag, leftSpec, flag, rightSpec⟩

private theorem writesUpper (tip : Tip Node (h + 1)) :
    Writes (fun out => appendUpper out tip) (UpperBytes tip) := by
  induction h with
  | zero => intro out suffix; rfl
  | succ h ih =>
    cases tip with
    | left child => exact ih child
    | right sibling child =>
      exact writesThen (f := fun out => appendUpper out child) (g := fun out => appendLE out 32 sibling.val)
        (ih child) (writesNode sibling) (fun out => appendLE_prefix out 32 sibling.val)

/-- Every depth-indexed frontier has the independent exact byte format. -/
theorem encode_format (frontier : Frontier Node depth) : Format (encode frontier) frontier := by
  have zero : 0 < 256 ^ 1 := by decide
  have one : 1 < 256 ^ 1 := by decide
  apply format_iff.mpr
  cases frontier with
  | none =>
    simpa [start, finish, encode, FrontierBytes] using writesLE zero ByteArray.empty ByteArray.empty
  | some tip =>
    have posBound := position_bound tip
    have pos : tip.position < 256 ^ 8 := Nat.lt_trans posBound (by decide : capacity depth < 256 ^ 8)
    have ommers := upperCount_bound (h := depth - 1) tip
    have count : upperCount tip < 256 ^ 1 := by
      change upperCount tip ≤ 31 at ommers
      omega
    let tagPosOut := fun out => appendLE (appendLE out 1 1) 8 tip.position
    have tagPos := writesThen (f := fun out => appendLE out 1 1) (g := fun out => appendLE out 8 tip.position)
      (writesLE one) (writesLE pos) (fun out => appendLE_prefix out 8 tip.position)
    let bodyOut := fun out => appendBottom (tagPosOut out) (bottom tip)
    have bottomFields := writesThen (f := tagPosOut) (g := fun out => appendBottom out (bottom tip))
      tagPos (writesBottom (bottom tip)) (appendBottom_prefix (bottom tip))
    have headed := writesThen (f := bodyOut) (g := fun out => appendLE out 1 (upperCount tip))
      bottomFields (writesLE count) (fun out => appendLE_prefix out 1 (upperCount tip))
    have law := writesThen (f := fun out => appendLE (bodyOut out) 1 (upperCount tip))
      (g := fun out => appendUpper out tip) headed (writesUpper tip) (appendUpper_prefix tip)
    have written := law ByteArray.empty ByteArray.empty
    simp only [ByteArray.append_empty, ByteArray.size_empty] at written
    rcases written with ⟨afterCount, ⟨afterBottom, ⟨afterPos, ⟨afterTag, tag, posSpec⟩, base⟩,
      countSpec⟩, upper⟩
    exact ⟨afterTag, tag, afterPos, afterBottom, afterCount, posSpec, base, countSpec, upper⟩

private theorem replayLE {first cursor next : Cursor} {out : ByteArray} {width value : Nat}
    (replay : AppendReplay first cursor out) (spec : LESpec width cursor value next) :
    AppendReplay first next (appendLE out width value) :=
  replay.fixed spec.1 (appendLE_prefix out width value) (appendLE_extract_of_spec spec)

private theorem replayBottom {first cursor next : Cursor} {out : ByteArray} {base : Bottom}
    (replay : AppendReplay first cursor out) (spec : BottomBytes base cursor next) :
    AppendReplay first next (appendBottom out base) := by
  cases base with
  | even leaf =>
    rcases spec with ⟨_, node, tag⟩
    exact replayLE (replayLE replay node) tag
  | odd left right =>
    rcases spec with ⟨_, _, leftSpec, tag, rightSpec⟩
    exact replayLE (replayLE (replayLE replay leftSpec) tag) rightSpec

private theorem replayUpper {first cursor next : Cursor} {out : ByteArray} {tip : Tip Node (h + 1)}
    (replay : AppendReplay first cursor out) (spec : UpperBytes tip cursor next) :
    AppendReplay first next (appendUpper out tip) := by
  induction h generalizing next with
  | zero => cases spec; exact replay
  | succ h ih =>
    cases tip with
    | left child => exact ih spec
    | right sibling child =>
      rcases spec with ⟨_, child, node⟩
      exact replayLE (ih child) node

/-- The writer reconstructs the exact source bytes, not just an equivalent
tree or the same count. -/
theorem encode_of_format {bytes : ByteArray} {frontier : Frontier Node depth}
    (spec : Format bytes frontier) : encode frontier = bytes := by
  have first := AppendReplay.initial (start bytes)
  cases spec with
  | empty tag => simpa [start, finish, encode] using (replayLE first tag).original
  | occupied tag pos base count upper =>
    have replay := replayUpper (replayLE (replayBottom (replayLE (replayLE first tag) pos) base) count) upper
    have emptyCapacity (n : Nat) : ByteArray.emptyWithCapacity n = ByteArray.empty := rfl
    simpa [start, finish, encode, emptyCapacity] using replay.original

theorem decode_encode (frontier : Frontier Node depth) : decode (encode frontier) = .ok frontier :=
  decode_iff.mpr (encode_format frontier)

@[simp] theorem encode_empty : encode none = Historical.emptyFrontier := rfl

@[simp] theorem decode_empty : decode Historical.emptyFrontier = .ok none := decode_encode none

theorem encode_of_decode {bytes : ByteArray} {frontier : Frontier Node depth}
    (decoded : decode bytes = .ok frontier) : encode frontier = bytes :=
  encode_of_format (decode_iff.mp decoded)

theorem encode_size (frontier : Frontier Node depth) : 0 < (encode frontier).size ∧
    (encode frontier).size ≤ maxBytes :=
  format_size (encode_format frontier)

/-- Exact decoding preserves the complete indexed frontier, hence preserves
any witnessed source representation and not merely the cached root. -/
theorem decode_encode_represents (merge : Nat → Node → Node → Node) (unfilled : Node)
    (frontier : Frontier Node depth) (leaves : List Node) :
    (∃ decoded, decode (encode frontier) = .ok decoded ∧ Represents merge unfilled decoded leaves) ↔
      Represents merge unfilled frontier leaves := by
  simp [decode_encode]

end Zcash.Pools.Orchard.NoteTree.Codec
