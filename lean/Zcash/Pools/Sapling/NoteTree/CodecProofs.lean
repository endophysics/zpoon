module

public import Zcash.Pools.Sapling.NoteTree.Codec
public import Zcash.Pools.Orchard.NoteTree.Proofs
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sapling.Statement.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree.Codec

open Zcash.Encoding.Fields
open Zcash.Pools.Orchard.NoteTree (Tip Frontier capacity)
open Zcash.Pools.Sapling.Statement (jubjubQ encodeBase encodeBase_value)

attribute [local simp] pure throw MonadExceptOf.throw Except.pure

private theorem runOk (value : α) (next : α → Except Error β) :
    (Except.ok value >>= next) = next value := rfl
private theorem runError (error : Error) (next : α → Except Error β) :
    (Except.error error >>= next) = Except.error error := rfl
attribute [local simp] runOk runError

private theorem bind_ok {α β : Type} {x : Except Error α} {k : α → Except Error β} {v : β} :
    (x >>= k) = .ok v ↔ ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x <;> simp

private theorem readNat_iff {width value : Nat} {cursor next : Cursor} :
    readNat width cursor = .ok (value, next) ↔ LESpec width cursor value next := by
  rw [← readLE_iff]
  unfold readNat
  cases readLE width cursor <;> simp [Except.mapError]

/-- Canonical nodes use little-endian wire bytes, not display-order hex. -/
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

private theorem readOption_iff {value : Option Node} {cursor next : Cursor} :
    readOption cursor = .ok (value, next) ↔ OptionBytes value cursor next := by
  unfold readOption
  simp only [bind_ok, Prod.exists, readNat_iff]
  constructor
  · rintro ⟨tag, after, tagSpec, rest⟩
    by_cases zero : tag = 0
    · subst tag
      have eq : none = value ∧ after = next := by simpa using rest
      rcases eq with ⟨rfl, rfl⟩
      exact .absent tagSpec
    · by_cases one : tag = 1
      · subst tag
        simp only [show ¬(1 : Nat) = 0 by decide, ite_false, ite_true,
          bind_ok, Prod.exists, readNat_iff] at rest
        rcases rest with ⟨raw, afterNode, nodeSpec, checked⟩
        by_cases bound : raw < jubjubQ
        · have eq : some (⟨raw, bound⟩ : Node) = value ∧ afterNode = next := by
            simpa [bound] using checked
          rcases eq with ⟨rfl, rfl⟩
          exact .present tagSpec nodeSpec
        · simp [bound] at checked
      · simp [zero, one] at rest
  · intro spec
    cases spec with
    | absent tag => exact ⟨0, next, tag, by simp⟩
    | @present cursor afterTag node next tag bytes =>
      refine ⟨1, afterTag, tag, ?_⟩
      simp only [show ¬(1 : Nat) = 0 by decide, ite_false, ite_true, bind_ok,
        Prod.exists, readNat_iff]
      exact ⟨node.val, next, bytes, by simp [node.isLt]⟩

private theorem readSlots_iff {count : Nat} {parents : List (Option Node)} {cursor next : Cursor} :
    readSlots count cursor = .ok (parents, next) ↔
      parents.length = count ∧ SlotsBytes parents cursor next := by
  induction count generalizing parents cursor next with
  | zero =>
    cases parents with
    | nil =>
      simp only [readSlots, Except.ok.injEq, Prod.mk.injEq, true_and, List.length_nil]
      constructor
      · intro same; subst next; exact .nil
      · intro spec; cases spec; rfl
    | cons hd tl => simp [readSlots]
  | succ count ih =>
    cases parents with
    | nil => simp [readSlots, bind_ok, ih]
    | cons hd tl =>
      simp only [readSlots, bind_ok, Prod.exists, readOption_iff, ih]
      constructor
      · rintro ⟨slot, after, option, rest, finish, ⟨length, slots⟩, eq⟩
        have same : slot = hd ∧ rest = tl ∧ finish = next := by simpa [and_assoc] using eq
        rcases same with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [length], .cons option slots⟩
      · rintro ⟨length, slots⟩
        cases slots with
        | cons option rest =>
          exact ⟨hd, _, option, tl, next, ⟨by simpa using length, rest⟩, rfl⟩

private theorem cap_succ (h : Nat) : capacity (h + 1) = 2 * capacity h := by
  simp [capacity, Nat.pow_succ, Nat.mul_comm]


/-- The right leaf is present exactly at odd rightmost positions. -/
theorem bottom_parity (tip : Tip Node (h + 1)) :
    (match bottom tip with | .even _ => 0 | .odd _ _ => 1) = tip.position % 2 := by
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
      rw [Nat.add_mod]
      simp

theorem slots_length (tip : Tip Node (h + 1)) : (slots tip).length = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases tip with
    | left child => simp [slots, ih child]
    | right sibling child => simp [slots, ih child]

/-- Parent slot `i` is present exactly when rightmost position bit `i+1`
is set. Its stored value is the completed left sibling at that level. -/
theorem slots_position (tip : Tip Node (h + 1)) (i : Nat) (bound : i < h) :
    ((slots tip)[i]?).join.isSome = tip.position.testBit (i + 1) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    cases tip with
    | left child =>
      by_cases low : i < h
      · rw [slots, List.getElem?_append_left (by simpa [slots_length] using low)]
        simpa [Tip.position] using ih child i low
      · have idx : i = h := by omega
        subst i
        have high := Nat.testBit_lt_two_pow child.position_lt
        simp [slots, slots_length, Tip.position, high]
    | right sibling child =>
      by_cases low : i < h
      · rw [slots, List.getElem?_append_left (by simpa [slots_length] using low)]
        rw [Tip.position, capacity, Nat.testBit_two_pow_add_gt (by omega : i + 1 < h + 1)]
        exact ih child i low
      · have idx : i = h := by omega
        subst i
        have high : (capacity (h + 1) + child.position).testBit (h + 1) = true := by
          have childBound := child.position_lt
          change child.position < 2 ^ (h + 1) at childBound
          rw [capacity, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow childBound]
          rfl
        simp [slots, slots_length, Tip.position, high]

/-- A shortest writer representation never exceeds the available levels. -/
theorem shortestSlots_length (tip : Tip Node (h + 1)) : (shortestSlots tip).length ≤ h := by
  simp only [shortestSlots, List.length_reverse]
  exact Nat.le_trans (List.dropWhile_suffix Option.isNone).sublist.length_le
    (by simpa using Nat.le_of_eq (slots_length tip))

/-- If the shortest parent vector is nonempty its last slot is present;
therefore removing any further slot loses a represented position bit. -/
theorem shortestSlots_last (tip : Tip Node (h + 1)) :
    (shortestSlots tip).getLast? = none ∨
      ∃ node, (shortestSlots tip).getLast? = some (some node) := by
  have prop := List.head?_dropWhile_not Option.isNone (slots tip).reverse
  cases hs : ((slots tip).reverse.dropWhile Option.isNone).head? with
  | none => left; simp [shortestSlots, List.getLast?_reverse, hs]
  | some value =>
    cases value with
    | none => simp [hs] at prop
    | some node =>
      right
      exact ⟨node, by simp [shortestSlots, List.getLast?_reverse, hs]⟩

private theorem assemble_append (base : Tip Node 1) (xs ys : List (Option Node))
    (h : Nat) (bound : h ≤ xs.length) :
    assemble base (xs ++ ys) h = assemble base xs h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [assemble, List.getElem?_append_left (by omega : h < xs.length),
      ih (by omega)]

private theorem assemble_append_none (base : Tip Node 1) (xs : List (Option Node)) (h : Nat) :
    assemble base (xs ++ [none]) h = assemble base xs h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [assemble, ih]
    by_cases bound : h < xs.length
    · rw [List.getElem?_append_left bound]
    · have large : xs.length ≤ h := Nat.le_of_not_gt bound
      rw [List.getElem?_eq_none large, List.getElem?_append_right large]
      by_cases atEnd : h = xs.length
      · simp [atEnd]
      · have : ([none] : List (Option Node))[h - xs.length]? = none := by
          apply List.getElem?_eq_none
          simp
          omega
        simp [this]

private theorem assemble_trim (base : Tip Node 1) (xs : List (Option Node)) (h : Nat) :
    assemble base ((xs.dropWhile Option.isNone).reverse) h = assemble base xs.reverse h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simpa [List.dropWhile, List.reverse_cons, assemble_append_none] using ih
    | some node => rfl

/-- All 31 parent bits, including the omitted absent suffix, reconstruct the
same depth-indexed rightmost path. -/
theorem assemble_shortest (tip : Tip Node (h + 1)) :
    assemble (bottom tip).tip (shortestSlots tip) h = tip := by
  have full : ∀ (tip : Tip Node (h + 1)), assemble (bottom tip).tip (slots tip) h = tip := by
    induction h with
    | zero =>
      intro tip
      cases tip with
      | left child => cases child; rfl
      | right sibling child => cases child; rfl
    | succ h ih =>
      intro tip
      cases tip with
      | left child =>
        simp only [slots, bottom, assemble]
        rw [assemble_append _ _ _ _ (by simp [slots_length]), ih child child]
        simp [slots_length]
      | right sibling child =>
        simp only [slots, bottom, assemble]
        rw [assemble_append _ _ _ _ (by simp [slots_length]), ih child child]
        simp [slots_length]
  rw [shortestSlots, assemble_trim, List.reverse_reverse]
  exact full tip

private def FrontierBytes (frontier : Frontier Node depth) (cursor next : Cursor) : Prop :=
  (∃ a b, OptionBytes none cursor a ∧ OptionBytes none a b ∧
    LESpec 1 b 0 next ∧ frontier = none) ∨
  (∃ left right parents a b c, parents.length < depth ∧
    OptionBytes (some left) cursor a ∧ OptionBytes right a b ∧
    LESpec 1 b parents.length c ∧ SlotsBytes parents c next ∧
    frontier = some (assemble (match right with
      | none => Bottom.tip (.even left)
      | some node => Bottom.tip (.odd left node)) parents (depth - 1)))

private theorem readFrontier_iff {frontier : Frontier Node depth} {cursor next : Cursor} :
    readFrontier cursor = .ok (frontier, next) ↔ FrontierBytes frontier cursor next := by
  unfold readFrontier
  simp only [bind_ok, Prod.exists, readOption_iff, readNat_iff]
  constructor
  · rintro ⟨left, a, hl, right, b, hr, count, c, hc, run⟩
    by_cases bounded : count < depth
    · simp only [Nat.not_le.mpr bounded, ite_false, bind_ok, Prod.exists, readSlots_iff] at run
      rcases run with ⟨parents, after, ⟨len, hp⟩, result⟩
      cases left with
      | none =>
        cases right with
        | none =>
          by_cases zero : count = 0
          · have pnil : parents = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
            subst parents
            cases hp
            have same : none = frontier ∧ c = next := by simpa [zero] using result
            rcases same with ⟨rfl, rfl⟩
            exact Or.inl ⟨a, b, hl, hr, by simpa [zero] using hc, rfl⟩
          · simp [zero] at result
        | some node => simp at result
      | some leaf =>
        cases right with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at result
          rcases result with ⟨rfl, rfl⟩
          exact Or.inr ⟨leaf, none, parents, a, b, c, by simpa [len] using bounded,
            hl, hr, by simpa [len] using hc, hp, rfl⟩
        | some node =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at result
          rcases result with ⟨rfl, rfl⟩
          exact Or.inr ⟨leaf, some node, parents, a, b, c, by simpa [len] using bounded,
            hl, hr, by simpa [len] using hc, hp, rfl⟩
    · have big : count ≥ depth := Nat.le_of_not_gt bounded
      simp [big] at run
  · intro spec
    rcases spec with ⟨a, b, hl, hr, hc, rfl⟩ |
      ⟨left, right, parents, a, b, c, bounded, hl, hr, hc, hp, rfl⟩
    · refine ⟨none, a, hl, none, b, hr, 0, next, hc, ?_⟩
      simp [depth, readSlots]
    · refine ⟨some left, a, hl, right, b, hr, parents.length, c, hc, ?_⟩
      simp only [Nat.not_le.mpr bounded, ite_false, bind_ok, Prod.exists, readSlots_iff]
      exact ⟨parents, next, ⟨rfl, hp⟩, rfl⟩

private theorem option_consumes {value : Option Node} {cursor next : Cursor}
    (spec : OptionBytes value cursor next) : ∃ n, cursor.Consumes next n := by
  cases spec with
  | absent tag => exact ⟨1, tag.1⟩
  | present tag node => exact ⟨1 + 32, tag.1.trans node.1⟩

private theorem slots_consumes {parents : List (Option Node)} {cursor next : Cursor}
    (valid : cursor.Valid) (spec : SlotsBytes parents cursor next) :
    ∃ n, cursor.Consumes next n := by
  induction spec with
  | nil => exact ⟨0, Cursor.Consumes.refl valid⟩
  | cons option slots ih =>
    rcases option_consumes option with ⟨n, first⟩
    rcases ih first.valid with ⟨m, rest⟩
    exact ⟨n + m, first.trans rest⟩

private theorem frontier_consumes {frontier : Frontier Node depth} {cursor next : Cursor}
    (spec : FrontierBytes frontier cursor next) : ∃ n, cursor.Consumes next n := by
  rcases spec with ⟨a, b, hl, hr, hc, _⟩ |
    ⟨left, right, parents, a, b, c, _, hl, hr, hc, hp, _⟩
  · rcases option_consumes hl with ⟨n, first⟩
    rcases option_consumes hr with ⟨m, second⟩
    exact ⟨n + m + 1, (first.trans second).trans hc.1⟩
  · rcases option_consumes hl with ⟨n, first⟩
    rcases option_consumes hr with ⟨m, second⟩
    rcases slots_consumes hc.1.valid hp with ⟨k, last⟩
    exact ⟨n + m + 1 + k, ((first.trans second).trans hc.1).trans last⟩

private theorem option_replace {value : Option Node} {cursor next replacement : Cursor}
    (spec : OptionBytes value cursor next) (frame : cursor.Replacement next replacement) :
    OptionBytes value replacement { replacement with position := next.position } := by
  cases spec with
  | absent tag => exact .absent (tag.replace_source frame)
  | present tag node =>
    have ⟨first, last⟩ := frame.split tag.1.advances node.1.advances.position_le
    exact .present (tag.replace_source first) (node.replace_source last)

private theorem slots_replace {parents : List (Option Node)} {cursor next replacement : Cursor}
    (spec : SlotsBytes parents cursor next) (valid : cursor.Valid)
    (frame : cursor.Replacement next replacement) :
    SlotsBytes parents replacement { replacement with position := next.position } := by
  induction spec generalizing replacement with
  | @nil here =>
    have same : { replacement with position := here.position } = replacement := by
      have eq := frame.start_eq
      cases replacement
      simp_all
    rw [same]
    exact .nil
  | cons option rest ih =>
    obtain ⟨_, first⟩ := option_consumes option
    obtain ⟨_, last⟩ := slots_consumes first.valid rest
    have ⟨headFrame, tailFrame⟩ := frame.split first.advances last.advances.position_le
    exact .cons (option_replace option headFrame) (ih first.valid tailFrame)

private theorem frontier_replace {frontier : Frontier Node depth} {cursor next replacement : Cursor}
    (spec : FrontierBytes frontier cursor next) (frame : cursor.Replacement next replacement) :
    FrontierBytes frontier replacement { replacement with position := next.position } := by
  rcases spec with ⟨a, b, hl, hr, hc, eq⟩ |
    ⟨left, right, parents, a, b, c, bound, hl, hr, hc, hp, eq⟩
  · obtain ⟨_, first⟩ := option_consumes hl
    obtain ⟨_, second⟩ := option_consumes hr
    have middle := second.trans hc.1
    have ⟨leftFrame, tailFrame⟩ := frame.split first.advances middle.advances.position_le
    have ⟨rightFrame, countFrame⟩ := tailFrame.split second.advances hc.1.advances.position_le
    exact Or.inl ⟨_, _, option_replace hl leftFrame, option_replace hr rightFrame,
      hc.replace_source countFrame, eq⟩
  · obtain ⟨_, first⟩ := option_consumes hl
    obtain ⟨_, second⟩ := option_consumes hr
    obtain ⟨_, last⟩ := slots_consumes hc.1.valid hp
    have tail := (second.trans hc.1).trans last
    have ⟨leftFrame, tailFrame⟩ := frame.split first.advances tail.advances.position_le
    have afterRight := hc.1.trans last
    have ⟨rightFrame, afterFrame⟩ := tailFrame.split second.advances afterRight.advances.position_le
    have ⟨countFrame, slotsFrame⟩ := afterFrame.split hc.1.advances last.advances.position_le
    exact Or.inr ⟨left, right, parents, _, _, _, bound,
      option_replace hl leftFrame, option_replace hr rightFrame,
      hc.replace_source countFrame, slots_replace hp hc.1.valid slotsFrame, eq⟩

/-- Prefix parser locality: replacing any bytes outside the consumed interval,
including arbitrary suffix bytes, cannot change the decoded frontier or endpoint. -/
theorem readFrontier_local {frontier : Frontier Node depth} {cursor next replacement : Cursor}
    (parsed : readFrontier cursor = .ok (frontier, next))
    (frame : cursor.Replacement next replacement) :
    readFrontier replacement = .ok (frontier, { replacement with position := next.position }) :=
  readFrontier_iff.mpr (frontier_replace (readFrontier_iff.mp parsed) frame)

/-- The selected Rust adapter reader accepts exactly the independently stated
CData layout, including redundant absent slots and exact cursor consumption. -/
theorem read_iff {bytes : ByteArray} {frontier : Frontier Node depth} :
    read bytes = .ok frontier ↔ Readable bytes frontier := by
  constructor
  · intro result
    unfold read at result
    rw [bind_ok] at result
    obtain ⟨⟨value, next⟩, parsed, finishRead⟩ := result
    have wire := readFrontier_iff.mp parsed
    obtain ⟨_, consumed⟩ := frontier_consumes wire
    by_cases exactSize : next.position = bytes.size
    · have same : value = frontier := by simpa [exactSize] using finishRead
      have endpoint : next = finish bytes := by
        have sameBytes : next.bytes = bytes := consumed.bytes_eq
        have sameLimit : next.limit = bytes.size := consumed.limit_eq
        cases next
        simp_all [finish]
      rw [same, endpoint] at wire
      rcases wire with ⟨a, b, hl, hr, hc, rfl⟩ |
        ⟨left, right, parents, a, b, c, bounded, hl, hr, hc, hp, rfl⟩
      · exact .empty hl hr hc
      · exact .occupied bounded hl hr hc hp
    · simp [exactSize] at finishRead
  · intro spec
    have wire : FrontierBytes frontier (start bytes) (finish bytes) := by
      cases spec with
      | empty hl hr hc => exact Or.inl ⟨_, _, hl, hr, hc, rfl⟩
      | occupied bounded hl hr hc hp =>
        exact Or.inr ⟨_, _, _, _, _, _, bounded, hl, hr, hc, hp, rfl⟩
    have parsed := readFrontier_iff.mpr wire
    simp [read, parsed, finish]

private def Writes (emit : ByteArray → ByteArray) (rel : Cursor → Cursor → Prop) : Prop :=
  ∀ out suffix,
    let bytes := emit out ++ suffix
    rel ⟨bytes, out.size, bytes.size⟩ ⟨bytes, (emit out).size, bytes.size⟩

private theorem writesLE {width value : Nat} (bound : value < 256 ^ width) :
    Writes (fun out => appendLE out width value) (fun cursor next => LESpec width cursor value next) := by
  intro out suffix
  simpa only [ByteArray.size_append, appendLE_size] using appendLE_spec_with_suffix out width value suffix bound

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

private theorem appendOption_prefix (value : Option Node) (out : ByteArray) :
    appendOption out value = out ++ appendOption ByteArray.empty value := by
  cases value with
  | none => exact appendLE_prefix out 1 0
  | some node =>
    exact preservesThen (fun out => appendLE_prefix out 1 1)
      (fun out => appendLE_prefix out 32 node.val) out

private theorem writesOption (value : Option Node) :
    Writes (fun out => appendOption out value) (OptionBytes value) := by
  cases value with
  | none =>
    intro out suffix
    exact .absent (writesLE (by decide : 0 < 256 ^ 1) out suffix)
  | some node =>
    intro out suffix
    have both := writesThen (f := fun out => appendLE out 1 1)
      (g := fun out => appendLE out 32 node.val)
      (writesLE (by decide : 1 < 256 ^ 1))
      (writesLE (Nat.lt_trans node.isLt (by decide : jubjubQ < 256 ^ 32)))
      (fun out => appendLE_prefix out 32 node.val) out suffix
    rcases both with ⟨after, tag, body⟩
    exact .present tag body

private theorem appendSlots_prefix (parents : List (Option Node)) (out : ByteArray) :
    appendSlots out parents = out ++ appendSlots ByteArray.empty parents := by
  induction parents generalizing out with
  | nil => simp [appendSlots]
  | cons hd tl ih =>
    change appendSlots (appendOption out hd) tl =
      out ++ appendSlots (appendOption ByteArray.empty hd) tl
    rw [ih, ih (appendOption ByteArray.empty hd), appendOption_prefix hd out,
      ByteArray.append_assoc]

private theorem writesSlots (parents : List (Option Node)) :
    Writes (fun out => appendSlots out parents) (SlotsBytes parents) := by
  induction parents with
  | nil =>
    intro out suffix
    exact .nil
  | cons hd tl ih =>
    intro out suffix
    have both := writesThen (f := fun out => appendOption out hd)
      (g := fun out => appendSlots out tl) (writesOption hd) ih (appendSlots_prefix tl) out suffix
    rcases both with ⟨after, head, tail⟩
    exact .cons head tail

/-- Every logical frontier has exactly the selected writer's field layout. -/
theorem encode_format (frontier : Frontier Node depth) : Format (encode frontier) frontier := by
  have zero : 0 < 256 ^ 1 := by decide
  cases frontier with
  | none =>
    have first := writesThen (f := fun out => appendOption out none)
      (g := fun out => appendOption out none) (writesOption none) (writesOption none)
      (appendOption_prefix none)
    have all := writesThen (f := fun out => appendOption (appendOption out none) none)
      (g := fun out => appendLE out 1 0) first (writesLE zero)
      (fun out => appendLE_prefix out 1 0)
    have written := all ByteArray.empty ByteArray.empty
    simp only [ByteArray.append_empty, ByteArray.size_empty] at written
    rcases written with ⟨b, ⟨a, hl, hr⟩, hc⟩
    exact .empty hl hr hc
  | some tip =>
    let left := match bottom tip with | .even l => l | .odd l _ => l
    let right := match bottom tip with | .even _ => none | .odd _ r => some r
    let parents := shortestSlots tip
    have count : parents.length < 256 ^ 1 := by
      have bounded := shortestSlots_length (h := depth - 1) tip
      change parents.length ≤ 31 at bounded
      omega
    have first := writesThen (f := fun out => appendOption out (some left))
      (g := fun out => appendOption out right) (writesOption (some left)) (writesOption right)
      (appendOption_prefix right)
    have head := writesThen (f := fun out => appendOption (appendOption out (some left)) right)
      (g := fun out => appendLE out 1 parents.length) first (writesLE count)
      (fun out => appendLE_prefix out 1 parents.length)
    have all := writesThen (f := fun out => appendLE (appendOption (appendOption out (some left)) right) 1 parents.length)
      (g := fun out => appendSlots out parents) head (writesSlots parents) (appendSlots_prefix parents)
    have written := all ByteArray.empty ByteArray.empty
    simp only [ByteArray.append_empty, ByteArray.size_empty] at written
    rcases written with ⟨c, ⟨b, ⟨a, hl, hr⟩, hc⟩, hp⟩
    cases btm : bottom tip <;> simpa [encode, btm, left, right, parents, start, finish] using
      (Format.occupied (tip := tip) hl hr hc hp)

/-- Every writer-format representation is accepted by the broader reader. -/
theorem format_readable {bytes : ByteArray} {frontier : Frontier Node depth}
    (spec : Format bytes frontier) : Readable bytes frontier := by
  cases spec with
  | empty hl hr hc => exact .empty hl hr hc
  | @occupied tip a b c hl hr hc hp =>
    have bounded : (shortestSlots tip).length < depth := by
      have := shortestSlots_length (h := depth - 1) tip
      change (shortestSlots tip).length ≤ 31 at this
      change _ < 32
      omega
    have result := Readable.occupied bounded hl hr hc hp
    cases btm : bottom tip with
    | even leaf =>
      simp only [btm] at result
      have eq := assemble_shortest (h := depth - 1) tip
      have btm' : bottom (h := depth - 1) tip = .even leaf := btm
      rw [btm'] at eq
      simp only [depth, Nat.reduceSub] at eq result ⊢
      rw [eq] at result
      exact result
    | odd left right =>
      simp only [btm] at result
      have eq := assemble_shortest (h := depth - 1) tip
      have btm' : bottom (h := depth - 1) tip = .odd left right := btm
      rw [btm'] at eq
      simp only [depth, Nat.reduceSub] at eq result ⊢
      rw [eq] at result
      exact result

private theorem replayLE {first cursor next : Cursor} {out : ByteArray} {width value : Nat}
    (replay : AppendReplay first cursor out) (spec : LESpec width cursor value next) :
    AppendReplay first next (appendLE out width value) :=
  replay.fixed spec.1 (appendLE_prefix out width value) (appendLE_extract_of_spec spec)

private theorem replayOption {first cursor next : Cursor} {out : ByteArray} {value : Option Node}
    (replay : AppendReplay first cursor out) (spec : OptionBytes value cursor next) :
    AppendReplay first next (appendOption out value) := by
  cases spec with
  | absent tag => exact replayLE replay tag
  | present tag node => exact replayLE (replayLE replay tag) node

private theorem replaySlots {first cursor next : Cursor} {out : ByteArray} {parents : List (Option Node)}
    (replay : AppendReplay first cursor out) (spec : SlotsBytes parents cursor next) :
    AppendReplay first next (appendSlots out parents) := by
  induction spec generalizing out with
  | nil => exact replay
  | cons option rest ih => exact ih (replayOption replay option)

/-- The canonical writer reconstructs the complete source bytes. -/
theorem encode_of_format {bytes : ByteArray} {frontier : Frontier Node depth}
    (spec : Format bytes frontier) : encode frontier = bytes := by
  have first := AppendReplay.initial (start bytes)
  cases spec with
  | empty hl hr hc =>
    simpa [start, finish, encode] using (replayLE (replayOption (replayOption first hl) hr) hc).original
  | @occupied tip a b c hl hr hc hp =>
    have replay := replaySlots (replayLE (replayOption (replayOption first hl) hr) hc) hp
    cases btm : bottom tip <;>
      simpa [start, finish, encode, btm] using replay.original

/-- Canonical decoding is equivalent to the independent writer format. -/
theorem decode_iff {bytes : ByteArray} {frontier : Frontier Node depth} :
    decode bytes = .ok frontier ↔ Format bytes frontier := by
  constructor
  · intro result
    unfold decode at result
    rw [bind_ok] at result
    obtain ⟨value, read, checked⟩ := result
    by_cases same : encode value = bytes
    · have eq : value = frontier := by simpa [same] using checked
      subst frontier
      rw [← same]
      exact encode_format value
    · simp [same] at checked
  · intro spec
    have parsed := read_iff.mpr (format_readable spec)
    have exactBytes := encode_of_format spec
    simp [decode, parsed, exactBytes]

theorem decode_encode (frontier : Frontier Node depth) : decode (encode frontier) = .ok frontier :=
  decode_iff.mpr (encode_format frontier)

theorem read_encode (frontier : Frontier Node depth) : read (encode frontier) = .ok frontier :=
  read_iff.mpr (format_readable (encode_format frontier))

theorem encode_of_decode {bytes : ByteArray} {frontier : Frontier Node depth}
    (decoded : decode bytes = .ok frontier) : encode frontier = bytes :=
  encode_of_format (decode_iff.mp decoded)

/-- Reading an accepted noncanonical cache and writing it normalizes its
redundant absent parent slots; decoding that normalized result is exact. -/
theorem normalize_read {bytes : ByteArray} {frontier : Frontier Node depth}
    (_parsed : read bytes = .ok frontier) : decode (encode frontier) = .ok frontier :=
  decode_encode frontier

end Zcash.Pools.Sapling.NoteTree.Codec
