module

public import Zcash.Pools.Sprout.NoteTree.CodecSpec
public import Zcash.Pools.Sprout.NoteTree.Geometry
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree.Codec

open Zcash.Types Zcash.Encoding.Fields Zcash.Encoding.Words

attribute [local simp] pure throw MonadExceptOf.throw Except.pure

def Bottom.left : Bottom → Hash32
  | .even leaf => leaf
  | .odd left _ => left

def Bottom.right : Bottom → Option Hash32
  | .even _ => none
  | .odd _ node => some node

def Bottom.ofLeaves (left : Hash32) : Option Hash32 → Bottom
  | none => .even left
  | some right => .odd left right

theorem assemble_sourcePath (left : Hash32) (right : Option Hash32)
    (parents : List (Option Hash32)) (h : Nat) :
    assemble (Bottom.ofLeaves left right).tip parents h = sourcePath left right parents h := by
  induction h with
  | zero => cases right <;> rfl
  | succ h ih =>
    rw [assemble, sourcePath, ih]
    cases parents[h]? with
    | none => rfl
    | some slot => cases slot <;> rfl

private theorem occupied_eq (left : Hash32) (right : Option Hash32) (parents : List (Option Hash32)) :
    occupied left right parents = some (assemble (Bottom.ofLeaves left right).tip parents (depth - 1)) := by
  rw [assemble_sourcePath]
  rfl

private theorem bind_ok {x : Except Error α} {k : α → Except Error β} {v : β} :
    (x >>= k) = .ok v ↔ ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x <;> simp [bind, Except.bind]

private theorem readNat_iff {width value : Nat} {cursor next : Cursor} :
    readNat width cursor = .ok (value, next) ↔ LESpec width cursor value next := by
  rw [← readLE_iff]
  unfold readNat
  cases readLE width cursor <;> simp [Except.mapError]

private theorem readNode_iff {node : Hash32} {cursor next : Cursor} :
    (readHash32 cursor).mapError (fun _ => Error.truncated) = .ok (node, next) ↔
      Hash32WireSpec cursor node next := by
  rw [← readHash32_iff]
  cases readHash32 cursor <;> simp [Except.mapError]

private theorem readOption_iff {value : Option Hash32} {cursor next : Cursor} :
    readOption cursor = .ok (value, next) ↔ OptionBytes value cursor next := by
  unfold readOption
  simp only [bind_ok, Prod.exists, readNat_iff]
  constructor
  · rintro ⟨tag, after, spec, rest⟩
    by_cases zero : tag = 0
    · subst tag
      have eq : none = value ∧ after = next := by simpa using rest
      rcases eq with ⟨rfl, rfl⟩
      exact .absent spec
    · by_cases one : tag = 1
      · subst tag
        simp only [show ¬(1 : Nat) = 0 by decide, ite_false, ite_true, bind_ok,
          Prod.exists, readNode_iff] at rest
        rcases rest with ⟨node, last, nodeWire, result⟩
        have eq : some node = value ∧ last = next := by simpa using result
        rcases eq with ⟨rfl, rfl⟩
        exact .present spec nodeWire
      · simp [zero, one] at rest
  · intro spec
    cases spec with
    | absent tag => exact ⟨0, next, tag, by simp⟩
    | @present cursor afterTag node next tag bytes =>
      refine ⟨1, afterTag, tag, ?_⟩
      simp only [show ¬(1 : Nat) = 0 by decide, ite_false, ite_true, bind_ok,
        Prod.exists, readNode_iff]
      exact ⟨node, next, bytes, rfl⟩

private theorem readSlots_iff {n : Nat} {parents : List (Option Hash32)} {cursor next : Cursor} :
    readSlots n cursor = .ok (parents, next) ↔
      parents.length = n ∧ SlotsBytes parents cursor next := by
  induction n generalizing parents cursor next with
  | zero =>
    cases parents with
    | nil =>
      simp only [readSlots, Except.ok.injEq, Prod.mk.injEq, true_and, List.length_nil]
      constructor
      · intro same; subst next; exact .nil
      · intro spec; cases spec; rfl
    | cons hd tl => simp [readSlots]
  | succ n ih =>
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

/-- Prefix parser corresponds to the independent cursor grammar, not to the
writer or a more restrictive canonical reader. -/
theorem readFrontier_iff {frontier : Tree} {cursor next : Cursor} :
    readFrontier cursor = .ok (frontier, next) ↔ FrontierBytes frontier cursor next := by
  unfold readFrontier
  simp only [bind_ok, Prod.exists, readOption_iff, readNat_iff]
  constructor
  · rintro ⟨left, a, hl, right, b, hr, n, c, hc, run⟩
    by_cases bounded : n < depth
    · simp only [Nat.not_le.mpr bounded, ite_false, bind_ok, Prod.exists, readSlots_iff] at run
      rcases run with ⟨parents, after, ⟨len, hp⟩, result⟩
      cases left with
      | none =>
        cases right with
        | none =>
          by_cases zero : n = 0
          · have pnil : parents = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
            subst parents
            cases hp
            have same : none = frontier ∧ c = next := by simpa [zero] using result
            rcases same with ⟨rfl, rfl⟩
            exact .empty hl hr (by simpa [zero] using hc)
          · simp [zero] at result
        | some node => simp at result
      | some leaf =>
        have lenBound : parents.length < depth := by rwa [len]
        have hc' : LESpec 1 b parents.length c := by rwa [len]
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at result
        have pair : occupied leaf right parents = frontier ∧ after = next := by
          rw [occupied_eq]
          cases right <;> exact result
        rcases pair with ⟨rfl, rfl⟩
        exact .occupied lenBound hl hr hc' hp
    · have big : n ≥ depth := Nat.le_of_not_gt bounded
      simp [big] at run
  · intro spec
    cases spec with
    | empty hl hr hc =>
      exact ⟨none, _, hl, none, _, hr, 0, _, hc, by simp [depth, readSlots, bind, Except.bind]⟩
    | @occupied left first a right b c _ parents bound hl hr hc hp =>
      refine ⟨some left, a, hl, right, b, hr, parents.length, c, hc, ?_⟩
      have fits : parents.length < depth := bound
      simp only [Nat.not_le.mpr fits, ite_false, bind_ok, Prod.exists, readSlots_iff, occupied_eq]
      exact ⟨parents, next, ⟨rfl, hp⟩, by cases right <;> rfl⟩

private theorem OptionBytes.consumes {value : Option Hash32} {cursor next : Cursor}
    (spec : OptionBytes value cursor next) : ∃ n, cursor.Consumes next n := by
  cases spec with
  | absent tag => exact ⟨1, tag.1⟩
  | present tag node =>
    obtain ⟨_, wire, _⟩ := node
    exact ⟨1 + 32, tag.1.trans wire.1⟩

private theorem SlotsBytes.consumes {parents : List (Option Hash32)} {cursor next : Cursor}
    (spec : SlotsBytes parents cursor next) (valid : cursor.Valid) : ∃ n, cursor.Consumes next n := by
  induction spec with
  | nil => exact ⟨0, Cursor.Consumes.refl valid⟩
  | cons option slots ih =>
    rcases option.consumes with ⟨n, first⟩
    rcases ih first.valid with ⟨m, rest⟩
    exact ⟨n + m, first.trans rest⟩

theorem FrontierBytes.consumes {frontier : Tree} {cursor next : Cursor}
    (spec : FrontierBytes frontier cursor next) : ∃ n, cursor.Consumes next n := by
  cases spec with
  | empty hl hr hc =>
    rcases hl.consumes with ⟨n, first⟩
    rcases hr.consumes with ⟨m, second⟩
    exact ⟨n + m + 1, (first.trans second).trans hc.1⟩
  | occupied _ hl hr hc hp =>
    rcases hl.consumes with ⟨n, first⟩
    rcases hr.consumes with ⟨m, second⟩
    rcases hp.consumes hc.1.valid with ⟨k, last⟩
    exact ⟨n + m + 1 + k, ((first.trans second).trans hc.1).trans last⟩

/-- The selected Rust reader consumes the whole source and accepts exactly
its readable CDataStream representations. -/
theorem read_iff {bytes : ByteArray} {frontier : Tree} :
    read bytes = .ok frontier ↔ Readable bytes frontier := by
  constructor
  · intro result
    unfold read at result
    rw [bind_ok] at result
    obtain ⟨⟨value, next⟩, parsed, finishRead⟩ := result
    have wire := readFrontier_iff.mp parsed
    obtain ⟨_, consumed⟩ := wire.consumes
    by_cases exactSize : next.position = bytes.size
    · have same : value = frontier := by simpa [exactSize] using finishRead
      have endpoint : next = finish bytes := by
        have sameBytes : next.bytes = bytes := consumed.bytes_eq
        have sameLimit : next.limit = bytes.size := consumed.limit_eq
        cases next
        simp_all [finish]
      simpa only [Readable, same, endpoint, start, finish] using wire
    · simp [exactSize] at finishRead
  · intro spec
    have parsed : readFrontier (start bytes) = .ok (frontier, finish bytes) := readFrontier_iff.mpr spec
    simp [read, parsed, finish, bind, Except.bind]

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

private theorem appendOption_prefix (value : Option Hash32) (out : ByteArray) :
    appendOption out value = out ++ appendOption ByteArray.empty value := by
  cases value with
  | none => exact appendLE_prefix out 1 0
  | some node =>
    change Hash32.appendWireBytes (appendLE out 1 1) node =
      out ++ Hash32.appendWireBytes (appendLE ByteArray.empty 1 1) node
    rw [Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq, appendLE_prefix out 1 1,
      ByteArray.append_assoc]

private theorem writesOption (value : Option Hash32) :
    Writes (fun out => appendOption out value) (OptionBytes value) := by
  cases value with
  | none =>
    intro out suffix
    exact .absent (writesLE (by decide : 0 < 256 ^ 1) out suffix)
  | some node =>
    intro out suffix
    have both := writesThen (f := fun out => appendLE out 1 1)
      (g := fun out => appendLE out 32 node.toNat)
      (writesLE (by decide : 1 < 256 ^ 1))
      (writesLE (show node.toNat < 256 ^ 32 from node.isLt))
      (fun out => appendLE_prefix out 32 node.toNat) out suffix
    rcases both with ⟨after, tag, body⟩
    exact .present tag ⟨node.toNat, body, by simp⟩

private theorem appendSlots_prefix (parents : List (Option Hash32)) (out : ByteArray) :
    appendSlots out parents = out ++ appendSlots ByteArray.empty parents := by
  induction parents generalizing out with
  | nil => simp [appendSlots]
  | cons hd tl ih =>
    change appendSlots (appendOption out hd) tl =
      out ++ appendSlots (appendOption ByteArray.empty hd) tl
    rw [ih, ih (appendOption ByteArray.empty hd), appendOption_prefix hd out, ByteArray.append_assoc]

private theorem writesSlots (parents : List (Option Hash32)) :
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

private theorem writesHeader (left right : Option Hash32) (n : Nat) (bound : n < 256 ^ 1) :
    Writes (fun out => appendLE (appendOption (appendOption out left) right) 1 n)
      (fun first last => ∃ a b, OptionBytes left first a ∧ OptionBytes right a b ∧ LESpec 1 b n last) := by
  intro out suffix
  have initial := writesThen (f := fun out => appendOption out left)
    (g := fun out => appendOption out right) (writesOption left) (writesOption right) (appendOption_prefix right)
  obtain ⟨b, ⟨a, hl, hr⟩, hc⟩ := writesThen initial (writesLE bound) (fun out => appendLE_prefix out 1 n) out suffix
  exact ⟨a, b, hl, hr, hc⟩

private theorem writeOccupied_fields (base : Bottom) (parents : List (Option Hash32)) :
    writeOccupied base parents =
      appendSlots (appendLE (appendOption (appendOption ByteArray.empty (some base.left))
        base.right) 1 parents.length) parents := by
  cases base <;> rfl

/-- The canonical writer emits the exact shortest zcashd grammar. -/
theorem encode_canonical (tree : Tree) : Canonical (encode tree) tree := by
  cases tree with
  | none =>
    obtain ⟨a, b, hl, hr, hc⟩ := writesHeader none none 0 (by decide) ByteArray.empty ByteArray.empty
    exact .empty (by simpa [encode] using hl) (by simpa using hr) (by simpa [encode] using hc)
  | some tip =>
    change Zcash.Pools.Orchard.NoteTree.Tip Hash32 (28 + 1) at tip
    let parents := trim (slots tip)
    let base := bottom tip
    let left := base.left
    let right := base.right
    have bound : parents.length < depth := by
      have le := trim_length (slots tip)
      rw [slots_length] at le
      exact Nat.lt_succ_of_le le
    have wireN : parents.length < 256 ^ 1 := Nat.lt_trans bound (by decide)
    have all := writesThen (writesHeader (some left) right parents.length wireN)
      (writesSlots parents) (appendSlots_prefix parents) ByteArray.empty ByteArray.empty
    obtain ⟨c, ⟨a, b, hl, hr, hc⟩, hp⟩ := all
    have layout := CanonicalBytes.occupied (trim_last (slots tip)) bound hl hr hc hp
    have baseEq (b : Bottom) : Bottom.ofLeaves b.left b.right = b := by cases b <;> rfl
    have rebuilt : occupied left right parents = (some tip : Tree) := by
      rw [occupied_eq, baseEq]
      exact congrArg some (assemble_shortest tip)
    rw [rebuilt] at layout
    have encoded : encode (some tip) = writeOccupied base parents := by
      change (match parts tip [] with | (b, p) => writeOccupied b p) = writeOccupied base parents
      rw [parts_nil tip]
    rw [encoded]
    simpa [Canonical, writeOccupied_fields, left, right] using layout

private theorem replayLE {first cursor next : Cursor} {out : ByteArray} {width value : Nat}
    (replay : AppendReplay first cursor out) (spec : LESpec width cursor value next) :
    AppendReplay first next (appendLE out width value) :=
  replay.fixed spec.1 (appendLE_prefix out width value) (appendLE_extract_of_spec spec)

private theorem replayOption {first cursor next : Cursor} {out : ByteArray} {value : Option Hash32}
    (replay : AppendReplay first cursor out) (spec : OptionBytes value cursor next) :
    AppendReplay first next (appendOption out value) := by
  cases spec with
  | absent tag => exact replayLE replay tag
  | present tag node =>
    obtain ⟨raw, wire, eq⟩ := node.raw_eq_toNat
    have direct := replayLE (replayLE replay tag) wire
    simpa [appendOption, Hash32.appendWireBytes, eq] using direct

private theorem replaySlots {first cursor next : Cursor} {out : ByteArray} {parents : List (Option Hash32)}
    (replay : AppendReplay first cursor out) (spec : SlotsBytes parents cursor next) :
    AppendReplay first next (appendSlots out parents) := by
  induction spec generalizing out with
  | nil => exact replay
  | cons option rest ih => exact ih (replayOption replay option)

/-- Reconstruct exactly the input bytes when the input is writer-canonical;
there is no such equality for the broader `Readable` grammar. -/
theorem encode_of_canonical {bytes : ByteArray} {tree : Tree}
    (spec : Canonical bytes tree) : encode tree = bytes := by
  have first := AppendReplay.initial (start bytes)
  cases spec with
  | empty hl hr hc =>
    simpa [start, encode] using (replayLE (replayOption (replayOption first hl) hr) hc).original
  | @occupied left _ _ right _ _ _ parents shortest bound hl hr hc hp =>
    have restore := (replaySlots (replayLE (replayOption (replayOption first hl) hr) hc) hp).original
    have short := trim_eq_self shortest
    have len : parents.length ≤ depth - 1 := Nat.le_of_lt_succ bound
    rw [occupied_eq]
    change (match parts (assemble (Bottom.ofLeaves left right).tip parents (depth - 1)) [] with
      | (base, slots) => writeOccupied base slots) = bytes
    rw [parts_assemble (Bottom.ofLeaves left right) parents (depth - 1) len, short]
    cases right <;>
      simpa [writeOccupied_fields, Bottom.ofLeaves, Bottom.left, Bottom.right, start] using restore

theorem canonical_iff {bytes : ByteArray} {tree : Tree} : Canonical bytes tree ↔ encode tree = bytes :=
  ⟨encode_of_canonical, fun same => same ▸ encode_canonical tree⟩

theorem Canonical.readable {bytes : ByteArray} {tree : Tree} (spec : Canonical bytes tree) : Readable bytes tree := by
  cases spec with
  | empty hl hr hc => exact .empty hl hr hc
  | occupied _ bound hl hr hc hp => exact .occupied bound hl hr hc hp

@[simp] theorem read_encode (tree : Tree) : read (encode tree) = .ok tree :=
  read_iff.mpr (encode_canonical tree).readable

end Zcash.Pools.Sprout.NoteTree.Codec
