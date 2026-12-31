module

import all Zcash.Transaction.V3.Proofs
public import Zcash.Transaction.SignatureDigest.V3.Sizes
public import Zcash.Transaction.SignatureDigest.V4.Sizes
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptSigningSizes

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest

/-- Even a deliberately loose byte budget suffices for whole-input storage.
We derive the list counts from the original counted-field grammars. -/
theorem v3_counts {v : Zcash.Transaction.V3.View}
    (wire : Zcash.Transaction.V3.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    v.inputs.length ≤ 2000000 ∧ v.outputs.length ≤ 2000000 ∧ v.joinSplits.length ≤ 2000000 := by
  obtain ⟨i, o, j⟩ := Zcash.Transaction.V3.defaultBudgetAdequate _ _ _ wire
  have rem : v.cursor.remaining ≤ 2000000 := by
    have bound := wire.advances.1.2
    change v.cursor.bytes.size ≤ _ at bytes
    unfold Cursor.remaining
    omega
  simp only [Zcash.Transaction.V3.Budget.forCursor] at i o j
  exact ⟨Nat.le_trans i (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans o (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans j (Nat.le_trans (Nat.div_le_self _ _) rem)⟩

theorem v4_counts {v : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    v.inputs.length ≤ 2000000 ∧ v.outputs.length ≤ 2000000 ∧ v.spends.length ≤ 2000000 ∧
      v.saplingOutputs.length ≤ 2000000 ∧ v.joinSplits.length ≤ 2000000 := by
  obtain ⟨i, o, s, so, j⟩ := wire.defaultBudgetAdequate
  have rem : v.cursor.remaining ≤ 2000000 := by
    have bound := wire.advances.1.2
    change v.cursor.bytes.size ≤ _ at bytes
    unfold Cursor.remaining
    omega
  simp only [Zcash.Transaction.V4.Budget.forCursor] at i o s so j
  exact ⟨Nat.le_trans i (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans o (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans s (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans so (Nat.le_trans (Nat.div_le_self _ _) rem),
    Nat.le_trans j (Nat.le_trans (Nat.div_le_self _ _) rem)⟩

theorem compact_width (n : Nat) : compactSizeWidth n ≤ 9 := by
  unfold compactSizeWidth
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem extract_bound (raw : ByteArray) (start stop : Nat) :
    (raw.extract start stop).size ≤ raw.size := by
  rw [ByteArray.size_extract]
  omega

theorem fold_bytes {α : Type} (step : ByteArray → α → ByteArray) (width : Nat) (rows : List α)
    (fits : ∀ out row, row ∈ rows → (step out row).size ≤ out.size + width) (out : ByteArray) :
    (rows.foldl step out).size ≤ out.size + width * rows.length := by
  induction rows generalizing out with
  | nil => simp
  | cons h t ih =>
    have first := fits out h List.mem_cons_self
    have rest := ih (fun acc row hit => fits acc row (List.mem_cons_of_mem _ hit)) (step out h)
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem total_output_size (raw : ByteArray) (bytes : raw.size ≤ 2000000)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) (count : outputs.length ≤ 2000000) :
    (outputs.map fun o => 8 + compactSizeWidth (o.scriptPubKey.extract raw).size +
      (o.scriptPubKey.extract raw).size).sum ≤ 2000017 * 2000000 := by
  suffices (outputs.map fun o => 8 + compactSizeWidth (o.scriptPubKey.extract raw).size +
      (o.scriptPubKey.extract raw).size).sum ≤ 2000017 * outputs.length by omega
  clear count
  induction outputs with
  | nil => simp
  | cons o os ih =>
    have body := Nat.le_trans (extract_bound raw o.scriptPubKey.start o.scriptPubKey.stop) bytes
    have width := compact_width (o.scriptPubKey.extract raw).size
    change (o.scriptPubKey.extract raw).size ≤ _ at body
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem v3_output_width {v : Zcash.Transaction.V3.View} (ctx : Context)
    (bytes : v.bytes.size ≤ 2000000) (count : v.outputs.length ≤ 2000000)
    {msg : ByteArray} (built : V3.selectedOutputMessage v ctx = some msg) :
    msg.size ≤ 2000017 * 2000000 := by
  unfold V3.selectedOutputMessage at built
  split at built
  · contradiction
  · split at built
    · split at built
      · contradiction
      · rename_i index code amount target
        cases found : v.outputs[index]? with
        | none => simp [found] at built
        | some o =>
          simp only [found, Option.map_some, Option.some.injEq] at built
          subst msg
          rw [V3.appendOutputView_size]
          have body := Nat.le_trans (extract_bound v.bytes o.scriptPubKey.start o.scriptPubKey.stop) bytes
          have width := compact_width (o.scriptPubKey.extract v.bytes).size
          change (o.scriptPubKey.extract v.bytes).size ≤ _ at body
          simp only [ByteArray.size_empty]
          omega
    · cases built
      rw [V3.outputsMessage_size]
      exact total_output_size v.bytes bytes v.outputs count

private theorem v4_output_width {v : Zcash.Transaction.V4.View} (ctx : Context)
    (bytes : v.bytes.size ≤ 2000000) (count : v.outputs.length ≤ 2000000)
    {msg : ByteArray} (built : V4.selectedOutputMessage v ctx = some msg) :
    msg.size ≤ 2000017 * 2000000 := by
  unfold V4.selectedOutputMessage at built
  split at built
  · contradiction
  · split at built
    · split at built
      · contradiction
      · rename_i index code amount target
        cases found : v.outputs[index]? with
        | none => simp [found] at built
        | some o =>
          simp only [found, Option.map_some, Option.some.injEq] at built
          subst msg
          rw [V4.appendOutputView_size]
          have body := Nat.le_trans (extract_bound v.bytes o.scriptPubKey.start o.scriptPubKey.stop) bytes
          have width := compact_width (o.scriptPubKey.extract v.bytes).size
          change (o.scriptPubKey.extract v.bytes).size ≤ _ at body
          simp only [ByteArray.size_empty]
          omega
    · cases built
      rw [V4.outputsMessage_size]
      exact total_output_size v.bytes bytes v.outputs count

/-- This covers only the active ZIP 143 components, including SINGLE's exact
selected output. The original source limits, rather than a request-size
assumption, bound every complete byte array. -/
theorem v3_components {v : Zcash.Transaction.V3.View} (ctx : Context)
    (wire : Zcash.Transaction.V3.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    ∀ row ∈ V3.componentMessages v ctx, row.2.2.size ≤ 2000017 * 2000000 := by
  obtain ⟨i, o, j⟩ := v3_counts wire bytes
  intro row member
  simp only [V3.componentMessages, List.mem_append] at member
  obtain ((prev | seq) | out) | join := member
  · split at prev <;> simp only [List.not_mem_nil, List.mem_singleton] at prev
    subst row
    rw [V3.prevoutsMessage_size]
    omega
  · split at seq <;> simp only [List.not_mem_nil, List.mem_singleton] at seq
    subst row
    rw [V3.sequenceMessage_size]
    omega
  · split at out
    · split at out
      · simp at out
      · rename_i msg found
        simp only [List.mem_singleton] at out
        subst row
        exact v3_output_width ctx bytes o found
    · simp at out
  · split at join
    · simp at join
    · rename_i nonempty
      simp only [List.mem_singleton] at join
      subst row
      have active : !v.joinSplits.isEmpty := by simp_all
      rw [V3.joinSplitsMessage_size_of_wire wire active]
      omega

theorem v4_components {v : Zcash.Transaction.V4.View} (ctx : Context)
    (wire : Zcash.Transaction.V4.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    ∀ row ∈ V4.componentMessages v ctx, row.2.2.size ≤ 2000017 * 2000000 := by
  obtain ⟨i, o, s, so, j⟩ := v4_counts wire bytes
  intro row member
  simp only [V4.componentMessages, List.mem_append] at member
  obtain ((((prev | seq) | out) | join) | spends) | outputs := member
  · split at prev <;> simp only [List.not_mem_nil, List.mem_singleton] at prev
    subst row
    rw [V4.prevoutsMessage_size]
    omega
  · split at seq <;> simp only [List.not_mem_nil, List.mem_singleton] at seq
    subst row
    rw [V4.sequenceMessage_size]
    omega
  · split at out
    · split at out
      · simp at out
      · rename_i msg found
        simp only [List.mem_singleton] at out
        subst row
        exact v4_output_width ctx bytes o found
    · simp at out
  · split at join
    · simp at join
    · rename_i nonempty
      simp only [List.mem_singleton] at join
      subst row
      have active : v.joinSplits ≠ [] := by simpa using nonempty
      rw [V4.joinSplitsMessage_size_of_wire wire active]
      omega
  · split at spends <;> simp only [List.not_mem_nil, List.mem_singleton] at spends
    subst row
    rw [V4.saplingSpendsMessage_size_of_wire wire]
    omega
  · split at outputs <;> simp only [List.not_mem_nil, List.mem_singleton] at outputs
    subst row
    rw [V4.saplingOutputsMessage_size_of_wire wire]
    omega

private theorem option_bind_result {α β : Type} {option : Option α} {f : α → Option β}
    {value : β} {claim : Prop} (next : ∀ a, f a = some value → claim) :
    option.bind f = some value → claim := by
  intro found
  cases option with
  | none => cases found
  | some a => exact next a found

/-- The selected `scriptCode` is the actual VM program span. All dependent
component responses contribute only their typed 32-byte digest values. -/
theorem v3_final {v : Zcash.Transaction.V3.View} {ctx : Context} {input code amount}
    (target : ctx.target = .transparent input code amount) (width : code.size ≤ 10000)
    {ds : List Digest} {bytes : ByteArray} (built : V3.assembleFinalMessage v ctx ds = some bytes) :
    bytes.size ≤ 10277 := by
  revert built
  unfold V3.assembleFinalMessage
  repeat' (apply option_bind_result; rintro ⟨_, _⟩)
  intro built
  dsimp only at built
  split at built
  · cases selected : v.inputs[input]? with
    | none => simp [V3.finalMessage, target, selected] at built
    | some wire =>
      rw [V3.finalMessage_transparent_size target selected built]
      have := compact_width code.size
      omega
  · contradiction

theorem v4_final {v : Zcash.Transaction.V4.View} {ctx : Context} {input code amount}
    (target : ctx.target = .transparent input code amount) (width : code.size ≤ 10000)
    {ds : List Digest} {bytes : ByteArray} (built : V4.assembleFinalMessage v ctx ds = some bytes) :
    bytes.size ≤ 10277 := by
  revert built
  unfold V4.assembleFinalMessage
  repeat' (apply option_bind_result; rintro ⟨_, _⟩)
  intro built
  dsimp only at built
  split at built
  · cases selected : v.inputs[input]? with
    | none => simp [V4.finalMessage, target, selected] at built
    | some wire =>
      rw [V4.finalMessage_transparent_size target selected built]
      have := compact_width code.size
      omega
  · contradiction

end Zcash.Validation.Historical.ScriptSigningSizes
