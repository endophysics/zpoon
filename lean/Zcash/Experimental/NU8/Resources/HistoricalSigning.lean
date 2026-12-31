module

public import Zcash.Transaction.SignatureDigest.Sprout.WireBounds
public import Zcash.Transaction.SignatureDigest.V3.Sizes
public import Zcash.Primitives.Blake2b256.Batch.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.HistoricalSigning

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction
open Zcash.Transaction.SignatureDigest Sprout
open Zcash.Transaction.Transparent.Wire (InputView OutputView)

private theorem compact_width (n : Nat) : compactSizeWidth n ≤ 9 := by
  unfold compactSizeWidth
  split
  · decide
  · split
    · decide
    · split <;> decide

private theorem fold_size {α : Type} (append : ByteArray → α → ByteArray) (extent : α → Nat)
    (step : ∀ out x, (append out x).size ≤ out.size + extent x) (xs : List α) (out : ByteArray) :
    (xs.foldl append out).size ≤ out.size + (xs.map extent).sum := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
    have bound := ih (append out x)
    have size := step out x
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

private theorem sum_const {α : Type} (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add, Nat.add_comm]

private theorem index_sum {α : Type} {xs : List (Nat × α)}
    (noDup : (xs.map Prod.fst).Nodup) (index : Option Nat) (size : Nat) :
    (xs.map fun p => if index = some p.1 then size else 0).sum ≤ size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp (by simpa only [List.map_cons] using noDup)
    by_cases hit : index = some x.1
    · have zeros : (xs.map fun p => if index = some p.1 then size else 0) = xs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro p mem
        apply ite_eq_right
        intro same
        have eq : p.1 = x.1 := Option.some.inj (same.symm.trans hit)
        exact unused (eq ▸ List.mem_map_of_mem mem)
      simp only [List.map_cons, List.sum_cons, ite_eq_left hit, zeros,
        sum_const, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
    · simpa only [List.map_cons, List.sum_cons, ite_eq_right hit, Nat.zero_add] using ih tail

private theorem input_size (view : Legacy.View) (ctx : Context) :
    (inputBytes view ctx).size ≤ 9 + 49 * view.inputs.length + (selectedScript ctx).size := by
  let width := fun (p : Nat × InputView) => 49 + if selectedIndex ctx = some p.1 then (selectedScript ctx).size else 0
  have step (out : ByteArray) (p : Nat × InputView) : (appendInput ctx out p).size ≤ out.size + width p := by
    change (appendUInt32 (appendVarBytes
      (V3.appendOutPoint out p.2.previousOutput)
      (if selectedIndex ctx == some p.1 then selectedScript ctx else .empty)) _).size ≤ _
    rw [show ∀ (out : ByteArray) (word : UInt32), (appendUInt32 out word).size = out.size + 4 from
      fun out word => appendLE_size out 4 word.toNat,
      appendVarBytes_size, V3.appendOutPoint_size]
    have script := compact_width (selectedScript ctx).size
    have empty := compact_width ByteArray.empty.size
    simp only [beq_iff_eq, width]
    split <;> simp only [ByteArray.size_empty] at * <;> omega
  let all := view.inputs.zipIdx.map (fun (inp, i) => (i, inp))
  let selected := selectedInputs view ctx
  have noDupAll : (all.map Prod.fst).Nodup := by
    change ((view.inputs.zipIdx.map (fun (inp, i) => (i, inp))).map Prod.fst).Nodup
    rw [List.map_map]
    change (view.inputs.zipIdx.map Prod.snd).Nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  have sub : selected.Sublist all := by
    simp only [selected, selectedInputs, all]
    split
    · exact List.filter_sublist
    · exact List.Sublist.refl _
  have count : selected.length ≤ view.inputs.length := Nat.le_trans sub.length_le (by simp [all])
  have extra := index_sum ((sub.map Prod.fst).nodup noDupAll) (selectedIndex ctx) (selectedScript ctx).size
  have weights : (selected.map width).sum = 49 * selected.length +
      (selected.map fun p => if selectedIndex ctx = some p.1 then (selectedScript ctx).size else 0).sum := by
    clear extra sub count
    induction selected with
    | nil => simp
    | cons h t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, width] at *; omega
  have total := fold_size (appendInput ctx) width step selected (appendCompactSize64 .empty selected.length)
  rw [appendCompactSize64_size, weights] at total
  have header := compact_width selected.length
  change (inputBytes view ctx).size ≤ ByteArray.empty.size + compactSizeWidth selected.length +
    (49 * selected.length +
      (selected.map fun p => if selectedIndex ctx = some p.1 then (selectedScript ctx).size else 0).sum) at total
  simp only [ByteArray.size_empty] at total
  omega

private def outputWeight (bytes : ByteArray) (o : OutputView) : Nat :=
  8 + compactSizeWidth (o.scriptPubKey.extract bytes).size + (o.scriptPubKey.extract bytes).size

private theorem output_step (view : Legacy.View) (out : ByteArray) (o : OutputView) :
    (appendOutput view out o).size ≤ out.size + outputWeight view.cursor.bytes o := by
  simp only [appendOutput, appendVarBytes_size, appendI64_size, outputWeight]
  omega

private theorem output_sum {a b : Cursor} {xs : List OutputView} {n : Nat}
    (steps : Steps Zcash.Transaction.Transparent.Wire.OutputWireSpec n a xs b) :
    (xs.map (outputWeight a.bytes)).sum ≤ b.position - a.position := by
  induction steps with
  | nil => simp
  | @cons n a c b o xs interpreted rest ih =>
    have advance := Zcash.Transaction.Transparent.Wire.outputWireMinimum interpreted
    have reconstruction := interpreted.complete_original
    have head : outputWeight a.bytes o ≤ c.position - a.position := by
      have h := congrArg ByteArray.size reconstruction
      change (a.bytes.extract a.position c.position).size =
        (appendVarBytes (appendI64 .empty o.value) (o.scriptPubKey.extract a.bytes)).size at h
      rw [appendVarBytes_size, appendI64_size, ByteArray.size_extract] at h
      simp only [outputWeight]
      omega
    have order := steps_minimum_bound Zcash.Transaction.Transparent.Wire.outputWireMinimum rest
    rw [advance.2.1] at ih
    simp only [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add head ih) ?_
    have forward := advance.2.2.2.1
    omega

private theorem single_cost (xs : List OutputView) (bytes : ByteArray) {i : Nat} {o : OutputView}
    (selected : xs[i]? = some o) : 9 * i + outputWeight bytes o ≤ (xs.map (outputWeight bytes)).sum := by
  induction xs generalizing i with
  | nil => simp at selected
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst x
      simp
    | succ i =>
      have later := ih (by simpa using selected)
      have positive : 1 ≤ compactSizeWidth (x.scriptPubKey.extract bytes).size := by
        unfold compactSizeWidth
        split
        · decide
        · split
          · decide
          · split <;> decide
      simp only [List.map_cons, List.sum_cons, outputWeight] at *
      omega

private theorem output_size (v : Legacy.View) (ctx : Context) {a b : Cursor}
    (same : a.bytes = v.cursor.bytes)
    (wire : CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec a v.outputs b)
    (single : ∀ i, V3.isSingle ctx.rawHashType = true →
      selectedIndex ctx = some i → i < v.outputs.length) :
    (outputBytes v ctx).size ≤ 9 + v.cursor.bytes.size := by
  have final := wire.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  obtain ⟨count, c, countWire, _, steps⟩ := wire
  have raw := output_sum steps
  have cBytes := countWire.consumes.bytes_eq.trans same
  rw [cBytes] at raw
  have size := final.2.2.2.2
  have limit := final.1.2
  rw [same] at limit
  have room : (v.outputs.map (outputWeight v.cursor.bytes)).sum ≤ v.cursor.bytes.size := by omega
  unfold outputBytes
  split
  · rw [appendCompactSize64_size, ByteArray.size_empty, Nat.zero_add]
    exact Nat.le_trans (compact_width _) (Nat.le_add_right ..)
  · split
    · rename_i one
      split
      · exact Nat.zero_le _
      · rename_i i selected
        have index := single i one selected
        have pad (out : ByteArray) : ((List.range i).foldl (fun out _ => appendNullOutput out) out).size ≤ out.size + 9 * i := by
          have bound := fold_size (fun out (_ : Nat) => appendNullOutput out) (fun _ => 9)
            (by intro; simp [appendNullOutput, appendVarBytes_size, appendI64_size, compactSizeWidth]) (List.range i) out
          simp only [sum_const, List.length_range] at bound
          exact bound
        have padding := pad (appendCompactSize64 .empty (i + 1))
        rw [appendCompactSize64_size, ByteArray.size_empty] at padding
        have header := compact_width (i + 1)
        split
        · rename_i missing
          rw [List.getElem?_eq_getElem index] at missing
          contradiction
        · rename_i o found
          have here := single_cost v.outputs v.cursor.bytes found
          refine Nat.le_trans (output_step v ((List.range i).foldl (fun out _ => appendNullOutput out)
            (appendCompactSize64 .empty (i + 1))) o) ?_
          omega
    · have sum := fold_size (appendOutput v) (outputWeight v.cursor.bytes) (output_step v)
        v.outputs (appendCompactSize64 .empty v.outputs.length)
      rw [appendCompactSize64_size, ByteArray.size_empty] at sum
      have header := compact_width v.outputs.length
      omega

private theorem join_size (v : EffectiveV2.View) {a b : Cursor}
    (same : a.bytes = v.bytes)
    (wire : CountedSpec Zcash.Pools.Sprout.Wire.ViewWireSpec a v.joinSplits b) :
    (joinSplitBytes (.effectiveV2 v)).size ≤ 73 + 2 * v.bytes.size := by
  let chunk := fun j : Zcash.Pools.Sprout.Wire.View => j.span.extract v.bytes
  have item (j : Zcash.Pools.Sprout.Wire.View) (member : j ∈ v.joinSplits) : (chunk j).size ≤ 1802 := by
    obtain ⟨_,_,entry,_,_,_,_⟩ := wire.member_range Zcash.Pools.Sprout.Wire.elementMinimum member
    have length := entry.span_length
    change j.span.stop - j.span.start = 1802 at length
    change (v.bytes.extract j.span.start j.span.stop).size ≤ 1802
    rw [ByteArray.size_extract]
    omega
  have budget := countedSpec_minimum_le_remaining Zcash.Pools.Sprout.Wire.elementMinimum wire
  change v.joinSplits.length * 1802 ≤ a.limit - a.position at budget
  have valid := (wire.advances Zcash.Pools.Sprout.Wire.elementMinimum).1.2
  rw [same] at valid
  have fold (parts : List Zcash.Pools.Sprout.Wire.View) (out : ByteArray)
      (room : ∀ j ∈ parts, (chunk j).size ≤ 1802) :
      (parts.foldl (fun out j => out.fastAppend (chunk j)) out).size ≤ out.size + 1802 * parts.length := by
    induction parts generalizing out with
    | nil => simp
    | cons j rest ih =>
      have first := room j (by simp)
      have next := ih (out.fastAppend (chunk j)) (fun k h => room k (List.mem_cons_of_mem _ h))
      simp only [List.foldl_cons, List.length_cons, ByteArray.fastAppend_eq,
        ByteArray.size_append] at next ⊢
      omega
  have raw := fold v.joinSplits (appendCompactSize64 .empty v.joinSplits.length) item
  rw [appendCompactSize64_size, ByteArray.size_empty, Nat.zero_add] at raw
  have header := compact_width v.joinSplits.length
  let body := v.joinSplits.foldl (fun out j => out.fastAppend (chunk j))
    (appendCompactSize64 .empty v.joinSplits.length)
  have bodyFits : body.size ≤ 9 + v.bytes.size := by
    change body.size ≤ compactSizeWidth v.joinSplits.length + 1802 * v.joinSplits.length at raw
    omega
  change (if v.joinSplits.isEmpty then body else match v.authorization with
    | none => body
    | some auth => (body.fastAppend (auth.publicKey.extract v.bytes)).fastAppend
        (List.replicate 64 (0 : UInt8)).toByteArray).size ≤ _
  split
  · omega
  · split
    · omega
    · rename_i auth _
      have keySize : (auth.publicKey.extract v.bytes).size ≤ v.bytes.size := by
        simp only [Span.extract, ByteArray.size_extract]
        omega
      simp only [ByteArray.fastAppend_eq, ByteArray.size_append]
      have zeroSignature : (List.replicate 64 (0 : UInt8)).toByteArray.size = 64 := by decide
      rw [zeroSignature]
      omega

/-- The actual legacy double-SHA demand is bounded on historical block
backing. The rewritten script appears at most once; SINGLE padding replaces
only earlier outputs, which each occupy at least a null output's wire size. -/
theorem sprout_preimage_fits {v : Legacy.View} {ctx : Context} {bytes : ByteArray}
    (wire : Legacy.ViewWireSpec v.cursor v v.next)
    (blockSize : v.cursor.bytes.size ≤ 2000000)
    (program : (selectedScript ctx).size ≤ 10000)
    (source : Preimage v ctx bytes) : bytes.size ≤ Zcash.Primitives.Blake2b256.Batch.maxInputBytes := by
  have input := input_size v ctx
  have one (i : Nat) (mode : V3.isSingle ctx.rawHashType = true)
      (selected : selectedIndex ctx = some i) : i < v.outputs.length := by
    have h := source.1.2.1
    rw [mode] at h
    cases t : ctx.target with
    | noTransparentInput => simp [selectedIndex, t] at selected
    | transparent index script amount =>
      have within : index < v.outputs.length := by simpa [t] using h
      have equal : index = i := by simpa [selectedIndex, t] using selected
      exact equal ▸ within
  have built := (preimage_iff (bounds_of_wire_script_limit wire program)).mpr source
  have checked := (check_iff v ctx).mpr source.1
  unfold preimage at built
  rw [checked] at built
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at built
  rw [← built]
  simp only [appendUInt32, appendLE_size, ByteArray.fastAppend_eq, ByteArray.size_append,
    ByteArray.size_empty]
  unfold Zcash.Primitives.Blake2b256.Batch.maxInputBytes
  cases v with
  | v1 v =>
    obtain ⟨_,_,_,a,b,_,version,_,ins,outs,_⟩ := wire
    have aBytes := version.1.1.bytes_eq
    have bBytes := (ins.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans aBytes
    have inputs := countedSpec_minimum_le_remaining Zcash.Transaction.Transparent.Wire.inputWireMinimum ins
    have limit := (ins.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).1.2
    rw [aBytes] at limit
    have output := output_size (.v1 v) ctx bBytes outs one
    change v.inputs.length * 41 ≤ a.limit - a.position at inputs
    change (inputBytes (.v1 v) ctx).size ≤ 9 + 49 * v.inputs.length + (selectedScript ctx).size at input
    simp only [joinSplitBytes, ByteArray.size_empty]
    omega
  | effectiveV2 v =>
    obtain ⟨_,_,_,a,b,c,d,_,version,_,ins,outs,lock,joins,_⟩ := wire
    have aBytes := version.1.1.bytes_eq
    have bBytes := (ins.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans aBytes
    have cBytes := (outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans bBytes
    obtain ⟨_, lock, _⟩ := lock
    have dBytes := lock.1.bytes_eq.trans cBytes
    have inputs := countedSpec_minimum_le_remaining Zcash.Transaction.Transparent.Wire.inputWireMinimum ins
    have limit := (ins.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).1.2
    rw [aBytes] at limit
    have output := output_size (.effectiveV2 v) ctx bBytes outs one
    have join := join_size v dBytes joins
    change (joinSplitBytes (.effectiveV2 v)).size ≤ 73 + 2 * (Legacy.View.effectiveV2 v).cursor.bytes.size at join
    change (inputBytes (.effectiveV2 v) ctx).size ≤ 9 + 49 * v.inputs.length + (selectedScript ctx).size at input
    change v.inputs.length * 41 ≤ a.limit - a.position at inputs
    omega

end Zcash.Experimental.NU8.Resources.HistoricalSigning
