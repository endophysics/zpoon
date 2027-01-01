module

public import Zcash.Runtime.Historical.WorkerScriptCapture
public import Zcash.Runtime.Historical.ScriptTraceCapacity
public import Zcash.Validation.Historical.ScriptLocalProofs
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Pools.Transparent.Script.VM.Proofs
public import Zcash.Transaction.SignatureDigest.Sprout.WireBounds
public import Zcash.Transaction.SignatureDigest.V3.Sizes
import all Init.System.ST
import all Lean.Data.Json.Basic
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptBackendCapacity
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.WorkerScriptCapture
import Init.Data.Range.Lemmas
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

@[expose] public section

namespace Zcash.Runtime.Historical.WorkerScriptVM

open Lean hiding origin
open Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe.WorkerReplay (At World)
open Zcash.Transaction.SignatureDigest
open Zcash.Transaction.Digest.V5.Staged
open Zcash.Transaction.Transparent.Wire (InputView)
open WorkerScriptCapture

def Service (live : World → Prop) (action : IO α) (expected : α) : Prop :=
  ∀ s, live s → At action s (fun a t => a = expected ∧ live t)

private theorem bind_run {action : IO α} {next : α → IO β} {s t u a b}
    (first : action s = .ok a t) (rest : next a t = .ok b u) :
    (action >>= next) s = .ok b u := by
  change EST.bind action next s = _
  simp only [EST.bind, first, rest]

private theorem bind_stage {stage : IO α} {next : α → IO β} {s t a}
    (ran : stage s = .ok a t) : EST.bind stage next s = next a t := by
  simp only [EST.bind, ran]


section LegacyPreimage

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction
open Sprout
open Zcash.Transaction.Transparent.Wire (OutputView)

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
private theorem sprout_preimage_fits {v : Legacy.View} {ctx : Context} {bytes : ByteArray}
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

end LegacyPreimage

section ContextCapacity

open CompactJson (sumWidths stringWidth plain)
open ScriptBackend (Wire)

private def ascii (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

private theorem plain_of_chars {s : String} (safe : ∀ c ∈ s.toList, ascii c = true) : plain s = true := by
  simpa only [plain, String.all_bool_eq, List.all_eq_true, ascii] using safe

private theorem plain_push {s : String} (h : plain s = true) {c : Char} (k : ascii c = true) :
    plain (s.push c) = true := by
  simpa [plain, String.all_bool_eq, String.toList_push, ascii] using And.intro h k

private theorem hexChar (n : Nat) (bound : n < 16) :
    let c := Char.ofNat (if n < 10 then 48 + n else 87 + n)
    ascii c = true ∧ c.utf8Size = 1 := by
  let checked : ∀ i : Fin 16,
      let c := Char.ofNat (if i.val < 10 then 48 + i.val else 87 + i.val)
      ascii c = true ∧ c.utf8Size = 1 := by decide
  exact checked ⟨n, bound⟩

private theorem displayHex_shape (value : Nat) :
    plain (Zcash.Types.Hash32.displayHexNat value) = true ∧
      (Zcash.Types.Hash32.displayHexNat value).utf8ByteSize = 64 := by
  let digit := fun i => (value >>> (4 * (63 - i))) &&& 15
  let push := fun (s : String) i => s.push (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87))
  have step (i : Nat) : ascii (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87)) = true ∧
      (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87)).utf8Size = 1 := by
    have bound : digit i < 16 := Nat.lt_of_le_of_lt (Nat.and_le_right ..) (by decide)
    simpa [Nat.add_comm] using hexChar (digit i) bound
  have loop (xs : List Nat) (s : String) (safe : plain s = true) :
      plain (xs.foldl push s) = true ∧ (xs.foldl push s).utf8ByteSize = s.utf8ByteSize + xs.length := by
    induction xs generalizing s with
    | nil => simpa using safe
    | cons i xs ih =>
      obtain ⟨p, q⟩ := ih (push s i) (plain_push safe (step i).1)
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨p, ?_⟩
      rw [q, show (push s i).utf8ByteSize = s.utf8ByteSize + 1 from
        by rw [show (push s i).utf8ByteSize = _ from String.utf8ByteSize_push, (step i).2]]
      omega
  let out : String := forIn (m := Id) ([:64] : Std.Legacy.Range) "" (fun i s => pure (.yield (push s i)))
  change plain out = true ∧ out.utf8ByteSize = 64
  unfold out
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  change plain (List.foldl push "" (List.range' 0 64)) = true ∧
    (List.foldl push "" (List.range' 0 64)).utf8ByteSize = 64
  simpa only [List.length_range', String.utf8ByteSize_empty, Nat.zero_add] using
    loop (List.range' 0 64) "" (by simp [plain, String.all_bool_eq])

private theorem display_width (h : Zcash.Types.Hash32) : stringWidth h.displayHex = 66 := by
  obtain ⟨safe, width⟩ := displayHex_shape h.toNat
  simp [Zcash.Types.Hash32.displayHex, stringWidth, safe, width]

private theorem decimal20 {n : Nat} (bound : n < 2 ^ 64) : (toString n).utf8ByteSize ≤ 20 :=
  ScriptBackend.nat_decimal_bytes (by decide) (by omega)

private theorem code_plain (n : Nat) (bound : n < 16) : ascii n.digitChar = true := by
  have digits : n < 10 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases digits with h | rfl | rfl | rfl | rfl | rfl | rfl
  · have code := Nat.toNat_digitChar_of_lt_ten h
    have q : n.digitChar ≠ '"' := by
      intro eq
      rw [eq] at code
      change 34 = 48 + n at code
      omega
    have b : n.digitChar ≠ '\\' := by
      intro eq
      rw [eq] at code
      change 92 = 48 + n at code
      omega
    simp only [ascii, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨by omega, by omega⟩,q⟩,b⟩
  · rw [Nat.digitChar_eq_a.mpr rfl]; decide
  · rw [Nat.digitChar_eq_b.mpr rfl]; decide
  · rw [Nat.digitChar_eq_c.mpr rfl]; decide
  · rw [Nat.digitChar_eq_d.mpr rfl]; decide
  · rw [Nat.digitChar_eq_e.mpr rfl]; decide
  · rw [Nat.digitChar_eq_f.mpr rfl]; decide

private theorem text_hex_width (bytes : ByteArray) : stringWidth (Wire.hexText bytes) = 2 * bytes.size + 2 := by
  have safe (xs : List UInt8) (s : String) (start : plain s = true) :
      plain (xs.foldl Wire.hexStep s) = true := by
    induction xs generalizing s with
    | nil => exact start
    | cons x xs ih =>
      have xBound := x.toNat_lt
      exact ih _ (plain_push (plain_push start (code_plain _ (by omega))) (code_plain _ (by omega)))
  have all : plain (Wire.hexText bytes) = true := by
    rw [Wire.hexText, ← Array.foldl_toList]
    exact safe _ "" (by simp [plain, String.all_bool_eq])
  have exactBytes := ScriptBackend.wire_hex_bytes bytes
  change ("\"" ++ Wire.hexText bytes ++ "\"").utf8ByteSize = 2 * bytes.size + 2 at exactBytes
  simp only [stringWidth, all, ite_true]
  have quote : "\"".utf8ByteSize = 1 := rfl
  simp only [String.utf8ByteSize_append, quote] at exactBytes
  omega

private theorem byte_list_length (b : ByteArray) (i : Nat) (rev : List UInt8) :
    (ByteArray.toList.loop b i rev).length = rev.length + (b.size - i) := by
  rw [ByteArray.toList.loop]
  split
  · rw [byte_list_length]
    simp only [List.length_cons]
    omega
  · simp only [List.length_reverse]
    omega
termination_by b.size - i

private theorem profile_hex_width (b : ByteArray) :
    stringWidth (Protocol.hexOfBytes b) = 2 * b.size + 2 := by
  have char (n : Nat) (h : n < 16) : ascii (Protocol.nibbleChar n) = true ∧
      (Protocol.nibbleChar n).utf8Size = 1 := by
    have all : ∀ i : Fin 16, ascii (Protocol.nibbleChar i.val) = true ∧
        (Protocol.nibbleChar i.val).utf8Size = 1 := by decide
    exact all ⟨n,h⟩
  have loop (xs : List UInt8) (acc : List Char) (all : ∀ c ∈ acc, ascii c = true ∧ c.utf8Size = 1) :
      let out := Protocol.hexOfBytes.collect xs acc
      (∀ c ∈ out, ascii c = true ∧ c.utf8Size = 1) ∧ out.length = 2 * xs.length + acc.length := by
    induction xs generalizing acc with
    | nil => simpa [Protocol.hexOfBytes.collect] using all
    | cons x xs ih =>
      have small := x.toNat_lt
      have a := char (x.toNat % 16) (by omega)
      have b := char (x.toNat / 16) (by omega)
      obtain ⟨safe, size⟩ := ih (Protocol.nibbleChar (x.toNat % 16) :: Protocol.nibbleChar (x.toNat / 16) :: acc)
        (by intro c mem; simp only [List.mem_cons] at mem; rcases mem with rfl | rfl | h; exact a; exact b; exact all _ h)
      exact ⟨safe, by simp only [Protocol.hexOfBytes.collect, size, List.length_cons]; omega⟩
  have ascii_bytes (cs : List Char) (ascii : ∀ c ∈ cs, c.utf8Size = 1) :
      (String.ofList cs).utf8ByteSize = cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        ascii c List.mem_cons_self, ih (fun c h => ascii c (List.mem_cons_of_mem _ h))]
      simp [Nat.add_comm]
  obtain ⟨safe,size⟩ := loop b.toList [] (by simp)
  unfold Protocol.hexOfBytes
  have h : plain (String.ofList (Protocol.hexOfBytes.collect b.toList [])) = true := by
    apply plain_of_chars
    intro c mem
    simp only [String.toList_ofList] at mem
    exact (safe c mem).1
  rw [stringWidth, ite_eq_left h, ascii_bytes _ (fun c mem => (safe c mem).2), size]
  unfold ByteArray.toList
  rw [byte_list_length]
  simp

private theorem origin_bound (j : Job) (height : j.height < 2 ^ 64)
    {profile : ByteArray} (profileSize : profile.size = 32)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile) :
    ∃ n, CompactJson.measure 28 (origin j) = some n ∧ n ≤ 272 := by
  have height := decimal20 height
  have profile : stringWidth j.profileSha256 = 66 := by
    rw [profileOwner, profile_hex_width, profileSize]
  unfold origin Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← CompactJson.measure 27 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("height",toJson j.height),("parent",.str j.parentHash.displayHex),
       ("profile",.str j.profileSha256),("rawSha256",.str j.rawSha256.displayHex)]
    some (size + 2)) = some n ∧ n ≤ 272
  simp only [sumWidths, ScriptBackend.measure_nat, CompactJson.measure, bind, Option.bind, display_width, profile]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "height" = 8 ∧ stringWidth "parent" = 8 ∧
      stringWidth "profile" = 9 ∧ stringWidth "rawSha256" = 11 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d⟩ := keys
  rw [a,b,c,d]
  omega

private theorem attempt_bound {t : VM.Trial} {digest : ByteArray}
    (shape : VM.VerifyBounded t digest) :
    ∃ n, CompactJson.measure 28 (ScriptBackend.eventJson (.attempt t.candidate)) = some n ∧ n ≤ 25000 := by
  obtain ⟨⟨code,pc,ordinal,opcode⟩, sig, key, opBytes, keyBytes, _, _, _⟩ := shape
  let c := t.candidate
  change c.site.pc < 10000 at pc
  change c.site.ordinal < 10000 at ordinal
  change c.site.opcode < 256 at opcode
  change c.signatureIndex < 20 at sig
  change c.keyIndex < 20 at key
  have pcWidth := decimal20 (n := c.site.pc) (by omega)
  have ordinalWidth := decimal20 (n := c.site.ordinal) (by omega)
  have opcodeWidth := decimal20 (n := c.site.opcode) (by omega)
  have sigWidth := decimal20 (n := c.signatureIndex) (by omega)
  have keyWidth := decimal20 (n := c.keyIndex) (by omega)
  have phase : stringWidth (ScriptBackend.phaseName c.site.phase) ≤ 8 := by
    cases c.site.phase <;> simp only [ScriptBackend.phaseName, stringWidth, plain, String.all_bool_eq] <;> decide
  unfold ScriptBackend.eventJson
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← CompactJson.measure 27 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("key",.str (Wire.hexText c.key)),("keyIndex",toJson c.keyIndex),("kind",.str "attempt"),
       ("opcode",toJson c.site.opcode),("operand",.str (Wire.hexText c.operand)),("ordinal",toJson c.site.ordinal),
       ("pc",toJson c.site.pc),("phase",.str (ScriptBackend.phaseName c.site.phase)),
       ("program",.str (Wire.hexText c.site.program)),("signatureIndex",toJson c.signatureIndex)]
    some (size + 2)) = some n ∧ n ≤ 25000
  simp only [sumWidths, ScriptBackend.measure_nat, CompactJson.measure, bind, Option.bind, text_hex_width]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "key" = 5 ∧ stringWidth "keyIndex" = 10 ∧ stringWidth "kind" = 6 ∧
      stringWidth "attempt" = 9 ∧ stringWidth "opcode" = 8 ∧ stringWidth "operand" = 9 ∧
      stringWidth "ordinal" = 9 ∧ stringWidth "pc" = 4 ∧ stringWidth "phase" = 7 ∧
      stringWidth "program" = 9 ∧ stringWidth "signatureIndex" = 16 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,d,e,f,g,h,i,j,k,l⟩ := keys
  rw [a,b,d,e,f,g,h,i,j,k,l]
  change c.site.program.size ≤ 10000 at code
  change c.key.size ≤ 65 at keyBytes
  change c.operand.size ≤ 73 at opBytes
  omega

/-- Context used by the original ScriptTrace per-input callback. -/
def eventContext (source : Json) (job occurrence version branch input ordinal : Nat) : Json :=
  Json.mkObj [("source",source),("job",toJson job),("transaction",toJson occurrence),
    ("version",toJson version),("branch",toJson branch),("input",toJson input),("ordinal",toJson ordinal)]

private theorem event_context {source : Json} {job occurrence version branch input ordinal : Nat}
    (owner : ∃ n, CompactJson.measure 28 source = some n ∧ n ≤ 272)
    (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64)
    (versionBound : version < 2 ^ 64) (branchBound : branch < 2 ^ 64)
    (inputBound : input < 2 ^ 64) (ordinalBound : ordinal < 2 ^ 64) :
    ScriptBackend.ContextFits (eventContext source job occurrence version branch input ordinal) := by
  obtain ⟨prior, priorWidth, priorBound⟩ := owner
  have jobWidth := decimal20 jobBound
  have occurrenceWidth := decimal20 occurrenceBound
  have versionWidth := decimal20 versionBound
  have branchWidth := decimal20 branchBound
  have inputWidth := decimal20 inputBound
  have ordinalWidth := decimal20 ordinalBound
  unfold ScriptBackend.ContextFits ScriptBackend.contextWidth eventContext Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← CompactJson.measure 28 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("branch",toJson branch), ("input",toJson input), ("job",toJson job), ("ordinal",toJson ordinal),
       ("source",source),("transaction",toJson occurrence),("version",toJson version)]
    some (size + 2)) = some n ∧ n ≤ ScriptBackend.maxContextBytes
  simp only [sumWidths, ScriptBackend.measure_nat, priorWidth, bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "branch" = 8 ∧ stringWidth "input" = 7 ∧ stringWidth "job" = 5 ∧
      stringWidth "ordinal" = 9 ∧ stringWidth "source" = 8 ∧ stringWidth "transaction" = 13 ∧
      stringWidth "version" = 9 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d,e,f,g⟩ := keys
  rw [a,b,c,d,e,f,g]
  unfold ScriptBackend.maxContextBytes
  omega

private theorem signing_context {source : Json} {job occurrence version branch input ordinal : Nat}
    {t : VM.Trial} {digest : ByteArray}
    (shape : VM.VerifyBounded t digest)
    (owner : ∃ n, CompactJson.measure 28 source = some n ∧ n ≤ 272)
    (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64)
    (versionBound : version < 2 ^ 64) (branchBound : branch < 2 ^ 64)
    (inputBound : input < 2 ^ 64) (ordinalBound : ordinal < 2 ^ 64) :
    ScriptBackend.ContextFits ((eventContext source job occurrence version branch input ordinal).setObjVal!
      "trial" (ScriptBackend.eventJson (.attempt t.candidate))) := by
  obtain ⟨prior, priorWidth, priorBound⟩ := owner
  obtain ⟨trial, trialWidth, trialBound⟩ := attempt_bound shape
  have jobWidth := decimal20 jobBound
  have occurrenceWidth := decimal20 occurrenceBound
  have versionWidth := decimal20 versionBound
  have branchWidth := decimal20 branchBound
  have inputWidth := decimal20 inputBound
  have ordinalWidth := decimal20 ordinalBound
  unfold ScriptBackend.ContextFits ScriptBackend.contextWidth eventContext Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← CompactJson.measure 28 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("branch",toJson branch), ("input",toJson input), ("job",toJson job), ("ordinal",toJson ordinal),
       ("source",source),("transaction",toJson occurrence),
       ("trial",ScriptBackend.eventJson (.attempt t.candidate)),("version",toJson version)]
    some (size + 2)) = some n ∧ n ≤ ScriptBackend.maxContextBytes
  simp only [sumWidths, ScriptBackend.measure_nat, priorWidth, trialWidth, bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "branch" = 8 ∧ stringWidth "input" = 7 ∧ stringWidth "job" = 5 ∧
      stringWidth "ordinal" = 9 ∧ stringWidth "source" = 8 ∧ stringWidth "transaction" = 13 ∧
      stringWidth "trial" = 7 ∧ stringWidth "version" = 9 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d,e,f,g,h⟩ := keys
  rw [a,b,c,d,e,f,g,h]
  unfold ScriptBackend.maxContextBytes
  omega

end ContextCapacity

/-- All four historical formats use the same staged signing producer in the
selected startup route. ZIP-143/243 uses typed local replies without a wire
batch limit; the pre-Overwinter case still requests its exact double-SHA
preimage as a separate Script primitive. -/
private theorem historical_local_plan (job occurrence input ordinal : Nat) (tx : ScriptDigest.TxView)
    (previous : List Output) (trial : VM.Trial) :
    ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job occurrence tx previous input ordinal trial =
      ScriptDigest.message Model.hash tx previous input trial := by
  cases plan : ScriptDigest.plan tx previous input trial with
  | error e => simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure]
  | ok selected =>
    cases selected with
    | sprout bytes =>
      simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]
    | zip view ctx =>
      simp [ScriptDigest.messageM, ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure,
        Zcash.Transaction.SignatureDigest.ScriptZip.digestM_eq Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth]
      cases Zcash.Transaction.SignatureDigest.ScriptZip.digest Model.hash view ctx <;> rfl
    | modern node =>
      rw [ScriptDigest.messageM_modern_complete Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
        job occurrence tx previous input ordinal trial plan]
      simp [ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]

/-- The historical prefix's selected digest demand, including the actual
pre-ZIP SHA preimage when present, is obtained from the independently reached
trial on the resolved previous-output vector. -/
private theorem historical_trial {prim tx previous input trial digest} (wire : tx.Wire)
    (source : ScriptDigest.DigestSpec Model.hash prim tx previous input trial digest)
    (job occurrence ordinal : Nat) :
    ∃ demand, ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job occurrence tx previous input ordinal trial =
      .ok demand ∧ demand.value prim = digest := by
  rw [historical_local_plan]
  exact (ScriptDigest.message_iff wire).mpr source

private theorem sprout_input_bounded {v : Zcash.Transaction.Legacy.View}
    (shape : Zcash.Transaction.Legacy.ViewWireSpec v.cursor v v.next)
    {input : Nat} {w : Zcash.Transaction.Transparent.Wire.InputView}
    (selected : v.inputs[input]? = some w) : input < 2 ^ 64 := by
  have index := (List.getElem?_eq_some_iff.mp selected).1
  have count : v.inputs.length ≤ Zcash.Encoding.Fields.maxCompactSize64 := by
    cases v with
    | v1 v =>
      obtain ⟨_,_,_,_,_,_,_,_,inputs,_,_⟩ := shape
      exact inputs.length_bound
    | effectiveV2 v =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,inputs,_,_,_,_⟩ := shape
      exact inputs.length_bound
  unfold Zcash.Encoding.Fields.maxCompactSize64 at count
  omega

private theorem selected_wire_branch {sha raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx) :
    tx.Wire ∧ tx.branch < 2 ^ 64 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  unfold ScriptExecution.selected at selected
  split at selected
  · change (plan.view.transactions[j.txIndex]?).map (ScriptDigest.TxView.ofView prepared.era) = some tx at selected
    cases hit : plan.view.transactions[j.txIndex]? with
    | none => simp [hit] at selected
    | some row =>
      obtain ⟨source, _, _, _⟩ := frame.transaction_at hit
      simp only [hit, Option.map_some, Option.some.injEq] at selected
      subst tx
      refine ⟨by simpa only [ScriptDigest.TxView.Wire, ScriptDigest.TxView.supported_ofView] using source, ?_⟩
      cases row with
      | legacy =>
        change Zcash.Upgrades.Historical.branchId .sprout < 2 ^ 64
        decide
      | v3 | v4 =>
        change Zcash.Upgrades.Historical.branchId prepared.era < 2 ^ 64
        cases prepared.era <;> decide
      | v5 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
      | v6 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
  · contradiction

private theorem input_bounded {tx : ScriptDigest.TxView} (wire : tx.Wire)
    {input : Nat} {w : Zcash.Transaction.Transparent.Wire.InputView}
    (selected : tx.supported.inputs[input]? = some w) : input < 2 ^ 64 := by
  have index := (List.getElem?_eq_some_iff.mp selected).1
  cases tx with
  | sprout v => exact sprout_input_bounded wire selected
  | zip v branch =>
    cases v with
    | v3 v =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,inputs,_,_,_,_,_,_⟩ := wire
      have count := inputs.length_bound
      change input < v.inputs.length at index
      unfold Zcash.Encoding.Fields.maxCompactSize64 at count
      omega
    | v4 v =>
      obtain ⟨_,_,_,_,_,_,body⟩ := wire
      obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_,_,_,_,_,_,_,_⟩ := body
      have count := inputs.length_bound
      change input < v.inputs.length at index
      unfold Zcash.Encoding.Fields.maxCompactSize64 at count
      omega
  | v5 v =>
    obtain ⟨_,_,_,_,_,_,body⟩ := wire
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    have count := inputs.length_bound
    change input < v.inputs.length at index
    unfold Zcash.Encoding.Fields.maxCompactSize64 at count
    omega
  | v6 v =>
    obtain ⟨_,_,_,front,_,_,_⟩ := wire
    obtain ⟨_,_,_,_,_,body⟩ := front
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    have count := inputs.length_bound
    change input < v.common.inputs.length at index
    unfold Zcash.Encoding.Fields.maxCompactSize64 at count
    omega

private theorem version_bound (tx : ScriptDigest.TxView) : ScriptExecution.version tx < 2 ^ 64 := by
  cases tx with
  | sprout v =>
    cases v with
    | v1 => change 1 < 2 ^ 64; decide
    | effectiveV2 => change 2 < 2 ^ 64; decide
  | zip v _ =>
    cases v with
    | v3 => change 3 < 2 ^ 64; decide
    | v4 => change 4 < 2 ^ 64; decide
  | v5 => change 5 < 2 ^ 64; decide
  | v6 => change 6 < 2 ^ 64; decide

/-- All actual ordinary historical VM primitives, including false verifies
and reached calls before a failing result. At HASH160 the selected local-SHA
route can instead send the associated RIPEMD160 request on the 32-byte
intermediate at the same site. -/
def OrdinaryFits (ctx : Json) : VM.Event → Prop
  | .attempt _ => True
  | .hash site algorithm input _ =>
    ScriptBackend.EventFits ctx (.hash site algorithm input .empty) ∧
      ∀ native, ScriptSha.providerRequest (.hash site algorithm input .empty) = some native →
        ScriptBackend.EventFits ctx native
  | .verify trial digest _ => ScriptBackend.EventFits ctx (.verify trial digest false)

theorem ordinary_shape {ctx : Json} {context unlock lock events verdict e}
    (bound : ScriptBackend.ContextFits ctx)
    (run : VM.Evaluation context unlock lock events verdict) (reached : e ∈ events) :
    OrdinaryFits ctx e := by
  cases e with
  | attempt => trivial
  | hash site algorithm input output =>
    obtain ⟨⟨code,pc,ordinal,opcode⟩, bytes⟩ := run.hash_shape reached
    have location : ScriptBackend.SiteFits site := ⟨code,by omega,by omega,opcode⟩
    have fit := ScriptBackend.hash_fits (algorithm := algorithm) bound location
      (Nat.le_trans bytes (by decide : 520 ≤ Batch.maxInputBytes))
    refine ⟨fit, fun native reduced => ?_⟩
    cases algorithm with
    | ripemd160 | sha1 =>
      have same := Option.some.inj reduced
      exact same ▸ fit
    | sha256 | hash256 => cases reduced
    | hash160 =>
      let intermediate := (Zcash.Primitives.Sha256.hash input).val
      have width : intermediate.size ≤ Batch.maxInputBytes :=
        Nat.le_trans (Nat.le_of_eq (Zcash.Primitives.Sha256.hash input).property) (by decide)
      have same : VM.Event.hash site .ripemd160 intermediate .empty = native := Option.some.inj reduced
      exact same ▸ ScriptBackend.hash_fits bound location width
  | verify trial digest accepted =>
    obtain ⟨⟨code,pc,ordinal,opcode⟩, sig, key, opBytes, keyBytes, der, exactTag, width⟩ :=
      run.verify_shape reached
    exact ScriptBackend.verify_fits bound
      ⟨⟨code,by omega,by omega,opcode⟩,by omega,by omega,by omega,by omega⟩ (by omega) exactTag width

private def hashTurn (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (localSha : Bool) (context : Json) (event : VM.Event) : IO VM.Event :=
  if profile.hash.isSome then ScriptBackend.owned profile context event
  else if localSha || profile.enabled then backend.callSha context event
  else backend.call context event

private def verifyTurn (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (context : Json) (trial : VM.Trial) (digest : ByteArray) : IO VM.Event :=
  if profile.verify.isSome then ScriptBackend.owned profile context (.verify trial digest false)
  else backend.call context (.verify trial digest false)

private def captureLocal (batches : ScriptTrace.Batches)
    (requests : List Batch.Request) : IO (List Batch.Reply) := do
  let replies ← ScriptBackend.Backend.localBlake requests
  batches.modify (·.push replies)
  return replies

structure TraceCells where
  batches : Array (List Reply)
  signing : Array VM.Event
  hash160 : Array VM.Event

/-- The caller chooses a frame, e.g. ownership of the three trace cells and
all unrelated live resources. Writes touch only the indicated cell. -/
structure Writes (cells : TraceCells → World → Prop) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) : Prop where
  batch : ∀ c rows s, cells c s → At (batches.modify (·.push rows)) s
    (fun _ t => cells {c with batches := c.batches.push rows} t)
  sign : ∀ c e s, cells c s → At (signing.modify (·.push e)) s
    (fun _ t => cells {c with signing := c.signing.push e} t)
  hash : ∀ c e s, cells c s → At (hash160.modify (·.push e)) s
    (fun _ t => cells {c with hash160 := c.hash160.push e} t)

/-- Only associated native payload delivery, conditional on the actual
frame bound. The checked Script primitive is not an assumption. -/
def NativeHash (live : World → Prop) (backend : ScriptBackend.Backend) (ctx : Json)
    (site : VM.Site) (alg : VM.Algorithm) (input output : ByteArray) : Prop :=
  let pending := VM.Event.hash site alg input .empty
  ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] →
  ∀ s, live s → At (ScriptBackend.nativeEventExchange backend ctx pending) s
    (fun rows t => (∃ result, rows = #[result] ∧
      ScriptBackend.decodeResult alg.width result = .ok output) ∧ live t)

def HashDelivery (live : World → Prop) (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (localSha : Bool) (ctx : Json) (site : VM.Site) (alg : VM.Algorithm) (input output : ByteArray) : Prop :=
  let pending := VM.Event.hash site alg input .empty
  let answered := VM.Event.hash site alg input output
  if profile.hash.isSome then profile.answer pending = some answered
  else if localSha || profile.enabled then
    match ScriptSha.localAnswer pending with
    | some result => result = answered
    | none => ∀ s a b, ScriptSha.providerRequest pending = some (.hash s a b .empty) →
        NativeHash live backend ctx s a b output
  else NativeHash live backend ctx site alg input output

def VerifyDelivery (live : World → Prop) (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (ctx : Json) (trial : VM.Trial) (digest : ByteArray) (accepted : Bool) : Prop :=
  let pending := VM.Event.verify trial digest false
  if profile.verify.isSome then profile.answer pending = some (.verify trial digest accepted)
  else ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] →
    Service live (ScriptBackend.nativeEventExchange backend ctx pending) #[.bool accepted]

private theorem native_hash {live backend ctx site alg input output}
    (deliver : NativeHash live backend ctx site alg input output)
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty)) :
    Service live (backend.call ctx (.hash site alg input .empty)) (.hash site alg input output) := by
  intro s hs
  obtain ⟨_, t, ran, ⟨result, rfl, decoded⟩, ht⟩ := deliver (ScriptBackend.event_fits_frames fit) s hs
  exact ⟨_, t, ScriptBackend.call_hash_complete fit ran decoded, rfl, ht⟩

private theorem sha_owned {backend : ScriptBackend.Backend} {ctx site alg input reply}
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (localAnswer : ScriptSha.localAnswer (.hash site alg input .empty) = some reply) (s : World) :
    backend.callSha ctx (.hash site alg input .empty) s = .ok reply s := by
  unfold ScriptBackend.Backend.callSha ScriptBackend.checkLocalFrame
  rw [ScriptBackend.checkEvent_fits fit, localAnswer]
  rfl

private theorem sha_residual {backend : ScriptBackend.Backend} {ctx site alg input request reply s t}
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (noLocal : ScriptSha.localAnswer (.hash site alg input .empty) = none)
    (requested : ScriptSha.providerRequest (.hash site alg input .empty) = some request)
    (ran : backend.call ctx request s = .ok reply t) :
    backend.callSha ctx (.hash site alg input .empty) s =
      .ok (ScriptSha.associate (.hash site alg input .empty) reply) t := by
  unfold ScriptBackend.Backend.callSha ScriptBackend.checkLocalFrame
  rw [ScriptBackend.checkEvent_fits fit, noLocal, requested]
  simp only [bind, pure, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    instMonadEIO._aux_13, instMonadEIO._aux_5, instMonadExceptOfEIO._aux_3,
    ExceptT.mk, EarlyReturnT.return, EarlyReturn.runK, throw, throwThe, MonadExceptOf.throw,
    EST.bind, EST.tryCatch, EST.pure, ran]

private theorem hash_service {live backend profile localSha ctx site alg input output}
    (deliver : HashDelivery live backend profile localSha ctx site alg input output)
    (fit : ScriptBackend.EventFits ctx (.hash site alg input .empty))
    (residual : ∀ q, ScriptSha.providerRequest (.hash site alg input .empty) = some q →
      ScriptBackend.EventFits ctx q) :
    Service live (hashTurn backend profile localSha ctx (.hash site alg input .empty))
      (.hash site alg input output) := by
  intro s hs
  by_cases owned : profile.hash.isSome = true
  · simp only [HashDelivery, owned, ite_true] at deliver
    exact ⟨_, s, by simpa only [hashTurn, owned, ite_true] using
      ScriptBackend.owned_complete fit deliver s, rfl, hs⟩
  by_cases sha : (localSha || profile.enabled) = true
  · simp only [HashDelivery, ite_eq_right owned, ite_eq_left sha] at deliver
    rw [hashTurn, ite_eq_right owned, ite_eq_left sha]
    cases ans : ScriptSha.localAnswer (.hash site alg input .empty) with
    | some value =>
      rw [ans] at deliver
      exact ⟨_, s, sha_owned fit (ans.trans (congrArg some deliver)) s, rfl, hs⟩
    | none =>
      rw [ans] at deliver
      have send (a : VM.Algorithm) (b : ByteArray)
          (request : ScriptSha.providerRequest (.hash site alg input .empty) = some (.hash site a b .empty))
          (associate : ScriptSha.associate (.hash site alg input .empty) (.hash site a b output) =
            .hash site alg input output) :
          At (backend.callSha ctx (.hash site alg input .empty)) s
            (fun v t => v = .hash site alg input output ∧ live t) := by
        obtain ⟨_, t, sent, rfl, ht⟩ := native_hash (deliver site a b request) (residual _ request) s hs
        exact ⟨_, t, sha_residual fit ans request sent, associate, ht⟩
      cases alg with
      | sha256 | hash256 => cases ans
      | ripemd160 => exact send .ripemd160 input rfl rfl
      | sha1 => exact send .sha1 input rfl rfl
      | hash160 => exact send .ripemd160 (Zcash.Primitives.Sha256.hash input).val rfl rfl
  · simp only [HashDelivery, ite_eq_right owned, ite_eq_right sha] at deliver
    rw [hashTurn, ite_eq_right owned, ite_eq_right sha]
    exact native_hash deliver fit s hs

private theorem verify_service {live backend profile ctx trial digest accepted}
    (deliver : VerifyDelivery live backend profile ctx trial digest accepted)
    (fit : ScriptBackend.EventFits ctx (.verify trial digest false))
    (frame : ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial digest false)]) :
    Service live (verifyTurn backend profile ctx trial digest) (.verify trial digest accepted) := by
  intro s hs
  by_cases owned : profile.verify.isSome = true
  · simp only [VerifyDelivery, owned, ite_true] at deliver
    exact ⟨_, s, by simpa only [verifyTurn, owned, ite_true] using
      ScriptBackend.owned_complete fit deliver s, rfl, hs⟩
  · simp only [VerifyDelivery, ite_eq_right owned] at deliver
    obtain ⟨_, t, sent, rfl, ht⟩ := deliver frame s hs
    exact ⟨_, t, by simpa only [verifyTurn, ite_eq_right owned] using
      ScriptBackend.call_verify_complete fit sent, rfl, ht⟩

/-- Recording runs the identical typed signing scheduler, but interprets each
local exchange as one append of its concrete ordered replies. -/
def recordBlake (requests : List Request) : StateM (Array (List Reply)) (List Reply) :=
  fun prior =>
    let rows := ConcreteBlake.exchange requests
    (rows, prior.push rows)

private def Records {α : Type} (live : Array (List Reply) → World → Prop)
    (action : IO α) (model : StateM (Array (List Reply)) α) : Prop :=
  ∀ b s, live b s → At action s (fun a t => a = (model b).1 ∧ live (model b).2 t)

private theorem Records.pure (live : Array (List Reply) → World → Prop) (a : α) :
    Records live (pure a : IO α) (pure a) := fun _ _ h => At.pure ⟨rfl, h⟩

private theorem Records.bind {live : Array (List Reply) → World → Prop} {act : IO α}
    {model : StateM (Array (List Reply)) α} {next : α → IO β}
    {sim : α → StateM (Array (List Reply)) β}
    (first : Records live act model) (rest : ∀ a, Records live (next a) (sim a)) :
    Records live (act >>= next) (model >>= sim) := by
  intro b s hs
  change At (act >>= next) s (fun a t => a = (sim (model b).1 (model b).2).1 ∧
    live (sim (model b).1 (model b).2).2 t)
  apply (first b s hs).bind
  intro a t h
  rcases h with ⟨rfl, ht⟩
  exact rest _ _ _ ht

structure RecordLaws {m : Type → Type} [Monad m]
    (Rel : {α : Type} → m α → StateM (Array (List Reply)) α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Rel (pure a) (pure a)
  bind : ∀ {α β : Type} {a : m α} {b : StateM (Array (List Reply)) α}
    {f : α → m β} {g : α → StateM (Array (List Reply)) β},
    Rel a b → (∀ v, Rel (f v) (g v)) → Rel (a >>= f) (b >>= g)

/-- The runtime's replay discriminator, evaluated on the first echoed request. -/
def Retained (requests : List Request) : Prop :=
  4 ≤ (requests.head?.bind (·.signingRequest)).getD 0

mutual
private theorem layer_request {scope : Scope} {r : Request} {work : Work}
    (mem : r ∈ (work.layer scope).requests) : r.signingRequest = scope.signingRequest := by
  cases work with
  | done => simp [Work.layer, Layer.pure] at mem
  | hash stage person leading children suffix =>
    rw [Work.layer] at mem
    split at mem
    · simp [Layer.map, Layer.ask] at mem
      subst r
      rfl
    · exact layer_children_request mem
termination_by structural work

private theorem layer_children_request {scope : Scope} {r : Request} {works : List Work}
    (mem : r ∈ (Work.layerChildren scope works).requests) :
    r.signingRequest = scope.signingRequest := by
  cases works with
  | nil => simp [Work.layerChildren, Layer.pure] at mem
  | cons work rest =>
    simp only [Work.layerChildren, Layer.cons, List.mem_append] at mem
    rcases mem with mem | mem
    · exact layer_request mem
    · exact layer_children_request mem
termination_by structural works
end

private theorem records_work {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (scope : Scope) (tag : 4 ≤ scope.signingRequest.getD 0) (limit fuel : Nat) (work : Work) :
    rel (runWorkM exchange scope limit fuel work) (runWorkM recordBlake scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> exact law.pure _
  | succ fuel ih =>
    cases work with
    | done => exact law.pure _
    | hash stage person leading children suffix =>
      rw [runWorkM, runWorkM]
      dsimp only
      generalize eq : (Work.hash stage person leading children suffix).layer scope = layer
      cases planned : Batch.planWithin layer.requests limit with
      | error => exact law.pure _
      | ok requests =>
        cases requests with
        | nil => exact law.pure _
        | cons head tail =>
          have same : layer.requests = head :: tail := by
            unfold Batch.planWithin at planned
            split at planned
            · exact Except.ok.inj planned
            · cases planned
          have hit : head ∈ (Work.layer scope (.hash stage person leading children suffix)).requests := by
            rw [eq, same]
            exact List.mem_cons_self
          have retained : Retained (head :: tail) := by
            change 4 ≤ head.signingRequest.getD 0
            rwa [layer_request hit]
          apply law.bind (turn (head :: tail) retained)
          intro replies
          cases Batch.check (head :: tail) replies with
          | error => exact law.pure _
          | ok digests =>
            dsimp only
            cases layer.fill digests with
            | none => exact law.pure _
            | some fill =>
              obtain ⟨remainder, leftover⟩ := fill
              cases leftover with
              | nil => exact ih remainder
              | cons => exact law.pure _

private theorem records_zip {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job occurrence ordinal : Nat) (tag : 4 ≤ ordinal) (view : ScriptZip.View) (ctx : Context) :
    rel (ScriptZip.digestM exchange job occurrence ordinal view ctx)
      (ScriptZip.digestM recordBlake job occurrence ordinal view ctx) := by
  unfold ScriptZip.digestM
  split
  · exact law.pure _
  · rename_i plan planned
    unfold ScriptZip.runPlanM
    dsimp only
    generalize eq : ScriptZip.componentRequests job occurrence ordinal view ctx plan = rs
    have components : rel (Staged.exchangeNonemptyM exchange rs)
        (Staged.exchangeNonemptyM recordBlake rs) := by
      cases rs with
      | nil => exact law.pure _
      | cons head tail =>
        have hit : head ∈ ScriptZip.componentRequests job occurrence ordinal view ctx plan := by
          rw [eq]
          exact List.mem_cons_self
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hit
        exact turn _ tag
    apply law.bind components
    intro replies
    cases Batch.check rs replies with
    | error => exact law.pure _
    | ok digests =>
      dsimp only
      cases plan.finalMessage digests with
      | none => exact law.pure _
      | some msg =>
        apply law.bind (turn [ScriptZip.finalRequest job occurrence ordinal view ctx plan msg] tag)
        intro reply
        cases Batch.check [ScriptZip.finalRequest job occurrence ordinal view ctx plan msg] reply with
        | error => exact law.pure _
        | ok ds =>
          cases ds with
          | nil => exact law.pure _
          | cons d more => cases more <;> exact law.pure _

theorem records_message {m : Type → Type} [Monad m] {rel} (law : RecordLaws (m := m) rel)
    {exchange} (turn : ∀ requests, Retained requests → rel (exchange requests) (recordBlake requests))
    (job occurrence : Nat) (tx : ScriptDigest.TxView) (previous : List Output)
    (input ordinal : Nat) (trial : VM.Trial) :
    rel (ScriptDigest.messageM exchange job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  unfold ScriptDigest.messageM
  split
  · exact law.pure _
  · exact law.pure _
  · exact law.bind (records_zip law turn job occurrence (ScriptDigest.signingRequest input ordinal)
      (by unfold ScriptDigest.signingRequest; omega) _ _) (fun _ => law.pure _)
  · apply law.bind (records_work law turn _ ?_ _ _ _) (fun _ => law.pure _)
    change 4 ≤ ScriptDigest.signingRequest input ordinal
    unfold ScriptDigest.signingRequest
    omega

private def AppendRecord {α : Type} (first second : StateM (Array (List Reply)) α) : Prop :=
  ∀ prior b, first (prior ++ b) = ((second b).1, prior ++ (second b).2)

private theorem appendRecord_laws : RecordLaws AppendRecord := by
  constructor
  · intro _ _ _ _
    rfl
  · intro α β a b f g first rest p s
    change f (a (p ++ s)).1 (a (p ++ s)).2 =
      ((g (b s).1 (b s).2).1, p ++ (g (b s).1 (b s).2).2)
    rw [first p s]
    exact rest _ _ _

private theorem appendRecord_message (job occurrence input ordinal : Nat) (tx : ScriptDigest.TxView)
    (previous : List Output) (trial : VM.Trial) :
    AppendRecord (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  apply records_message appendRecord_laws
  intro requests _ prior b
  simp only [recordBlake, Array.push_eq_append, Array.append_assoc]

private theorem records_local {cells batches signing hash160} (writes : Writes cells batches signing hash160)
    (c : TraceCells) (job occurrence : Nat) (tx : ScriptDigest.TxView) (previous : List Output)
    (input ordinal : Nat) (trial : VM.Trial) :
    Records (fun b => cells {c with batches := b})
      (ScriptDigest.messageM (captureLocal batches) job occurrence tx previous input ordinal trial)
      (ScriptDigest.messageM recordBlake job occurrence tx previous input ordinal trial) := by
  apply records_message (rel := Records (fun b => cells {c with batches := b}))
    ⟨Records.pure _, Records.bind⟩
  intro requests _ b s hs
  unfold captureLocal ScriptBackend.Backend.localBlake
  obtain ⟨_, t, pushed, ht⟩ := writes.batch {c with batches := b} (ConcreteBlake.exchange requests) s hs
  exact ⟨_, t, bind_run rfl (bind_run pushed rfl), rfl, ht⟩

def context (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input ordinal : Nat) : Json :=
  eventContext (origin j) job j.txIndex
    (ScriptExecution.version tx) tx.branch input ordinal

private def pendingAnswer (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (job : Nat) (j : Job) (tx : ScriptDigest.TxView)
    (input : Nat) (profile : ScriptLocal.Profile) (localSha : Bool) (ordinal : Nat) (event : VM.Event) : IO VM.Event :=
  ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
    (origin j) ordinal event true localSha (some hash160) profile

def retainHash (profile : ScriptLocal.Profile) (localSha : Bool) (e : VM.Event) (c : TraceCells) : TraceCells :=
  match e with
  | .hash _ alg .. => if (localSha || profile.enabled) && alg == .hash160 then {c with hash160 := c.hash160.push e} else c
  | _ => c

def verifyRecord (trial : VM.Trial) (digest : ByteArray) (c : TraceCells)
    (stage : Except ScriptDigest.Error ScriptDigest.Demand × Array (List Reply)) : TraceCells :=
  let c := {c with batches := stage.2}
  match stage.1 with
  | .ok (.sha256d bytes) => {c with signing := c.signing.push (.hash trial.candidate.site .hash256 bytes digest)}
  | _ => c

def recordEvent (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (ordinal : Nat) (e : VM.Event) (c : TraceCells) : TraceCells :=
  match e with
  | .attempt _ => c
  | .hash .. => retainHash profile localSha e c
  | .verify trial digest _ =>
    verifyRecord trial digest c
      (ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input ordinal trial c.batches)

/-- Exact append-order of all three trace cells. Signing hashes are not VM
events, and HASH160 diagnostics are retained only in the selected SHA route. -/
def record (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) : Nat → List VM.Event → TraceCells → TraceCells
  | _, [], c => c
  | ordinal, e :: tail, c =>
    record job j tx input profile localSha (ordinal + 1) tail (recordEvent job j tx input profile localSha ordinal e c)

private def TraceCells.append (prior rest : TraceCells) : TraceCells :=
  ⟨prior.batches ++ rest.batches, prior.signing ++ rest.signing, prior.hash160 ++ rest.hash160⟩

private theorem recordEvent_append (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (i : Nat) (e : VM.Event) (prior rest : TraceCells) :
    recordEvent job j tx input profile localSha i e (prior.append rest) =
      prior.append (recordEvent job j tx input profile localSha i e rest) := by
  cases e with
  | attempt => rfl
  | hash site algorithm bytes output =>
    simp only [recordEvent, retainHash]
    split <;> simp only [TraceCells.append, Array.push_eq_append, Array.append_assoc]
  | verify trial digest accepted =>
    unfold recordEvent
    dsimp only [TraceCells.append]
    rw [appendRecord_message job j.txIndex input i tx j.previousOutputs trial prior.batches rest.batches]
    generalize ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input i trial rest.batches = stage
    dsimp only [verifyRecord]
    split <;> simp only [Array.push_eq_append, Array.append_assoc]

private theorem record_append_state (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (i : Nat) (events : List VM.Event) (prior rest : TraceCells) :
    record job j tx input profile localSha i events (prior.append rest) =
      prior.append (record job j tx input profile localSha i events rest) := by
  induction events generalizing i rest with
  | nil => rfl
  | cons e events ih =>
    rw [record, record, recordEvent_append]
    exact ih _ _

/-- Prefixing capture state does not change any requests or replies;
the input appends exactly the suffix it produces on empty cells. -/
theorem record_append (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (i : Nat) (events : List VM.Event)
    (rs : Array (List Reply)) (ss hs : Array VM.Event) :
    record job j tx input profile localSha i events ⟨rs, ss, hs⟩ =
      let empty := record job j tx input profile localSha i events ⟨#[], #[], #[]⟩
      ⟨rs ++ empty.batches, ss ++ empty.signing, hs ++ empty.hash160⟩ := by
  simpa only [TraceCells.append, Array.append_empty] using
    record_append_state job j tx input profile localSha i events ⟨rs, ss, hs⟩ ⟨#[], #[], #[]⟩

/-- Pure source evidence: the VM path is independent of native transport or
successful execution of any ScriptTrace action. -/
structure Source (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (events : List VM.Event) (verdict : Except VM.Failure Unit) : Prop where
  block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection
  shape : SourceBlockShape projection.block
  selected : ScriptExecution.selected projection prepared j = some tx
  inputSite : tx.supported.inputs[input]? = some wire
  spent : j.previousOutputs[input]? = some coin
  evaluation : VM.Evaluation (ScriptExecution.context tx input wire)
    (wire.scriptSig.extract tx.bytes) coin.scriptPubKey events verdict
  primitive : ∀ event ∈ events, VM.Meaning prim event
  message : ∀ trial digest accepted, VM.Event.verify trial digest accepted ∈ events →
    ScriptDigest.DigestSpec Model.hash prim tx j.previousOutputs input trial digest
  resolution : ∃ initial, UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared ∧
    ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output
  resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs
  jobBound : job < 2 ^ 64
  heightBound : j.height < 2 ^ 64
  profileOwner : ∃ profile : Zcash.Primitives.Sha256.Digest,
    j.profileSha256 = Protocol.hexOfBytes profile.val

theorem Source.previous {sha raw projection prepared prim job j tx input wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict) :
    ∀ o ∈ j.previousOutputs, o.scriptPubKey.size ≤ 10000 := by
  obtain ⟨_, resolved, spendable⟩ := source.resolution
  exact ScriptSigningCapacity.selected_previous_scripts resolved source.resolvedContext spendable

theorem Source.ofHistory {sha raw projection prepared prim job j tx input wire coin events verdict}
    {primitives blocks parent receivedAt}
    (history : CheckedHistory.ExecutionHistory Model.hash primitives blocks parent)
    (preparedOk : prepareBlock parent projection.block receivedAt = .ok prepared)
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (inputSite : tx.supported.inputs[input]? = some wire)
    (spent : j.previousOutputs[input]? = some coin)
    (evaluation : VM.Evaluation (ScriptExecution.context tx input wire)
      (wire.scriptSig.extract tx.bytes) coin.scriptPubKey events verdict)
    (primitive : ∀ event ∈ events, VM.Meaning prim event)
    (message : ∀ trial digest accepted, VM.Event.verify trial digest accepted ∈ events →
      ScriptDigest.DigestSpec Model.hash prim tx j.previousOutputs input trial digest)
    (resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (jobBound : job < 2 ^ 64) (heightBound : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    Source sha raw projection prepared prim job j tx input wire coin events verdict := by
  have inherited : prepared.before = parent := by
    exact (prepareBlock_success_binding parent projection.block receivedAt prepared preparedOk).1
  have resolved := UtxoProvenance.checked_prepared_spendable history preparedOk
  rw [← inherited] at resolved
  exact ⟨block, shape, selected, inputSite, spent, evaluation, primitive, message, resolved,
    resolvedContext, jobBound, heightBound, profile, profileOwner⟩

theorem Source.ofInputSource {sha raw projection prepared prim job j tx input wire coin events}
    {primitives blocks parent receivedAt}
    (history : CheckedHistory.ExecutionHistory Model.hash primitives blocks parent)
    (preparedOk : prepareBlock parent projection.block receivedAt = .ok prepared)
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (execution : ScriptExecution.InputSource Model.hash prim tx j.previousOutputs input wire coin events)
    (resolvedContext : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (jobBound : job < 2 ^ 64) (heightBound : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    Source sha raw projection prepared prim job j tx input wire coin events (.ok ()) :=
  Source.ofHistory history preparedOk block shape selected execution.selected execution.spent
    execution.evaluated execution.primitive execution.message resolvedContext jobBound heightBound profile profileOwner

/-- All services are on pending primitives, not on the reached callback.
In particular, the extra Sprout SHA exchange is neither a VM event nor a
BLAKE stage, and the rest of the verify turn is not assumed to complete. -/
structure Turns (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (events : List VM.Event) : Prop where
  hash : ∀ i site algorithm bytes output, events[i]? = some (.hash site algorithm bytes output) →
    ∀ c, HashDelivery (cells c) backend profile localSha (context job j tx input i) site algorithm bytes output
  verify : ∀ i trial digest accepted, events[i]? = some (.verify trial digest accepted) →
    ∀ c, VerifyDelivery (cells c) backend profile (context job j tx input i) trial digest accepted
  sign : ∀ i trial digest accepted bytes, events[i]? = some (.verify trial digest accepted) →
    ScriptDigest.plan tx j.previousOutputs input trial = .ok (.sprout bytes) →
    ∀ c, HashDelivery (cells c) backend profile localSha
      ((context job j tx input i).setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate)))
      trial.candidate.site .hash256 bytes digest

/-- The selected input's service packages original-source facts, physical
primitive delivery and local writes; no field supplies VM/callback success. -/
structure HistoricalRunService (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event)) (job : Nat) (j : Job)
    (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile) (localSha : Bool)
    (events : List VM.Event) (verdict : Except VM.Failure Unit) : Prop where
  source : ∃ sha raw projection prepared prim, Source sha raw projection prepared prim job j tx input wire coin events verdict
  turns : Turns cells backend job j tx input profile localSha events
  writes : Writes cells batches signing hash160

abbrev HistoricalVMService (cells : TraceCells → World → Prop) (backend : ScriptBackend.Backend)
    (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event)) (job : Nat) (j : Job)
    (tx : ScriptDigest.TxView) (input : Nat) (wire : InputView) (coin : Output)
    (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile) (localSha : Bool) (events : List VM.Event) :=
  HistoricalRunService cells backend batches signing job j tx input wire coin hash160 profile localSha events (.ok ())

private theorem sprout_plan_only {tx : ScriptDigest.TxView} {previous input trial bytes}
    (demand : ScriptDigest.message Model.hash tx previous input trial = .ok (.sha256d bytes)) :
    ScriptDigest.plan tx previous input trial = .ok (.sprout bytes) := by
  cases planned : ScriptDigest.plan tx previous input trial with
  | error => simp [ScriptDigest.message, planned, bind, Except.bind] at demand
  | ok plan =>
    cases plan with
    | sprout found => simpa [ScriptDigest.message, planned, bind, Except.bind, pure, Except.pure] using demand
    | zip v ctx =>
      cases h : ScriptZip.digest Model.hash v ctx <;>
        simp [ScriptDigest.message, planned, h, bind, Except.bind, pure, Except.pure, Except.mapError] at demand
    | modern node =>
      simp [ScriptDigest.message, planned, bind, Except.bind, pure, Except.pure] at demand

private theorem sprout_view {tx : ScriptDigest.TxView} {previous input trial bytes}
    (plan : ScriptDigest.plan tx previous input trial = .ok (.sprout bytes)) :
    ∃ v, tx = .sprout v := by
  unfold ScriptDigest.plan at plan
  split at plan
  · contradiction
  · split at plan
    · exact ⟨_, rfl⟩
    · split at plan <;> cases plan
    · rename_i v
      cases h : V5.tree v (ScriptDigest.context previous input trial) <;>
        simp [h, Except.map, Except.mapError] at plan
    · rename_i v
      cases h : V6.tree v (ScriptDigest.context previous input trial) <;>
        simp [h, Except.map, Except.mapError] at plan

private theorem Source.contexts
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (hit : events[i]? = some e) :
    ScriptBackend.ContextFits (context job j tx input i) ∧
      ∀ {trial digest accepted}, e = .verify trial digest accepted →
        ScriptBackend.ContextFits ((context job j tx input i).setObjVal! "trial"
          (ScriptBackend.eventJson (.attempt trial.candidate))) := by
  obtain ⟨p, hp⟩ := source.profileOwner
  obtain ⟨_, _, occurrence⟩ := ScriptSigningCapacity.selected_extent source.block source.shape source.selected
  obtain ⟨wireSpec, branch⟩ := selected_wire_branch source.block source.selected
  have inputBound := input_bounded wireSpec source.inputSite
  have ordinal := ScriptSigningOrdinals.event_ordinal source.evaluation hit
  have ordinalBound : i < 2 ^ 64 := by omega
  have owner := origin_bound j source.heightBound p.property hp
  refine ⟨event_context owner source.jobBound occurrence (version_bound tx) branch inputBound ordinalBound, ?_⟩
  rintro trial digest accepted rfl
  exact signing_context (source.evaluation.verify_shape (List.mem_of_getElem? hit)) owner
    source.jobBound occurrence (version_bound tx) branch inputBound ordinalBound

private theorem signing_fit {v : Zcash.Transaction.Legacy.View} {previous input trial digest prim}
    {ctx : Json} (context : ScriptBackend.ContextFits ctx)
    (wire : (ScriptDigest.TxView.sprout v).Wire)
    (rawSize : (ScriptDigest.TxView.sprout v).bytes.size ≤ 2000000)
    (source : ScriptDigest.DigestSpec Model.hash prim (.sprout v) previous input trial digest)
    (evaluation : VM.Evaluation c unlock lock events verdict)
    (reached : VM.Event.verify trial digest accepted ∈ events) {bytes}
    (plan : ScriptDigest.plan (.sprout v) previous input trial = .ok (.sprout bytes)) :
    ScriptBackend.EventFits ctx (.hash trial.candidate.site .hash256 bytes .empty) := by
  obtain ⟨suffix, coin, sourceBytes, resolved, codeSize, preimage, _⟩ := source
  have scriptSize : (Sprout.selectedScript (ScriptDigest.target 0 input trial coin)).size ≤ 10000 := codeSize
  have built : Sprout.preimage v (ScriptDigest.target 0 input trial coin) = .ok sourceBytes :=
    (Sprout.preimage_iff (Sprout.bounds_of_wire_script_limit wire scriptSize)).mpr preimage
  have selected : ScriptDigest.plan (.sprout v) previous input trial = .ok (.sprout sourceBytes) := by
    simp [ScriptDigest.plan, suffix, resolved, codeSize, built, Except.map, Except.mapError]
  have same := ScriptDigest.Plan.sprout.inj (Except.ok.inj (plan.symm.trans selected))
  subst sourceBytes
  have fit := sprout_preimage_fits wire rawSize scriptSize preimage
  obtain ⟨⟨program, pc, ordinalBound, opcode⟩, _, _, _, _, _, _, _⟩ := evaluation.verify_shape reached
  exact ScriptBackend.hash_fits context ⟨program, by omega, by omega, opcode⟩ fit

private theorem hash_step {cells backend batches signing hash160 job j tx input profile localSha}
    {sha raw projection prepared prim wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (turns : Turns cells backend job j tx input profile localSha events)
    (writes : Writes cells batches signing hash160)
    {i site alg bytes output} (hit : events[i]? = some (.hash site alg bytes output))
    (c : TraceCells) {s} (hs : cells c s) :
    At (pendingAnswer backend batches signing hash160 job j tx input profile localSha i (.hash site alg bytes .empty))
      s (fun a t => a = .hash site alg bytes output ∧
        cells (recordEvent job j tx input profile localSha i (.hash site alg bytes output) c) t) := by
  obtain ⟨fit, residual⟩ := ordinary_shape (source.contexts hit).1 source.evaluation (List.mem_of_getElem? hit)
  have callback : pendingAnswer backend batches signing hash160 job j tx input profile localSha i
      (.hash site alg bytes .empty) = (do
        let reply ← hashTurn backend profile localSha (context job j tx input i) (.hash site alg bytes .empty)
        if (localSha || profile.enabled) && alg == .hash160 then hash160.modify (·.push reply)
        return reply) := by
    unfold pendingAnswer ScriptTrace.answer hashTurn context eventContext
    by_cases owned : profile.hash.isSome = true <;>
      by_cases useSha : (localSha || profile.enabled) = true <;>
        cases alg <;> simp [owned, useSha]
  rw [callback]
  apply (hash_service (turns.hash i site alg bytes output hit c) fit residual s hs).bind
  rintro _ u ⟨rfl, hu⟩
  simp only [recordEvent, retainHash]
  by_cases keep : ((localSha || profile.enabled) && alg == .hash160) = true
  · rw [ite_eq_left keep, ite_eq_left keep]
    exact (writes.hash c _ u hu).bind (fun _ _ h => At.pure ⟨rfl, h⟩)
  · rw [ite_eq_right keep, ite_eq_right keep]
    exact At.pure ⟨rfl, hu⟩

private theorem verify_step {cells backend batches signing hash160 job j tx input profile localSha}
    {sha raw projection prepared prim wire coin events verdict}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (turns : Turns cells backend job j tx input profile localSha events)
    (writes : Writes cells batches signing hash160)
    {i trial digest accepted} (hit : events[i]? = some (.verify trial digest accepted))
    (c : TraceCells) {s} (hs : cells c s) :
    At (pendingAnswer backend batches signing hash160 job j tx input profile localSha i (.verify trial .empty false))
      s (fun a t => a = .verify trial digest accepted ∧
        cells (recordEvent job j tx input profile localSha i (.verify trial digest accepted) c) t) := by
  have ⟨ctxFits, signCtxFits⟩ := source.contexts hit
  have reached := List.mem_of_getElem? hit
  have fit : ScriptBackend.EventFits (context job j tx input i) (.verify trial digest false) :=
    ordinary_shape ctxFits source.evaluation reached
  obtain ⟨wireSpec, rawSize, occurrence⟩ :=
    ScriptSigningCapacity.selected_extent source.block source.shape source.selected
  have meaning := source.message trial digest accepted reached
  obtain ⟨demand, pureDemand, sameDigest⟩ := historical_trial wireSpec meaning job j.txIndex i
  let staged := ScriptDigest.messageM recordBlake job j.txIndex tx j.previousOutputs input i trial c.batches
  have tracked := records_local writes c job j.txIndex tx j.previousOutputs input i trial c.batches s hs
  have localService : ScriptBlakeSchedule.ExchangeReady ConcreteBlake.exchange (captureLocal batches)
      (fun w => ∃ c, cells c w) := by
    intro requests _ w ready
    obtain ⟨c, hc⟩ := ready
    obtain ⟨_, t, pushed, ht⟩ := writes.batch c (ConcreteBlake.exchange requests) w hc
    exact ⟨t, bind_run rfl (bind_run pushed rfl), _, ht⟩
  obtain ⟨u, computed, _⟩ := ScriptSigningCapacity.message_reached Model.hash ConcreteBlake.exchange
    ConcreteBlake.exchange_truth (captureLocal batches) localService wireSpec rawSize source.inputSite
    source.evaluation hit source.previous source.jobBound occurrence (show ∃ c, cells c s from ⟨c, hs⟩)
  rw [pureDemand] at computed
  obtain ⟨a, t, ran, equal, ht⟩ := tracked
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (ran.symm.trans computed)
  have recorded : Except.ok demand = staged.1 := equal
  let ctx := context job j tx input i
  cases demand with
  | ready typed =>
    have eq : typed.val = digest := sameDigest
    have callback : pendingAnswer backend batches signing hash160 job j tx input profile localSha i
        (.verify trial .empty false) s = verifyTurn backend profile ctx trial typed.val t := by
      unfold pendingAnswer ScriptTrace.answer
      change EST.bind (ScriptDigest.messageM (captureLocal batches) job j.txIndex tx j.previousOutputs input i trial)
        _ s = _
      refine (bind_stage computed).trans ?_
      rfl
    unfold At
    rw [callback, eq]
    have delivered := verify_service (turns.verify i trial digest accepted hit {c with batches := staged.2}) fit
      (ScriptBackend.event_fits_frames fit) t ht
    change ∃ a v, verifyTurn backend profile ctx trial digest t = .ok a v ∧
      a = .verify trial digest accepted ∧ cells (verifyRecord trial digest c staged) v
    simpa only [At, verifyRecord, ← recorded] using delivered
  | sha256d bytes =>
    have plan := sprout_plan_only (by simpa only [historical_local_plan] using pureDemand)
    obtain ⟨v, h⟩ := sprout_view plan
    let signingCtx := ctx.setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate))
    have signingFit : ScriptBackend.EventFits signingCtx (.hash trial.candidate.site .hash256 bytes .empty) := by
      subst tx
      exact signing_fit (signCtxFits rfl) wireSpec rawSize meaning source.evaluation reached plan
    have sign := hash_service (turns.sign i trial digest accepted bytes hit plan {c with batches := staged.2})
      signingFit (fun _ impossible => by cases impossible)
    have callback : pendingAnswer backend batches signing hash160 job j tx input profile localSha i
        (.verify trial .empty false) s =
        (do
          let reply ← hashTurn backend profile localSha signingCtx (.hash trial.candidate.site .hash256 bytes .empty)
          let .hash _ _ _ msg := reply | throw (IO.userError "script-backend protocol: signing hash")
          signing.modify (·.push reply)
          verifyTurn backend profile ctx trial msg) t := by
      unfold pendingAnswer ScriptTrace.answer
      change EST.bind (ScriptDigest.messageM (captureLocal batches) job j.txIndex tx j.previousOutputs input i trial)
        _ s = _
      refine (bind_stage computed).trans ?_
      unfold verifyTurn hashTurn signingCtx ctx context eventContext
      by_cases owned : profile.hash.isSome = true <;>
        by_cases shaRoute : (localSha || profile.enabled) = true <;>
          simp only [owned, shaRoute, ite_eq_left] <;> rfl
    unfold At
    rw [callback]
    obtain ⟨reply, n, delivered, equal, hn⟩ := sign t ht
    subst reply
    obtain ⟨_, v, written, hv⟩ := writes.sign {c with batches := staged.2}
      (.hash trial.candidate.site .hash256 bytes digest) n hn
    obtain ⟨out, last, verified, eq, done⟩ := verify_service
      (turns.verify i trial digest accepted hit
        {c with batches := staged.2, signing := c.signing.push (.hash trial.candidate.site .hash256 bytes digest)})
      fit (ScriptBackend.event_fits_frames fit) v hv
    refine ⟨out, last, bind_run delivered (bind_run written verified), eq, ?_⟩
    change cells (verifyRecord trial digest c staged) last
    simpa only [verifyRecord, ← recorded] using done

private def DriveReplies (cells : TraceCells → World → Prop) (call : Nat → VM.Event → IO VM.Event)
    (step : Nat → VM.Event → TraceCells → TraceCells) (i : Nat) (e : VM.Event) : Prop :=
  match e with
  | .attempt _ => ∀ c, step i e c = c
  | .hash site alg input _ => ∀ c s, cells c s →
      At (call i (.hash site alg input .empty)) s
        (fun a t => a = e ∧ cells (step i e c) t)
  | .verify trial _ _ => ∀ c s, cells c s →
      At (call i (.verify trial .empty false)) s
        (fun a t => a = e ∧ cells (step i e c) t)

private theorem drive_reached {cells call step plan events result} (path : VM.Runs plan events result)
    (prior : Array VM.Event) (c : TraceCells) {s} (hs : cells c s)
    (replies : ∀ i e, events[i]? = some e → DriveReplies cells call step (prior.size + i) e) :
    At (ScriptTrace.drive call plan prior) s
      (fun a t => a = (prior.toList ++ events, result) ∧
        cells ((events.zipIdx prior.size).foldl (fun c e => step e.2 e.1 c) c) t) := by
  induction path generalizing prior c s with
  | done => exact At.pure ⟨by simp, hs⟩
  | attempt rest ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [List.zipIdx_cons, List.foldl_cons, DriveReplies, Nat.add_zero] at *
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append, head] using
      ih (prior.push _) c hs (fun i e hit => by
        simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)
  | hash _ _ ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [DriveReplies, Nat.add_zero] at head
    apply (head c s hs).bind
    rintro _ u ⟨rfl, hu⟩
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append,
      List.zipIdx_cons, List.foldl_cons] using ih (prior.push _) _ hu (fun i e hit => by
      simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)
  | verify _ _ ih =>
    rw [ScriptTrace.drive]
    have head := replies 0 _ rfl
    simp only [DriveReplies, Nat.add_zero] at head
    apply (head c s hs).bind
    rintro _ u ⟨rfl, hu⟩
    simpa only [Array.toList_push, Array.size_push, List.append_assoc, List.singleton_append,
      List.zipIdx_cons, List.foldl_cons] using ih (prior.push _) _ hu (fun i e hit => by
      simpa only [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using replies (i+1) e hit)

private theorem record_zipIdx (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (i : Nat) (events : List VM.Event) (c : TraceCells) :
    (events.zipIdx i).foldl (fun c e => recordEvent job j tx input profile localSha e.2 e.1 c) c =
      record job j tx input profile localSha i events c := by
  induction events generalizing i c with
  | nil => rfl
  | cons e events ih =>
    simpa only [List.zipIdx_cons, List.foldl_cons, record] using
      ih (i + 1) (recordEvent job j tx input profile localSha i e c)

theorem HistoricalRunService.runAt {cells backend batches signing job j tx input wire coin hash160 profile localSha events verdict}
    (service : HistoricalRunService cells backend batches signing job j tx input wire coin hash160 profile localSha events verdict)
    (c : TraceCells) {s} (start : cells c s) :
    At (ScriptTrace.drive (fun ordinal event =>
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input
        (origin j) ordinal event true localSha (some hash160) profile)
      (ScriptExecution.program tx input wire coin)) s
      (fun a t => a = (events, verdict) ∧ cells (record job j tx input profile localSha 0 events c) t) := by
  obtain ⟨_, _, _, _, _, source⟩ := service.source
  have path : VM.Runs (ScriptExecution.program tx input wire coin) events verdict :=
    (VM.execute_iff _ _ _ _ _).mpr source.evaluation
  have turns (i e) (hit : events[i]? = some e) :
      DriveReplies cells (pendingAnswer backend batches signing hash160 job j tx input profile localSha)
        (recordEvent job j tx input profile localSha) i e := by
    cases e with
    | attempt => exact fun _ => rfl
    | hash => exact fun c _ hs => hash_step source service.turns service.writes hit c hs
    | verify => exact fun c _ hs => verify_step source service.turns service.writes hit c hs
  rw [← record_zipIdx job j tx input profile localSha 0 events c]
  have reached := drive_reached (call := pendingAnswer backend batches signing hash160 job j tx input profile localSha)
    path #[] c start (fun i e hit => by simpa only [Array.size_empty, Nat.zero_add] using turns i e hit)
  unfold pendingAnswer at reached
  simpa only [Array.size_empty, Array.toList_empty, List.nil_append] using reached

/-- The expected per-input writes are computed from the reached source path,
including the real ordered BLAKE schedule and the separate Sprout SHA event. -/
def DriveOutput.ofEvents (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (localSha : Bool) (events : List VM.Event) (verdict : Except VM.Failure Unit) : DriveOutput :=
  let endCells := record job j tx input profile localSha 0 events ⟨#[], #[], #[]⟩
  ⟨events, verdict, endCells.signing, endCells.batches, endCells.hash160⟩

def VMFact (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (profile : ScriptLocal.Profile) (localSha : Bool) : DriveFact :=
  fun j tx i wire coin out => ∃ events verdict,
    Source sha raw projection prepared prim job j tx i wire coin events verdict ∧
      out = DriveOutput.ofEvents job j tx i profile localSha events verdict

theorem VMFact.ofSource
    (source : Source sha raw projection prepared prim job j tx i wire coin events verdict) :
    VMFact sha raw projection prepared prim job profile localSha j tx i wire coin
      (DriveOutput.ofEvents job j tx i profile localSha events verdict) := ⟨events, verdict, source, rfl⟩

def TraceHolds (cells : HistoricalCaptureCells live) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (c : TraceCells) (s : World) : Prop :=
  cells.Holds .replies batches c.batches s ∧ cells.Holds .events signing c.signing s ∧
    cells.Holds .events hash160 c.hash160 s ∧ live s

theorem TraceHolds.writes (cells : HistoricalCaptureCells live) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (separate : signing ≠ hash160) :
    Writes (TraceHolds cells batches signing hash160) batches signing hash160 := by
  constructor
  · intro c rs s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .replies batches c.batches (·.push rs) batch ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨h, frame .events _ _ (Or.inl (by decide)) sign,
        frame .events _ _ (Or.inl (by decide)) hashed, ht⟩)
  · intro c e s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .events signing c.signing (·.push e) sign ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨frame .replies _ _ (Or.inl (by decide)) batch, h,
        frame .events _ _ (Or.inr (fun eq => separate (eq_of_heq eq).symm)) hashed, ht⟩)
  · intro c e s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .events hash160 c.hash160 (·.push e) hashed ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨frame .replies _ _ (Or.inl (by decide)) batch,
        frame .events _ _ (Or.inr (fun eq => separate (eq_of_heq eq))) sign, h, ht⟩)

/-- Provider and cell delivery for the concrete prefix. Native turns remain
conditional on their independently derived schema bounds in `Turns`. -/
structure PrimitiveDelivery (cells : HistoricalCaptureCells live)
    (backend : ScriptBackend.Backend) (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (profile : ScriptLocal.Profile) (localSha : Bool) : Prop where
  turns : ∀ {j tx i wire coin events verdict},
    Source sha raw projection prepared prim job j tx i wire coin events verdict →
    ∀ batches signing hash160, signing ≠ hash160 →
      Turns (TraceHolds cells batches signing hash160) backend job j tx i profile localSha events

theorem DriveApplication.ofVM {live : World → Prop} {cells : HistoricalCaptureCells live}
    (delivery : PrimitiveDelivery cells backend sha raw projection prepared prim job profile localSha) :
    DriveApplication live cells job projection prepared profile
      (VMFact sha raw projection prepared prim job profile localSha) backend true localSha := by
  intro j tx selected admitted i wire coin out spentWire spentCoin fact batches signing hash160 rs hs s
    fresh batchAt signingAt hashAt ready
  obtain ⟨events, verdict, source, rfl⟩ := fact
  let run : HistoricalRunService (TraceHolds cells batches signing hash160) backend batches signing job j
      tx i wire coin hash160 profile localSha events verdict :=
    ⟨⟨sha, raw, projection, prepared, prim, source⟩, delivery.turns source batches signing hash160 fresh,
      TraceHolds.writes cells batches signing hash160 fresh⟩
  refine (run.runAt ⟨rs, #[], hs⟩ ⟨batchAt, signingAt, hashAt, ready⟩).weaken ?_
  intro value t ⟨valueEq, state⟩
  rw [record_append] at state
  simpa only [TraceHolds, DriveOutput.ofEvents, Array.empty_append] using And.intro valueEq state

/-- Assemble the original capture service from the ordered selected source
and primitive delivery. `CaptureService.capture` then runs the actual
`captureWithOrigins`, not a second VM or collector. -/
def CaptureService.ofVM {original : List Receipt} {jobs : List Job} {receipts : List Receipt}
    {replies : Array (List Batch.Reply)} {hash160 : Array VM.Event}
    (exact : ExactSuccessfulReceipts jobs original)
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared false original receipts replies hash160)
    (cells : HistoricalCaptureCells live) (owns : ScriptBackend.Backend → Prop)
    (start : ∀ s, live s → At (ScriptBackend.Backend.create path) s (fun backend t => owns backend ∧ live t))
    (retire : ∀ backend, owns backend → ∀ s, live s →
      At backend.stop s (fun _ t => live t ∧ Preserves cells.Holds s t))
    (deliver : ∀ backend, owns backend → PrimitiveDelivery cells backend sha raw projection prepared prim
      job profile localSha) :
    WorkerScriptCapture.CaptureService live path job projection prepared original true localSha profile jobs
      (CaptureSource.ofInventory exact inventory) where
  cells := cells
  owns := owns
  start := start
  retire := retire
  drive := fun backend owned => DriveApplication.ofVM (deliver backend owned)

private theorem Source.signingMeaning {i : Nat}
    (source : Source sha raw projection prepared prim job j tx input wire coin events verdict)
    (hit : events[i]? = some (VM.Event.verify trial digest accepted))
    (plan : ScriptDigest.plan tx j.previousOutputs input trial = .ok (.sprout bytes)) :
    VM.Meaning prim (.hash trial.candidate.site .hash256 bytes digest) := by
  obtain ⟨wireSpec, _, _⟩ := ScriptSigningCapacity.selected_extent source.block source.shape source.selected
  obtain ⟨demand, computed, same⟩ := historical_trial wireSpec
    (source.message trial digest accepted (List.mem_of_getElem? hit)) job j.txIndex i
  rw [ScriptDigest.messageM, plan] at computed
  change Except.ok (.sha256d bytes) = Except.ok demand at computed
  have chosen := (Except.ok.inj computed).symm
  subst demand
  exact same.symm

/-- The combined profile needs no native primitive availability premise. Its
hashes and verifications are the deployed pure functions, including the
separate double-SHA signing preimage when the selected transaction is legacy. -/
theorem PrimitiveDelivery.combined (cells : HistoricalCaptureCells live) :
    PrimitiveDelivery cells backend sha raw projection prepared ScriptLocal.primitives
      job ScriptLocal.combined localSha := by
  refine ⟨?_⟩
  intro j tx input wire coin events verdict source batches signing hash160 separate
  constructor
  · intro i site algorithm bytes output hit c
    have meaning := source.primitive _ (List.mem_of_getElem? hit)
    change output = (ScriptHashes.hash algorithm bytes).val at meaning
    subst output
    rfl
  · intro i trial digest accepted hit c
    have meaning := source.primitive _ (List.mem_of_getElem? hit)
    change accepted = ScriptEcdsa.verify trial.candidate.key trial.der digest at meaning
    subst accepted
    rfl
  · intro i trial digest accepted bytes hit plan c
    have meaning := source.signingMeaning hit plan
    change digest = (ScriptHashes.hash .hash256 bytes).val at meaning
    subst digest
    rfl

/-- Only the hash requests which the concrete SHA route actually sends to
the provider. A HASH160 turn sends the local 32-byte SHA preimage there. -/
def ShaResidualDelivery (live : World → Prop) (backend : ScriptBackend.Backend)
    (ctx : Json) (p : ScriptLocal.ForeignHashes) (site : VM.Site) (bytes : ByteArray) :
    VM.Algorithm → Prop
  | .ripemd160 => NativeHash live backend ctx site .ripemd160 bytes (p.ripemd160 bytes).val
  | .sha1 => NativeHash live backend ctx site .sha1 bytes (p.sha1 bytes).val
  | .hash160 =>
    let middle := (Zcash.Primitives.Sha256.hash bytes).val
    NativeHash live backend ctx site .ripemd160 middle (p.ripemd160 middle).val
  | .sha256 | .hash256 => True

private theorem ecdsa_hash_delivery
    (meaning : VM.Meaning (ScriptLocal.ForeignHashes.meaning p) (.hash site algorithm bytes output))
    (residual : ShaResidualDelivery live backend ctx p site bytes algorithm) :
    HashDelivery live backend ScriptLocal.ecdsa localSha ctx site algorithm bytes output := by
  change output = (p.meaning.hash algorithm bytes).val at meaning
  subst output
  have route : (localSha || ScriptLocal.ecdsa.enabled) = true := by
    rw [show ScriptLocal.ecdsa.enabled = true from rfl, Bool.or_true]
  simp only [HashDelivery, show ScriptLocal.ecdsa.hash.isSome = false from rfl,
    Bool.false_eq_true, ite_false, route, ite_true]
  cases algorithm with
  | sha256 | hash256 => rfl
  | ripemd160 | sha1 | hash160 =>
    intro s a b requested
    obtain ⟨rfl, rfl, rfl, _⟩ := VM.Event.hash.inj (Option.some.inj requested)
    exact residual

/-- The verifier-only configuration derives the local SHA and ECDSA answers
from source meaning. The caller supplies only reached SHA1/RIPEMD160 frames. -/
theorem PrimitiveDelivery.ecdsa (cells : HistoricalCaptureCells live)
    (residual : ∀ {j tx input wire coin events verdict},
      Source sha raw projection prepared (ScriptLocal.ForeignHashes.meaning p) job j tx input wire coin events verdict →
      ∀ batches signing hash160, signing ≠ hash160 →
        ∀ i site algorithm bytes output, events[i]? = some (.hash site algorithm bytes output) →
        ∀ c, ShaResidualDelivery (TraceHolds cells batches signing hash160 c) backend
          (context job j tx input i) p site bytes algorithm) :
    PrimitiveDelivery cells backend sha raw projection prepared (ScriptLocal.ForeignHashes.meaning p)
      job ScriptLocal.ecdsa localSha := by
  refine ⟨?_⟩
  intro j tx input wire coin events verdict source batches signing hash160 separate
  constructor
  · intro i site algorithm bytes output hit c
    exact ecdsa_hash_delivery (source.primitive _ (List.mem_of_getElem? hit))
      (residual source batches signing hash160 separate i site algorithm bytes output hit c)
  · intro i trial digest accepted hit c
    have meaning := source.primitive _ (List.mem_of_getElem? hit)
    change accepted = ScriptEcdsa.verify trial.candidate.key trial.der digest at meaning
    subst accepted
    rfl
  · intro i trial digest accepted bytes hit plan c
    exact ecdsa_hash_delivery (source.signingMeaning hit plan) trivial

private def isHash160 : VM.Event → Bool
  | .hash _ .hash160 .. => true
  | _ => false

private theorem algorithm_hash160 (algorithm : VM.Algorithm) :
    (algorithm == .hash160) = (match algorithm with | .hash160 => true | _ => false) := by
  cases algorithm <;> rfl

private def receiptHashes (r : Receipt) : List VM.Event :=
  match r.scriptExecution with
  | none => []
  | some transcript => transcript.inputs.flatMap fun row => row.events.filter isHash160

private theorem record_hash160 {profile : ScriptLocal.Profile} {localSha : Bool}
    (enabled : (localSha || profile.enabled) = true)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input ordinal : Nat)
    (events : List VM.Event) (c : TraceCells) :
    (record job j tx input profile localSha ordinal events c).hash160.toList =
      c.hash160.toList ++ events.filter isHash160 := by
  induction events generalizing ordinal c with
  | nil => simp [record]
  | cons event rest ih =>
    rw [record, ih]
    cases event with
    | attempt =>
      simp [isHash160, recordEvent]
    | hash site algorithm bytes output =>
      cases algorithm <;> simp [List.filter_cons, isHash160, recordEvent,
        retainHash, algorithm_hash160, enabled]
    | verify =>
      simp only [isHash160, List.filter_cons, Bool.false_eq_true, ite_false,
        recordEvent, verifyRecord]
      split
      · rfl
      · rfl

private theorem input_inventory_hashes {profile : ScriptLocal.Profile} {localSha : Bool}
    (inventory : InputInventory (VMFact sha raw projection prepared prim job profile localSha)
      j tx i wires coins rows replies hashes failed) (enabled : (localSha || profile.enabled) = true) :
    hashes.toList = rows.flatMap (fun row => row.events.filter isHash160) := by
  induction inventory with
  | nil => rfl
  | next fact _ _ ih =>
    obtain ⟨_, _, _, rfl⟩ := fact
    simp [DriveOutput.ofEvents, record_hash160 enabled, ih]
  | stop fact _ =>
    obtain ⟨_, _, _, rfl⟩ := fact
    simp [DriveOutput.ofEvents, record_hash160 enabled]

private theorem receipt_inventory_hashes {profile : ScriptLocal.Profile} {localSha : Bool}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared failed original receipts replies hashes)
    (enabled : (localSha || profile.enabled) = true) (originalClean : ∀ r ∈ original, r.scriptExecution = none) :
    hashes.toList = receipts.flatMap receiptHashes := by
  induction inventory with
  | nil => rfl
  | @skipped receipts enriched replies hashes r _ ih =>
    simp [receiptHashes, originalClean r (by simp), ih (fun r mem => originalClean r (by simp [mem]))]
  | @unselected receipts enriched replies hashes r _ _ ih =>
    simp [receiptHashes, originalClean r (by simp), ih (fun r mem => originalClean r (by simp [mem]))]
  | selected _ _ inputs _ ih =>
    rw [Array.toList_append, input_inventory_hashes inputs enabled, ih (fun r mem => originalClean r (by simp [mem]))]
    rfl

local instance : ReflBEq VM.Site where
  rfl := fun {site} => by
    cases site with
    | mk phase =>
      change VM.instBEqSite.beq _ _ = true
      simp [VM.instBEqSite.beq]
      cases phase <;> rfl

local instance : ReflBEq VM.Algorithm where
  rfl := fun {algorithm} => by cases algorithm <;> rfl

private theorem receiptHashes_refl (receipts : List Receipt) :
    (receipts.flatMap receiptHashes == receipts.flatMap receiptHashes) = true := by
  have filtered {e : VM.Event} (hit : e ∈ receipts.flatMap receiptHashes) : isHash160 e = true := by
    obtain ⟨r, _, hit⟩ := List.mem_flatMap.mp hit
    unfold receiptHashes at hit
    split at hit
    · simp at hit
    · obtain ⟨row, _, hit⟩ := List.mem_flatMap.mp hit
      exact (List.mem_filter.mp hit).2
  generalize receipts.flatMap receiptHashes = events at *
  induction events with
  | nil => rfl
  | cons event events ih =>
    change ((event == event) && (events == events)) = true
    rw [ih (fun {_} mem => filtered (List.mem_cons_of_mem _ mem))]
    have head := filtered (by simp : event ∈ event :: events)
    cases event with
    | attempt | verify => contradiction
    | hash site algorithm input output =>
      cases algorithm <;> try contradiction
      simp only [Bool.and_true]
      change VM.instBEqEvent.beq _ _ = true
      simp [VM.instBEqEvent.beq]

/-- Only unchanged rows need clean input attachments. The actual capture
overwrites the prior transcript on reached Script rows before the HASH160
association check. -/
theorem capture_shaBound {profile : ScriptLocal.Profile} {localSha : Bool}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared failed original receipts replies hashes)
    (clean : inventory.SurvivorsClean) (run : ScriptTrace.Capture)
    (exactReceipts : run.receipts = receipts) (exactSHA : run.localSha = (localSha || profile.enabled))
    (exactHashes : run.hash160 = hashes) :
    ((localSha || profile.enabled) && !run.shaBound run.receipts) = false := by
  cases enabled : (localSha || profile.enabled) with
  | false => rfl
  | true =>
    unfold ScriptTrace.Capture.shaBound
    have erased := inventory.replaceOriginalScripts (fun _ => none) clean
    have erasedClean : ∀ r ∈ original.map (fun r => { r with scriptExecution := none }), r.scriptExecution = none := by
      intro r mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
    rw [exactSHA, exactReceipts, exactHashes, receipt_inventory_hashes erased enabled erasedClean]
    simp only [enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (true && !(receipts.flatMap receiptHashes == receipts.flatMap receiptHashes)) = false
    rw [receiptHashes_refl]
    rfl

end Zcash.Runtime.Historical.WorkerScriptVM

