module

public import Zcash.Runtime.Historical.BlakeEnvelopeCapacity
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Basic

@[expose] public section

namespace Zcash.Runtime.LegacyIdentity

open Lean Zcash.Primitives.Sha256.Batch Historical.CompactJson
open Zcash.Runtime.Historical.ScriptBackend (measure_nat nat_decimal_bytes)

/-- The SHA worker receives an unsigned job and ordinal. Merkle level is
embedded in the stage label and accounted for separately. -/
def StageABI : Stage → Prop
  | .first (.merkle level) | .second (.merkle level) => level < 2 ^ 64
  | _ => True

private theorem decimal20 {n : Nat} (h : n < 2 ^ 64) : (toString n).utf8ByteSize ≤ 20 :=
  nat_decimal_bytes (by decide) (Nat.lt_of_lt_of_le h (by decide))

private theorem plain_decimal (n : Nat) : plain (toString n) = true := by
  rw [Nat.toString_eq_ofList_toDigits]
  simp only [plain, String.all_bool_eq, String.toList_ofList, List.all_eq_true]
  intro c h
  have range := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at range
  have lo : 48 ≤ c.toNat := range.1
  have hi : c.toNat ≤ 57 := range.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨by omega,by omega⟩,?_⟩,?_⟩ <;> intro h <;> subst c <;> contradiction

private theorem plain_append {a b : String} (ha : plain a = true) (hb : plain b = true) :
    plain (a ++ b) = true := by
  simp only [plain, String.all_bool_eq, String.toList_append, List.all_append] at *
  simp [ha,hb]

private theorem stage_width (s : Stage) (h : StageABI s) : stringWidth (stageName s) ≤ 36 := by
  cases s with
  | primitive | blockFingerprint =>
    simp only [stageName, stringWidth, plain, String.all_bool_eq]
    decide
  | first d =>
    cases d with
    | transactions | blockHeader =>
      simp only [stageName, stringWidth, plain, String.all_bool_eq]
      decide
    | merkle n =>
      have num := decimal20 h
      have safe := plain_append (plain_append (by simp only [plain, String.all_bool_eq]; decide :
        plain "merkle:" = true) (plain_decimal n))
        (by simp only [plain, String.all_bool_eq]; decide : plain ":first" = true)
      change stringWidth ("merkle:" ++ toString n ++ ":first") ≤ 36
      simp only [stringWidth, safe, ↓reduceIte, String.utf8ByteSize_append]
      change 7 + (toString n).utf8ByteSize + 6 + 2 ≤ 36
      omega
  | second d =>
    cases d with
    | transactions | blockHeader =>
      simp only [stageName, stringWidth, plain, String.all_bool_eq]
      decide
    | merkle n =>
      have num := decimal20 h
      have safe := plain_append (plain_append (by simp only [plain, String.all_bool_eq]; decide :
        plain "merkle:" = true) (plain_decimal n))
        (by simp only [plain, String.all_bool_eq]; decide : plain ":second" = true)
      change stringWidth ("merkle:" ++ toString n ++ ":second") ≤ 36
      simp only [stringWidth, safe, ↓reduceIte, String.utf8ByteSize_append]
      change 7 + (toString n).utf8ByteSize + 7 + 2 ≤ 36
      omega

private theorem row_ceil (r : Request) (job : r.job < 2 ^ 64) (ord : r.index < 2 ^ 64)
    (stage : StageABI r.stage) : (core 2 (requestJson r)).utf8ByteSize ≤ 2 * r.input.size + 159 := by
  have j := decimal20 job
  have i := decimal20 ord
  have st := stage_width _ stage
  have h := SignatureDigest.hex_width r.input
  let width := fun kv : String × Json => do
    let n ← Historical.CompactJson.measure 1 kv.2
    some (stringWidth kv.1 + 1 + n)
  have measured : Historical.CompactJson.measure 2 (requestJson r) =
      (sumWidths width [("index",toJson r.index), ("input",.str (encodeHex r.input)),
        ("job",toJson r.job), ("stage", .str (stageName r.stage))]).map (· + 2) := rfl
  have keyWidths : stringWidth "index" = 7 ∧ stringWidth "input" = 7 ∧
      stringWidth "job" = 5 ∧ stringWidth "stage" = 7 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨k1,k2,k3,k4⟩ := keyWidths
  simp only [sumWidths, width, measure_nat, show ∀ s, Historical.CompactJson.measure 1 (.str s) =
    some (stringWidth s) from fun _ => rfl, h, k1,k2,k3,k4, bind, Option.bind, Option.map_some] at measured
  exact Nat.le_trans (core_le _ _ _ measured) (by omega)

private theorem rows_ceil (rs : List Request)
    (abi : ∀ r ∈ rs, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ StageABI r.stage) (acc : String) :
    (joinAcc (fun r => core 2 (requestJson r)) acc rs).utf8ByteSize ≤
      acc.utf8ByteSize + 2 * (rs.map (·.input.size)).sum + 160 * rs.length := by
  induction rs generalizing acc with
  | nil => simp [joinAcc]
  | cons r rs ih =>
    obtain ⟨j,o,s⟩ := abi r (by simp)
    have row := row_ceil r j o s
    have rest := ih (fun x mem => abi x (by simp [mem])) (acc ++ "," ++ core 2 (requestJson r))
    simp only [joinAcc, List.map_cons, List.sum_cons, String.utf8ByteSize_append, List.length_cons,
      Nat.mul_succ] at *
    have comma : ",".utf8ByteSize = 1 := rfl
    omega

/-- Exact selected renderer's conservative allowance, accounting once for
both brackets and for each row's hex payload and possible separator. -/
theorem encoded_le (rs : List Request)
    (abi : ∀ r ∈ rs, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ StageABI r.stage) :
    (encodeBatch (batchJson rs)).utf8ByteSize ≤ 2 + 2 * (rs.map (·.input.size)).sum + 160 * rs.length := by
  cases rs with
  | nil =>
    change ("[" ++ join (core 2) ((([] : List Json).toArray.map toJson).toList) ++ "]").utf8ByteSize ≤ 2
    simp only [Array.toList_map, List.map_nil, join, String.utf8ByteSize_append,
      String.utf8ByteSize_empty, Nat.add_zero]
    exact Nat.le_refl 2
  | cons r rs =>
    change ("[" ++ join (core 2) (((r :: rs).map requestJson).toArray.map toJson).toList ++ "]").utf8ByteSize ≤ _
    simp only [Array.toList_map, show (toJson : Json → Json) = id from rfl, List.map_id_fun,
      id_eq, List.map_cons, join, String.utf8ByteSize_append, List.sum_cons,
      List.length_cons, Nat.mul_succ]
    have align (xs : List Request) (s : String) : joinAcc (core 2) s (xs.map requestJson) =
        joinAcc (fun x => core 2 (requestJson x)) s xs := by
      induction xs generalizing s <;> simp [joinAcc, *]
    rw [align]
    obtain ⟨j,o,s⟩ := abi r (by simp)
    have row := row_ceil r j o s
    have rest := rows_ceil rs (fun x mem => abi x (by simp [mem])) (core 2 (requestJson r))
    have lb : "[".utf8ByteSize = 1 := rfl
    have rb : "]".utf8ByteSize = 1 := rfl
    omega

end Zcash.Runtime.LegacyIdentity
