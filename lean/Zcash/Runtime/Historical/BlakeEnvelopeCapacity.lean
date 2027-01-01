module

import all Init.Data.ByteArray.Basic
import all Init.System.ST
import all Init.Control.Except
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Zcash.Runtime.Historical.CompactJson
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
public import Zcash.Runtime.Historical.ScriptBackendCapacity

@[expose] public section

namespace Zcash.Runtime.SignatureDigest

open Lean Zcash.Primitives.Blake2b256.Batch Historical.CompactJson
open Zcash.Runtime.Historical.ScriptBackend (measure_nat nat_decimal_bytes)

/-- The coordinate conjuncts are exactly the unsigned 64-bit JSON fields of
one-shot Rust requests; the version/stage guard is additional. -/
theorem requestInRange_iff (r : Request) : requestInRange r = true ↔
    r.job < 2 ^ 64 ∧ r.occurrence < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧
      r.signingRequest.all (· < 2 ^ 64) = true ∧ versionInScope r = true := by
  cases h : r.signingRequest <;> simp [requestInRange, h, Bool.and_eq_true, and_assoc]

/-- Lowercase hexadecimal needs two bytes per source byte and two quotes. -/
theorem hex_width (b : ByteArray) :
    stringWidth (LegacyIdentity.encodeHex b) = 2 * b.size + 2 := by
  let digit := LegacyIdentity.hexDigit
  have character : ∀ n : Fin 16,
      (32 ≤ (digit n).toNat ∧ (digit n).toNat ≤ 126 ∧ digit n ≠ '"' ∧ digit n ≠ '\\') ∧
        (digit n).utf8Size = 1 := by decide
  have appendDigit {s : String} (safe : plain s = true) {n : Nat} (small : n < 16) :
      plain (s.push (digit n)) = true ∧ (s.push (digit n)).utf8ByteSize = s.utf8ByteSize + 1 := by
    obtain ⟨⟨low, high, quote, escape⟩, width⟩ := character ⟨n, small⟩
    refine ⟨?_, by rw [String.utf8ByteSize_push, width]⟩
    simp only [plain, String.all_bool_eq, String.toList_push, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at safe ⊢
    exact ⟨safe, ⟨⟨⟨low, high⟩, quote⟩, escape⟩⟩
  let push := fun (u : UInt8) (s : String) => (s.push (digit (u.toNat / 16))).push (digit (u.toNat % 16))
  have recurrence (i : Nat) (h : i ≤ b.size) (s : String) (safe : plain s = true) :
      let out := ByteArray.forIn.loop (m := Id) b (fun u a => .yield (push u a)) i h s
      plain out = true ∧ out.utf8ByteSize = s.utf8ByteSize + 2 * i := by
    induction i generalizing s with
    | zero => exact ⟨safe, by change s.utf8ByteSize = s.utf8ByteSize + 2 * 0; simp⟩
    | succ i ih =>
      rw [ByteArray.forIn.loop]
      let u := b[b.size - 1 - i]'(by omega)
      have small := u.toNat_lt
      obtain ⟨a, aw⟩ := appendDigit safe (n := u.toNat / 16) (by omega)
      obtain ⟨z, zw⟩ := appendDigit a (n := u.toNat % 16) (by omega)
      obtain ⟨good, width⟩ := ih (by omega) (push u s) z
      have growth : (push u s).utf8ByteSize = s.utf8ByteSize + 2 := by
        change (s.push (digit (u.toNat / 16)) |>.push (digit (u.toNat % 16))).utf8ByteSize = _
        omega
      let out := ByteArray.forIn.loop (m := Id) b (fun u a => .yield (push u a)) i (by omega) (push u s)
      change plain out = true ∧ out.utf8ByteSize = s.utf8ByteSize + 2 * (i + 1)
      exact ⟨good, by rw [width, growth]; omega⟩
  obtain ⟨good, width⟩ := recurrence b.size (Nat.le_refl _) "" (by simp [plain, String.all_bool_eq])
  change plain (LegacyIdentity.encodeHex b) = true at good
  change (LegacyIdentity.encodeHex b).utf8ByteSize = _ at width
  simp [stringWidth, good, width]

private theorem encoded_row {r : Request} (abi : requestInRange r = true) :
    (core 2 (requestJson r)).utf8ByteSize ≤ 2 * r.input.size + 319 := by
  obtain ⟨job, occurrence, index, signing, version⟩ := (requestInRange_iff r).mp abi
  have digits {n : Nat} (h : n < 2 ^ 64) : (toString n).utf8ByteSize ≤ 20 :=
    nat_decimal_bytes (by decide) (Nat.lt_of_lt_of_le h (by decide))
  have stage : stringWidth (stageName r.stage) ≤ 30 := by
    cases r.stage <;> simp only [stageName, stringWidth, plain, String.all_bool_eq] <;> decide
  have person := hex_width r.personalization.val
  rw [r.personalization.property] at person
  have input := hex_width r.input
  have keys : stringWidth "job" = 5 ∧ stringWidth "occurrence" = 12 ∧
      stringWidth "index" = 7 ∧ stringWidth "personalization" = 17 ∧
      stringWidth "input" = 7 ∧ stringWidth "stage" = 7 ∧
      stringWidth "request" = 9 ∧ stringWidth "version" = 9 := by
    simp only [stringWidth, plain, String.all_bool_eq]
    decide
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,k8⟩ := keys
  have j := digits job
  have o := digits occurrence
  have i := digits index
  let field := fun kv : String × Json => do
    let n ← Historical.CompactJson.measure 1 kv.2
    some (stringWidth kv.1 + 1 + n)
  let kvJob : String × Json := ("job", toJson r.job)
  let kvOccurrence : String × Json := ("occurrence", toJson r.occurrence)
  let kvIndex : String × Json := ("index", toJson r.index)
  let kvPerson : String × Json := ("personalization", .str (LegacyIdentity.encodeHex r.personalization.val))
  let kvInput : String × Json := ("input", .str (LegacyIdentity.encodeHex r.input))
  let kvStage : String × Json := ("stage", .str (stageName r.stage))
  have measureString (s : String) : Historical.CompactJson.measure 1 (.str s) = some (stringWidth s) := rfl
  have finish {n : Nat} (h : Historical.CompactJson.measure 2 (requestJson r) = some n)
      (le : n ≤ 2 * r.input.size + 319) := Nat.le_trans (core_le _ _ _ h) le
  cases s : r.signingRequest <;> cases v : r.version <;>
    simp only [s, v, versionInScope, Option.all, decide_eq_true_eq] at signing version
  case none.none =>
    have fields : Historical.CompactJson.measure 2 (requestJson r) =
        (sumWidths field [kvIndex, kvInput, kvJob, kvOccurrence, kvPerson, kvStage]).map (· + 2) := by
      simp only [requestJson, s, v]
      rfl
    rw [fields] at finish
    exact finish (by simp only [sumWidths, field, kvIndex, kvInput, kvJob, kvOccurrence,
      kvPerson, kvStage, measure_nat, measureString, person, input, bind, Option.bind,
      Option.map_some]; rfl) (by omega)
  case none.some n =>
    have eq : n = 6 := by split at version <;> simp_all
    subst n
    have vn := digits (n := 6) (by decide)
    have fields : Historical.CompactJson.measure 2 (requestJson r) =
        (sumWidths field [kvIndex, kvInput, kvJob, kvOccurrence, kvPerson, kvStage, ("version", toJson (6 : Nat))]).map (· + 2) := by
      simp only [requestJson, s, v]
      rfl
    rw [fields] at finish
    exact finish (by simp only [sumWidths, field, kvIndex, kvInput, kvJob, kvOccurrence,
      kvPerson, kvStage, measure_nat, measureString, person, input, bind, Option.bind,
      Option.map_some]; rfl) (by omega)
  case some.none n =>
    have sn := digits signing
    have fields : Historical.CompactJson.measure 2 (requestJson r) =
        (sumWidths field [kvIndex, kvInput, kvJob, kvOccurrence, kvPerson, ("request", toJson n), kvStage]).map (· + 2) := by
      simp only [requestJson, s, v]
      rfl
    rw [fields] at finish
    exact finish (by simp only [sumWidths, field, kvIndex, kvInput, kvJob, kvOccurrence,
      kvPerson, kvStage, measure_nat, measureString, person, input, bind, Option.bind,
      Option.map_some]; rfl) (by omega)
  case some.some n m =>
    have sn := digits signing
    have mv : m < 2 ^ 64 := by split at version <;> simp_all <;> decide
    have mn := digits mv
    have fields : Historical.CompactJson.measure 2 (requestJson r) =
        (sumWidths field [kvIndex, kvInput, kvJob, kvOccurrence, kvPerson, ("request", toJson n), kvStage, ("version", toJson (m : Nat))]).map (· + 2) := by
      simp only [requestJson, s, v]
      rfl
    rw [fields] at finish
    exact finish (by simp only [sumWidths, field, kvIndex, kvInput, kvJob, kvOccurrence,
      kvPerson, kvStage, measure_nat, measureString, person, input, bind, Option.bind,
      Option.map_some]; rfl) (by omega)

private theorem encoded_rows (requests : List Request) (abi : ∀ r ∈ requests, requestInRange r = true)
    (acc : String) :
    (joinAcc (fun r => core 2 (requestJson r)) acc requests).utf8ByteSize ≤
      acc.utf8ByteSize + 2 * (requests.map (fun r => r.input.size)).sum + 320 * requests.length := by
  induction requests generalizing acc with
  | nil => simp [joinAcc]
  | cons r rs ih =>
    have row := encoded_row (abi r (by simp))
    have rest := ih (fun x mem => abi x (by simp [mem])) (acc ++ "," ++ core 2 (requestJson r))
    simp only [joinAcc, List.map_cons, List.sum_cons, List.length_cons, String.utf8ByteSize_append] at *
    have comma : ",".utf8ByteSize = 1 := rfl
    omega

/-- A row's partition charge also covers its one-shot encoded fields and
separator. The outside brackets need two bytes, with no trailing LF. -/
theorem encoded_le_tight (requests : List Request) (abi : ∀ r ∈ requests, requestInRange r = true) :
    (encodeBatch (batchJson requests)).utf8ByteSize ≤
      2 + 2 * (requests.map (fun r => r.input.size)).sum + 320 * requests.length := by
  cases requests with
  | nil =>
    change ("[" ++ join (core 2) ((([] : List Json).toArray.map toJson).toList) ++ "]").utf8ByteSize ≤ 2
    simp only [Array.toList_map, List.map_nil, join, String.utf8ByteSize_append,
      String.utf8ByteSize_empty, Nat.add_zero]
    exact Nat.le_refl 2
  | cons r rs =>
    change ("[" ++ join (core 2) (((r :: rs).map requestJson).toArray.map toJson).toList ++ "]").utf8ByteSize ≤ _
    simp only [Array.toList_map, show (toJson : Json → Json) = id from rfl, List.map_id_fun,
      id_eq, List.map_cons, join, String.utf8ByteSize_append, List.sum_cons, List.length_cons]
    have align (xs : List Request) (s : String) : joinAcc (core 2) s (xs.map requestJson) =
        joinAcc (fun x => core 2 (requestJson x)) s xs := by
      induction xs generalizing s <;> simp [joinAcc, *]
    rw [align]
    have row := encoded_row (abi r (by simp))
    have rest := encoded_rows rs (fun x mem => abi x (by simp [mem])) (core 2 (requestJson r))
    have lb : "[".utf8ByteSize = 1 := rfl
    have rb : "]".utf8ByteSize = 1 := rfl
    omega

theorem encoded_le (requests : List Request) (abi : ∀ r ∈ requests, requestInRange r = true) :
    (encodeBatch (batchJson requests)).utf8ByteSize ≤
      2 + (requests.map (fun r => 2 * r.input.size + 512)).sum := by
  apply Nat.le_trans (encoded_le_tight requests abi)
  clear abi
  induction requests with
  | nil => exact Nat.le_refl 2
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Only external process completion, decoding truth, and recording its exact
reply are supplied. Coordinate checks, byte guards, and adapter execution
are not hypotheses on the result of `exchange`. -/
def OneShotDelivery (backend : String) (trace : IO.Ref (List Json))
    (requests : List Request) (replies : List Reply) (live : ST.Internal.Void IO.RealWorld → Prop)
    (w : ST.Internal.Void IO.RealWorld) : Prop :=
  let request := batchJson requests
  ∃ output middle t, IO.Process.output { cmd := backend } (some (encodeBatch request)) w = .ok output middle ∧
    output.exitCode = 0 ∧ parseReplies (Json.parse output.stdout) = .ok replies ∧
    audit trace request output.stdout (Json.parse output.stdout) middle = .ok () t ∧ live t

theorem exchange_of_delivery {backend trace requests replies live w} (nonempty : requests ≠ [])
    (fits : OrdinaryFits requests) (delivered : OneShotDelivery backend trace requests replies live w) :
    ∃ t, (exchange backend trace requests).run w = .ok (.ok replies) t ∧ live t := by
  obtain ⟨output, middle, t, ran, code, decoded, recorded, ready⟩ := delivered
  obtain ⟨coordinates, _, size⟩ := fits
  have empty : requests.isEmpty = false := by cases requests <;> simp_all
  refine ⟨t, ?_, ready⟩
  unfold exchange
  simp only [empty, Bool.false_eq_true, ↓reduceIte]
  change EST.bind (envelope requests).run (ExceptT.bindCont _) w = _
  have passed : (envelope requests).run w = .ok (.ok (batchJson requests, encodeBatch (batchJson requests))) w := by
    simp only [envelope, coordinates, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.not_lt_of_ge size]
    rfl
  simp only [EST.bind, passed, ExceptT.bindCont]
  let invoke : IO (Option IO.Process.Output) :=
    try (do return some (← IO.Process.output { cmd := backend } (some (encodeBatch (batchJson requests)))))
    catch _ => pure none
  have called : invoke w = .ok (some output) middle := by
    change EST.tryCatch (EST.bind (IO.Process.output { cmd := backend }
      (some (encodeBatch (batchJson requests)))) _) _ w = _
    simp only [EST.tryCatch, EST.bind, ran]
    rfl
  change EST.bind (ExceptT.lift invoke).run (ExceptT.bindCont _) w = _
  have lifted : (ExceptT.lift (ε := TransportError) invoke).run w = .ok (.ok (some output)) middle := by
    change EST.bind invoke (fun value => EST.pure (Except.ok (ε := TransportError) value)) w = _
    simp only [EST.bind, called]
    rfl
  simp only [EST.bind, lifted, ExceptT.bindCont]
  let record := audit trace (batchJson requests) output.stdout (Json.parse output.stdout)
  change EST.bind (ExceptT.lift record).run (ExceptT.bindCont _) middle = _
  have logged : (ExceptT.lift (ε := TransportError) record).run middle = .ok (.ok ()) t := by
    change EST.bind record (fun value => EST.pure (Except.ok (ε := TransportError) value)) middle = _
    simp only [EST.bind, record, recorded]
    rfl
  simp only [EST.bind, logged, ExceptT.bindCont, code, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, decoded]
  rfl

end Zcash.Runtime.SignatureDigest
