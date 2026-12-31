module

import all Lean.Data.Json.Basic
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.NU8ScriptContextWidths
public import Zcash.Pools.Transparent.Script.VM.EventBounds
public import Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.NU8ScriptContextWidths

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalScriptContexts

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Runtime.Historical
open Zcash.Runtime.Historical.ScriptBackend (Wire)
open Zcash.Runtime.NU8Compact (sumWidths stringWidth plain)
open Zcash.Runtime.NU8ScriptContextWidths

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

/-- The inner identity is exactly the original BranchProbe receipt origin.
Its deployment fingerprint is the hex encoding of a 32-byte digest. -/
def origin (j : Job) : Json := Json.mkObj [
  ("rawSha256", .str j.rawSha256.displayHex), ("parent", .str j.parentHash.displayHex),
  ("profile", .str j.profileSha256), ("height", toJson j.height)]

theorem origin_bound (j : Job) (height : j.height < 2 ^ 64)
    {profile : ByteArray} (profileSize : profile.size = 32)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile) :
    ∃ n, NU8Compact.measure 28 (origin j) = some n ∧ n ≤ 272 := by
  have height := decimal20 height
  have profile : stringWidth j.profileSha256 = 66 := by
    rw [profileOwner, profile_hex_width, profileSize]
  unfold origin Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← NU8Compact.measure 27 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("height",toJson j.height),("parent",.str j.parentHash.displayHex),
       ("profile",.str j.profileSha256),("rawSha256",.str j.rawSha256.displayHex)]
    some (size + 2)) = some n ∧ n ≤ 272
  simp only [sumWidths, ScriptBackend.measure_nat, NU8Compact.measure, bind, Option.bind, display_width, profile]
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
    ∃ n, NU8Compact.measure 28 (ScriptBackend.eventJson (.attempt t.candidate)) = some n ∧ n ≤ 25000 := by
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
      let width ← NU8Compact.measure 27 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("key",.str (Wire.hexText c.key)),("keyIndex",toJson c.keyIndex),("kind",.str "attempt"),
       ("opcode",toJson c.site.opcode),("operand",.str (Wire.hexText c.operand)),("ordinal",toJson c.site.ordinal),
       ("pc",toJson c.site.pc),("phase",.str (ScriptBackend.phaseName c.site.phase)),
       ("program",.str (Wire.hexText c.site.program)),("signatureIndex",toJson c.signatureIndex)]
    some (size + 2)) = some n ∧ n ≤ 25000
  simp only [sumWidths, ScriptBackend.measure_nat, NU8Compact.measure, bind, Option.bind, text_hex_width]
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

theorem event_context {source : Json} {job occurrence version branch input ordinal : Nat}
    (owner : ∃ n, NU8Compact.measure 28 source = some n ∧ n ≤ 272)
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
      let width ← NU8Compact.measure 28 kv.2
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

theorem signing_context {source : Json} {job occurrence version branch input ordinal : Nat}
    {t : VM.Trial} {digest : ByteArray}
    (shape : VM.VerifyBounded t digest)
    (owner : ∃ n, NU8Compact.measure 28 source = some n ∧ n ≤ 272)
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
      let width ← NU8Compact.measure 28 kv.2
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

end Zcash.Runtime.NU8HistoricalScriptContexts
