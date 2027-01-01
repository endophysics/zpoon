module

public import Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Lean.Data.Json.FromToJson.Basic
import Init.Data.Range.Lemmas

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Lean Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix

/-- Lowercase hexadecimal binds each byte to its two independent original
ASCII digits. No result from the byte decoder is a premise. -/
def HexDigit (d : UInt8) (n : Nat) : Prop :=
  (n < 10 ∧ d.toNat = 48 + n) ∨ (10 ≤ n ∧ n < 16 ∧ d.toNat = 87 + n)

def HexSource (text : String) (raw : ByteArray) : Prop :=
  text.toUTF8.size = raw.size * 2 ∧
  ∀ i < raw.size, ∃ hi lo, HexDigit text.toUTF8[2*i]! hi ∧ HexDigit text.toUTF8[2*i+1]! lo ∧
    UInt8.ofNat (hi * 16 + lo) = raw[i]!

private theorem HexDigit.decode {d n} (h : HexDigit d n) : LegacyIdentity.nibble d = .ok n := by
  rcases h with ⟨bound, other⟩ | ⟨first, last, other⟩
  · have fit₁ : 48 ≤ d.toNat := by omega
    have fit₂ : d.toNat ≤ 57 := by omega
    have out : d.toNat - 48 = n := by omega
    simp [LegacyIdentity.nibble, fit₁, fit₂, out]
  · have no : ¬d.toNat ≤ 57 := by omega
    have fit₁ : 97 ≤ d.toNat := by omega
    have fit₂ : d.toNat ≤ 102 := by omega
    have out : d.toNat - 87 = n := by omega
    simp [LegacyIdentity.nibble, no, fit₁, fit₂, out]

private def readPair (text : String) (i : Nat) (acc : ByteArray) : Except String (ForInStep ByteArray) := do
  let hi ← LegacyIdentity.nibble text.toUTF8[2*i]!
  let lo ← LegacyIdentity.nibble text.toUTF8[2*i+1]!
  pure (ForInStep.yield (acc.push (UInt8.ofNat (hi * 16 + lo))))

private theorem readHexLoop {text raw} (source : HexSource text raw) (start count : Nat) (out : ByteArray)
    (bounds : start + count ≤ raw.size) :
    forIn (List.range' start count) out (readPair text) =
        (.ok ⟨(out.data.toList ++ (List.range' start count).map (fun i => raw[i]!)).toArray⟩ : Except String ByteArray) := by
  induction count generalizing start out with
  | zero => cases out; simp [List.range', pure, Except.pure]
  | succ n ih =>
    obtain ⟨hi, lo, a, b, same⟩ := source.2 start (by omega)
    rw [List.range'_succ, List.forIn_cons]
    have read : readPair text start out = .ok (.yield (out.push raw[start]!)) := by
      simp only [readPair, a.decode, b.decode, same, bind, Except.bind, pure, Except.pure]
    rw [read]
    change forIn (List.range' (start + 1) n) (out.push raw[start]!) (readPair text) = _
    rw [ih (start+1) (out.push raw[start]!) (by omega)]
    simp [List.range'_succ, ByteArray.push, List.append_assoc]

theorem HexSource.decode {text raw} (source : HexSource text raw) :
    LegacyIdentity.decodeHex (.str text) = .ok raw := by
  have pairs : text.toUTF8.size / 2 = raw.size := by rw [source.1]; omega
  have parity : text.toUTF8.size % 2 = 0 := by rw [source.1]; omega
  have arr : ((List.range' 0 raw.size).map (fun i => raw[i]!)).toArray = raw.data := by
    apply Array.ext
    · rw [List.size_toArray, List.length_map, List.length_range']
      rfl
    · intro i hi hraw
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add]
      rw [getElem!_pos raw i (show i < raw.size from hraw)]
      rfl
  simp only [LegacyIdentity.decodeHex, Json.getStr?, bind, Except.bind, pure, Except.pure, parity, pairs,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  change Except.bind (forIn (List.range' 0 raw.size) (ByteArray.emptyWithCapacity raw.size) (readPair text))
    (fun a => .ok a) = _
  rw [readHexLoop source 0 raw.size _ (by simp)]
  change Except.bind (Except.ok ⟨((#[] : Array UInt8).toList ++
    (List.range' 0 raw.size).map (fun i => raw[i]!)).toArray⟩)
    (fun a => .ok a) = .ok raw
  simp only [Except.bind, Array.toList_empty, List.nil_append, arr]

abbrev JsonObject := Std.TreeMap.Raw String Json compare

/-- Original full-local block DTO. Both accepted input forms are represented:
raw submissions and original captured frames. The capture's retained
`finalize` value is not a source of verdicts. -/
inductive CandidateWire (x : Branch.Input) : Json → Prop where
  | raw {fields text}
      (count : fields.size = 2) (absent : fields.contains "request" = false)
      (hex : fields["sourceHex"]? = some (.str text)) (bytes : HexSource text x.raw)
      (time : fields["receivedAt"]? = some (toJson x.receivedAt))
      (width : x.receivedAt < 2 ^ 64) (size : x.raw.size ≤ 2100000) : CandidateWire x (.obj fields)
  | capture {fields request text id job finalize}
      (present : fields.contains "request" = true)
      (fieldsCount : fields.size = 3) (requestCount : request.size = 6)
      (asked : fields["request"]? = some (.obj request))
      (hex : request["sourceHex"]? = some (.str text)) (bytes : HexSource text x.raw)
      (time : fields["receivedAt"]? = some (toJson x.receivedAt))
      (named : request["id"]? = some (.str id)) (name : id.isEmpty = false)
      (sequence : request["job"]? = some (toJson job)) (jobWidth : job < 2 ^ 64)
      (start : request["start"]? = some (toJson (0 : Nat)))
      (stop : request["limit"]? = some (toJson x.raw.size))
      (noForeignHistory : request["parentHistoryRoot"]? = some .null)
      (finalizeField : fields["finalize"]? = some finalize)
      (width : x.receivedAt < 2 ^ 64) (size : x.raw.size ≤ 2100000) : CandidateWire x (.obj fields)

private theorem getNat_json (n : Nat) : Json.getNat? (toJson n) = .ok n := by
  rfl

/-- The selected candidate decoder is proved on its original DTO fields and
hex octets, not on a substituted decoded block. -/
theorem CandidateWire.decode {x row sdk} (source : CandidateWire x row) :
    selectedCandidate (.local sdk) row = .ok ⟨x, []⟩ := by
  cases source with
  | raw count absent hex bytes time width size =>
    have fits : x.receivedAt < 18446744073709551616 := width
    simp [selectedCandidate, Json.getObj?, absent, rawInput, count, Json.getObjVal?, hex, bytes.decode,
      Json.getObjValAs?, Json.getObjValD, time, fromJson?, FromJson.fromJson?, getNat_json, fits, size,
      Except.toOption, Option.getD, bind, Except.bind, pure, Except.pure]
  | capture present fieldsCount requestCount asked hex bytes time named name sequence jobWidth start stop
      noForeignHistory finalizeField width size =>
    have fits : x.receivedAt < 18446744073709551616 := width
    rename_i fields request text id job finalize
    have jobFits : job < 18446744073709551616 := jobWidth
    simp [selectedCandidate, Json.getObj?, present, fieldsCount, requestCount, Json.getObjVal?, asked, hex,
      bytes.decode, Json.getObjValAs?, Json.getObjValD, time, fromJson?, FromJson.fromJson?, Json.getStr?, getNat_json,
      named, name, sequence, jobFits, start, stop, noForeignHistory, finalizeField, fits, size,
      Except.toOption, Except.isOk, Except.toBool, Json.isNull, Option.getD, bind, Except.bind, pure, Except.pure]

/-- The JSON syntax tree and application fields are separate from binary Zcash
wire validity. The observer bit is preserved as syntax and plays no role in
validation. -/
structure AdvanceWire (line : String) (generation : Nat) (x : Branch.Input) : Prop where
  source : ∃ fields : JsonObject, ∃ row observe,
    Json.parse line = .ok (.obj fields) ∧ fields.size = 4 ∧
    fields["op"]? = some (.str "advance") ∧ fields["observe"]? = some (.bool observe) ∧
    fields["generation"]? = some (toJson generation) ∧
    fields["blocks"]? = some (.arr #[row]) ∧ CandidateWire x row

theorem AdvanceWire.decode {p sdk line generation x} (source : AdvanceWire line generation x)
    (selected : p.execution = some (.local sdk)) (h : Nat) :
    decodeReplayAdvance p h generation line = .ok ⟨x, []⟩ := by
  obtain ⟨fields, row, observe, syntaxTree, count, op, observed, gen, blocks, wire⟩ := source.source
  have singleton : Array.fromJson? (α := Json) (.arr #[row]) = .ok #[row] := by
    simp [Array.fromJson?, Array.mapM_eq_mapM_toList, fromJson?, FromJson.fromJson?,
      List.mapM_cons, Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  have step : advanceBlock h generation line = .ok row := by
    simp [advanceBlock, syntaxTree, Json.getObj?, count, Json.getObjVal?, Json.getObjValAs?, Json.getObjValD,
      op, observed, gen, blocks, fromJson?, FromJson.fromJson?, Json.getStr?, Json.getBool?, getNat_json,
      Except.toOption, Except.isOk, Except.toBool, Option.any, List.fromJson?, singleton, Except.map,
      bind, Except.bind, pure, Except.pure]
  simp [decodeReplayAdvance, selected, decodeSelectedAdvance, step, wire.decode (sdk := sdk), bind, Except.bind]

end Zcash.Runtime.NU8Capacity.SourceHistorical
