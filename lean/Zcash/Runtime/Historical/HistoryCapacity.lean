module

public import Zcash.Runtime.Historical.History
import Zcash.Runtime.Historical.ScriptBackendCapacity
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Validation.Historical.HistoryStaged

@[expose] public section

namespace Zcash.Runtime.Historical.History

open Zcash.Validation.Historical.HistoryStaged
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Primitives.Blake2b256.Batch (Request)
open ScriptBackend (Wire nat_decimal_bytes wire_hex_bytes)

/-- The selected native History ABI and both canonical singleton frame guards.
These are consequences of the caller's check, not provider obligations. -/
structure RequestCapacity (q : Request) : Prop where
  job : q.job < 2 ^ 64
  occurrence : q.occurrence ≤ 1
  index : q.index < 2 ^ 64
  stage : q.stage = .historyCarry ∨ q.stage = .historyBag ∨ q.stage = .historyRoot
  signingRequest : q.signingRequest = none
  version : q.version = none
  input : q.input.size ≤ if q.stage = .historyRoot then 317 else 634
  request : (requestLine q).utf8ByteSize ≤ maxFrameBytes + 1
  reply (digest : Digest) : (replyLine ⟨q, digest.val⟩).utf8ByteSize ≤ maxFrameBytes + 1

private theorem format_width (format : Zcash.Commitments.History.Format) : format.nodeMaxBytes ≤ 317 := by
  cases format <;> decide

private theorem literal_width :
    "[".utf8ByteSize = 1 ∧ "]\n".utf8ByteSize = 2 ∧ "{".utf8ByteSize = 1 ∧ "}".utf8ByteSize = 1 ∧
    ",".utf8ByteSize = 1 ∧ ":".utf8ByteSize = 1 ∧ "\"".utf8ByteSize = 1 ∧
    "job".utf8ByteSize = 3 ∧ "occurrence".utf8ByteSize = 10 ∧ "stage".utf8ByteSize = 5 ∧
    "index".utf8ByteSize = 5 ∧ "personalization".utf8ByteSize = 15 ∧ "input".utf8ByteSize = 5 ∧
    "digest".utf8ByteSize = 6 ∧ "historyCarry".utf8ByteSize = 12 ∧
    "historyBag".utf8ByteSize = 10 ∧ "historyRoot".utf8ByteSize = 11 := by decide

private theorem singleton_line (w : Wire) : Wire.line [w] = "[" ++ w.body ++ "]\n" := rfl

private theorem object_body (f : String × Wire) (fs : List (String × Wire)) :
    (Wire.object (f :: fs)).body = CompactJson.joinAcc Wire.field ("{" ++ Wire.field f) fs ++ "}" := rfl

private theorem field_bytes (name : String) (w : Wire) :
    (Wire.field (name, w)).utf8ByteSize = name.utf8ByteSize + 3 + w.body.utf8ByteSize := by
  simp only [Wire.field, Wire.label, String.utf8ByteSize_append, literal_width]
  omega

private theorem nat_bytes (n : Nat) : (Wire.nat n).body.utf8ByteSize = (toString n).utf8ByteSize := rfl

private theorem symbol_bytes (s : String) : (Wire.symbol s).body.utf8ByteSize = s.utf8ByteSize + 2 := by
  simp only [Wire.symbol, Wire.body, Wire.label, String.utf8ByteSize_append, literal_width]
  omega

/-- ZIP 221 requests enter the provider only with bounded packed leaf
coordinates, the History-only field layout, and room for the echoed digest. -/
theorem checked_request_capacity {job phase call q}
    (checked : checkedRequest job phase call = .ok q) : RequestCapacity q := by
  unfold checkedRequest at checked
  split at checked
  · rename_i limits
    cases checked
    simp only [withinLimits, Bool.and_eq_true, decide_eq_true_eq] at limits
    obtain ⟨⟨⟨⟨⟨jobLt, _⟩, range⟩, _⟩, width⟩, _⟩ := limits
    have bytes := format_width call.epoch.format
    have index : call.start * 2 ^ 32 + call.leaves < 2 ^ 64 := by
      change call.start + call.leaves < 4294967296 at range
      change call.start * 4294967296 + call.leaves < 18446744073709551616
      omega
    have occurrence : phase.occurrence ≤ 1 := by cases phase <;> decide
    have jobDigits := nat_decimal_bytes (digits := 20) (by decide)
      (Nat.lt_of_lt_of_le jobLt (by decide : jobBound ≤ 10 ^ 20))
    have indexDigits := nat_decimal_bytes (digits := 20) (by decide)
      (Nat.lt_of_lt_of_le index (by decide : 2 ^ 64 ≤ 10 ^ 20))
    have occurrenceDigits := nat_decimal_bytes (digits := 1) (by decide)
      (show phase.occurrence < 10 ^ 1 by omega)
    have personalization := call.epoch.personalization.property
    have cap : maxFrameBytes = 2048 := rfl
    constructor
    · exact jobLt
    · exact occurrence
    · exact index
    · cases call.role <;> simp [stage]
    · rfl
    · rfl
    · cases role : call.role <;> simp [role, stage] at width ⊢ <;> omega
    · have input : call.message.size ≤ 634 := by
        cases role : call.role <;> simp [role] at width <;> omega
      cases call.role <;>
        simp only [requestLine, requestWire, wireFields, Option.toList, List.map_nil, List.append_nil,
          singleton_line, object_body, field_bytes, nat_bytes, symbol_bytes, literal_width,
          CompactJson.joinAcc, String.utf8ByteSize_append, wire_hex_bytes,
          stage, SignatureDigest.stageName, personalization, cap] <;> omega
    · intro digest
      have input : call.message.size ≤ 634 := by
        cases role : call.role <;> simp [role] at width <;> omega
      have digestWidth := digest.property
      cases call.role <;>
        simp only [replyLine, replyWire, wireFields, Option.toList, List.map_nil, List.append_nil, List.cons_append,
          List.nil_append, singleton_line, object_body, field_bytes, nat_bytes, symbol_bytes, literal_width,
          CompactJson.joinAcc, String.utf8ByteSize_append, wire_hex_bytes,
          stage, SignatureDigest.stageName, personalization, digestWidth, cap] <;> omega
  · cases checked

end Zcash.Runtime.Historical.History
