module

public import Zcash.Header.Offline.Exec
public import Zcash.Upgrades.Offline

@[expose] public section

namespace Zcash.Header.Offline

open Zcash.Network.Offline Zcash.Upgrades.Offline

/-- Precisely the contexts that the total checker classifies as incomplete. -/
def HeaderContextMissing (header : Header) (suppliedContext : Option HeaderContext) : Prop :=
  HeaderShape header ∧
    match suppliedContext with
    | none => True
    | some context => ¬ ParentContextComplete header context

/-- Precisely the fully supplied cases that the total checker rejects. -/
def HeaderRejected (provider : HeaderPrimitiveProvider) (header : Header)
    (suppliedContext : Option HeaderContext) : Prop :=
  ¬ HeaderShape header ∨
    ∃ context, suppliedContext = some context ∧ HeaderShape header ∧
      ParentContextComplete header context ∧ ¬ HeaderCoreAccepted provider header context


/-- Acceptance for a supplied context is exactly the independently stated header meaning. -/
theorem checkHeader_accept_iff (provider : HeaderPrimitiveProvider) (header : Header)
    (context : HeaderContext) :
    checkHeader provider header (some context) = .accept ↔ HeaderMeaning provider header context := by
  by_cases shape : HeaderShape header
  · by_cases complete : ParentContextComplete header context
    · by_cases core : HeaderCoreAccepted provider header context <;>
        simp [checkHeader, HeaderMeaning, shape, complete, core]
    · simp [checkHeader, HeaderMeaning, shape, complete]
  · simp [checkHeader, HeaderMeaning, shape]

/-- No supplied context is classified as incomplete rather than accepted or rejected. -/
theorem checkHeader_none_incomplete (provider : HeaderPrimitiveProvider) (header : Header)
    (shape : HeaderShape header) :
    checkHeader provider header none = .incompleteContext := by
  simp [checkHeader, shape]

/-- The acceptance direction is sound: accepted headers satisfy every independently named rule. -/
theorem checkHeader_sound (provider : HeaderPrimitiveProvider) (header : Header)
    (context : HeaderContext)
    (accepted : checkHeader provider header (some context) = .accept) :
    HeaderMeaning provider header context :=
  (checkHeader_accept_iff provider header context).mp accepted

/-- The acceptance direction is complete: a header satisfying every rule is accepted. -/
theorem checkHeader_complete (provider : HeaderPrimitiveProvider) (header : Header)
    (context : HeaderContext)
    (meaning : HeaderMeaning provider header context) :
    checkHeader provider header (some context) = .accept :=
  (checkHeader_accept_iff provider header context).mpr meaning

/-- Incomplete contexts have a separate, total classification. -/
theorem checkHeader_incomplete_iff (provider : HeaderPrimitiveProvider) (header : Header)
    (suppliedContext : Option HeaderContext) :
    checkHeader provider header suppliedContext = .incompleteContext ↔
      HeaderContextMissing header suppliedContext := by
  cases suppliedContext with
  | none =>
      by_cases shape : HeaderShape header <;>
        simp [checkHeader, HeaderContextMissing, shape]
  | some context =>
      by_cases shape : HeaderShape header
      · by_cases complete : ParentContextComplete header context
        · by_cases core : HeaderCoreAccepted provider header context <;>
            simp [checkHeader, HeaderContextMissing, shape, complete, core]
        · simp [checkHeader, HeaderContextMissing, shape, complete]
      · simp [checkHeader, HeaderContextMissing, shape]

/-- Rejection is neither conflated with missing ancestry nor hidden behind a Boolean validity flag. -/
theorem checkHeader_reject_iff (provider : HeaderPrimitiveProvider) (header : Header)
    (suppliedContext : Option HeaderContext) :
    checkHeader provider header suppliedContext = .reject ↔
      HeaderRejected provider header suppliedContext := by
  cases suppliedContext with
  | none =>
      by_cases shape : HeaderShape header <;>
        simp [checkHeader, HeaderRejected, shape]
  | some context =>
      by_cases shape : HeaderShape header
      · by_cases complete : ParentContextComplete header context
        · by_cases core : HeaderCoreAccepted provider header context <;>
            simp [checkHeader, HeaderRejected, shape, complete, core]
        · simp [checkHeader, HeaderRejected, shape, complete]
      · simp [checkHeader, HeaderRejected, shape]

/-- The configured compact limit has the intended expanded target. -/
theorem targetLimit_decodes :
    decodeCompact targetLimitBits = some targetLimit := by
  decide

set_option maxRecDepth 4096 in
/-- Compact encoding of the configured limit is canonical, not merely target-equivalent. -/
theorem targetLimit_reencodes :
    encodeCompact targetLimit = some targetLimitBits := by
  decide

theorem targetLimit_canonical : CanonicalCompact targetLimitBits := by
  unfold CanonicalCompact
  rw [targetLimit_decodes]
  exact targetLimit_reencodes

/-- Exact byte-boundary rounding follows Zebra's `bits / 8 + 1` compact encoder. -/
theorem compact_byte_boundary_roundtrip :
    decodeCompact 0x0200ff00 = some 255 ∧ encodeCompact 255 = some 0x0200ff00 := by
  decide

/-- The signed compact mantissa is rejected before proof-of-work comparison. -/
theorem compact_sign_bit_rejected : decodeCompact 0x1d800001 = none := by
  decide

/-- A zero compact target is rejected rather than treated as a zero-work target. -/
theorem compact_zero_rejected : decodeCompact 0 = none := by
  decide

/-- ZIP-208's configured offline NU7 gap is strictly greater than 450 seconds. -/
theorem minimum_difficulty_gap_strict :
    isMinimumDifficultyBlock (minimumDifficultyStart 299_188) 450 0 = false ∧
      isMinimumDifficultyBlock (minimumDifficultyStart 299_188) 451 0 = true := by
  decide


/-- A syntactically malformed header is rejected even if ancestry is unavailable. -/
def malformedHeader : Header := {
  version := 3
  previousHash := []
  merkleRoot := []
  commitment := []
  time := 0
  bits := 0
  nonce := []
  solution := []
}

theorem malformedHeader_rejected (provider : HeaderPrimitiveProvider) :
    checkHeader provider malformedHeader none = .reject := by
  simp [checkHeader, malformedHeader, HeaderShape]

end Zcash.Header.Offline
