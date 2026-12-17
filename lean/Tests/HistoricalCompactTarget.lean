module

import Zcash.Header.CompactProofs

namespace Tests.HistoricalCompactTarget

open Zcash.Header.Compact

private theorem maxExponent34Source :
    SourceCompactTarget 0x220000ff (0xff * 256 ^ 31) := by
  unfold SourceCompactTarget
  decide

/-- The largest fitting target at exponent 34 has mathematical work one. -/
theorem maxExponent34_decodes :
    decodeCompact 0x220000ff = some (0xff * 256 ^ 31) :=
  (decodeCompact_eq_some_iff 0x220000ff _).mpr maxExponent34Source

private theorem maxExponent34SourceWork : SourceCompactWork 0x220000ff 1 :=
  ⟨_, maxExponent34Source, by decide⟩

theorem maxExponent34_work : workFor 0x220000ff = some 1 :=
  (workFor_eq_some_iff _ _).mpr maxExponent34SourceWork

theorem maxExponent34_noncanonical : canonicalBits 0x220000ff = false := by decide

theorem maxExponent34_canonicalizes : canonicalizeCompact 0x220000ff = some 0x2100ff00 := by decide

private theorem exponent33Source :
    SourceCompactTarget 0x2100ffff (0xffff * 256 ^ 30) := by
  unfold SourceCompactTarget
  decide

theorem exponent33_decodes :
    decodeCompact 0x2100ffff = some (0xffff * 256 ^ 30) :=
  (decodeCompact_eq_some_iff 0x2100ffff _).mpr exponent33Source

theorem exponent33_canonical : canonicalBits 0x2100ffff = true := by decide

private theorem exponent33SourceWork : SourceCompactWork 0x2100ffff 1 :=
  ⟨_, exponent33Source, by decide⟩

theorem exponent33_work : workFor 0x2100ffff = some 1 :=
  (workFor_eq_some_iff _ _).mpr exponent33SourceWork

private theorem exponent33SmallSource :
    SourceCompactTarget 0x21000001 (256 ^ 30) := by
  unfold SourceCompactTarget
  decide

theorem exponent33Small_decodes : decodeCompact 0x21000001 = some (256 ^ 30) :=
  (decodeCompact_eq_some_iff 0x21000001 _).mpr exponent33SmallSource

theorem exponent33Small_canonicalizes : canonicalizeCompact 0x21000001 = some 0x1f010000 := by decide

theorem exponent33Small_work : workFor 0x21000001 = some 65_535 := by decide

private theorem exponent34SmallSource :
    SourceCompactTarget 0x22000001 (256 ^ 31) := by
  unfold SourceCompactTarget
  decide

theorem exponent34Small_decodes : decodeCompact 0x22000001 = some (256 ^ 31) :=
  (decodeCompact_eq_some_iff 0x22000001 _).mpr exponent34SmallSource

theorem exponent34Small_canonicalizes : canonicalizeCompact 0x22000001 = some 0x20010000 := by decide

theorem exponent34Small_work : workFor 0x22000001 = some 255 := by decide

private theorem exponent33OverflowSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x21010000 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, _, targetBound⟩
  subst target
  exact (by decide : ¬ compactTarget 0x21010000 < 2 ^ 256) targetBound

private theorem exponent34OverflowSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x22000100 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, _, targetBound⟩
  subst target
  exact (by decide : ¬ compactTarget 0x22000100 < 2 ^ 256) targetBound

private theorem exponent35OverflowSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x23000001 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, _, targetBound⟩
  subst target
  exact (by decide : ¬ compactTarget 0x23000001 < 2 ^ 256) targetBound

private theorem fieldOverflowSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x1_00000000 target := by
  intro source
  unfold SourceCompactTarget at source
  exact (by decide : ¬ 0x1_00000000 < 2 ^ 32) source.1

private theorem negativeSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x1d800001 target := by
  intro source
  unfold SourceCompactTarget at source
  exact (by decide : ¬ compactNegative 0x1d800001 = false) source.2.1

private theorem zeroSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x03000000 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, targetPositive, _⟩
  subst target
  exact (by decide : ¬ 0 < compactTarget 0x03000000) targetPositive

private theorem rawZeroSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, targetPositive, _⟩
  subst target
  exact (by decide : ¬ 0 < compactTarget 0) targetPositive

private theorem underflowSourceRejects (target : Nat) :
    ¬ SourceCompactTarget 0x01000001 target := by
  intro source
  unfold SourceCompactTarget at source
  rcases source with ⟨_, _, targetEq, targetPositive, _⟩
  subst target
  exact (by decide : ¬ 0 < compactTarget 0x01000001) targetPositive

theorem fieldOverflow_rejected : decodeCompact 0x1_00000000 = none :=
  (decodeCompact_eq_none_iff _).mpr (by
    rintro ⟨target, source⟩
    exact fieldOverflowSourceRejects target source)

theorem negative_rejected : decodeCompact 0x1d800001 = none :=
  (decodeCompact_eq_none_iff _).mpr (by
    rintro ⟨target, source⟩
    exact negativeSourceRejects target source)

theorem zero_rejected : decodeCompact 0x03000000 = none :=
  (decodeCompact_eq_none_iff _).mpr (by
    rintro ⟨target, source⟩
    exact zeroSourceRejects target source)

theorem rawZero_rejected : decodeCompact 0 = none :=
  (decodeCompact_eq_none_iff _).mpr (by
    rintro ⟨target, source⟩
    exact rawZeroSourceRejects target source)

theorem underflow_rejected : decodeCompact 0x01000001 = none :=
  (decodeCompact_eq_none_iff _).mpr (by
    rintro ⟨target, source⟩
    exact underflowSourceRejects target source)

private theorem exponentTwoBoundarySource : SourceCompactTarget 0x02000100 1 := by
  unfold SourceCompactTarget
  decide

theorem exponentTwoBoundary_decodes : decodeCompact 0x02000100 = some 1 :=
  (decodeCompact_eq_some_iff 0x02000100 _).mpr exponentTwoBoundarySource

theorem exponentTwoBoundary_canonicalizes : canonicalizeCompact 0x02000100 = some 0x01010000 := by decide

private theorem mantissaBoundarySource :
    SourceCompactTarget 0x207fffff (0x7fffff * 256 ^ 29) := by
  unfold SourceCompactTarget
  decide

theorem mantissaBoundary_decodes :
    decodeCompact 0x207fffff = some (0x7fffff * 256 ^ 29) :=
  (decodeCompact_eq_some_iff _ _).mpr mantissaBoundarySource

private theorem lossyEncodedSource : SourceCompactTarget 0x04010203 0x01020300 := by
  unfold SourceCompactTarget
  decide

theorem lossy_encode : encodeCompact 0x01020304 = some 0x04010203 := by decide

theorem lossy_decode_uses_source_target : decodeCompact 0x04010203 = some 0x01020300 :=
  (decodeCompact_eq_some_iff 0x04010203 _).mpr lossyEncodedSource

theorem lossy_roundtrip_is_not_exact :
    decodeCompact 0x04010203 ≠ some 0x01020304 := by decide

end Tests.HistoricalCompactTarget
