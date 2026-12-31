module

public import Zcash.Pools.Sprout.Circuit.JoinSplitInput
public import Zcash.Pools.Sprout.Circuit.LayoutProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement

abbrev AmountValid (a b c : Vector Bit 64) (get : Lookup) : Prop :=
  BitsValid get a ∧ BitsValid get b ∧ BitsValid get c

abbrev WithinValueType (a b c : Vector Bit 64) (get : Lookup) : Prop := valueSum get a b c < 2 ^ 64

theorem sum_read_agrees {s : Build} {get other : Lookup} {a b c : Vector Bit 64}
    (h : s.Agrees get other) (ha : BitsBounds s a) (hb : BitsBounds s b) (hc : BitsBounds s c) :
    valueSum get a b c = valueSum other a b c := by
  simp only [valueSum, readAmount_agrees h ha, readAmount_agrees h hb, readAmount_agrees h hc]

theorem sumBound_stable {s : Build} {a b c : Vector Bit 64}
    (ha : BitsBounds s a) (hb : BitsBounds s b) (hc : BitsBounds s c) :
    Program.Stable s (WithinValueType a b c) := by
  intro x y he hv
  simpa only [WithinValueType, sum_read_agrees he ha hb hc] using hv

theorem balanceBound_flow (s : Build) (hw : s.system.WellFormed)
    (a b c : Vector Bit 64) (sum : UInt64) (ha : BitsBounds s a) (hb : BitsBounds s b) (hc : BitsBounds s c) :
    Program.Flow s (balanceBoundProgram a b c sum) (AmountValid a b c)
      (fun get => AmountValid a b c get ∧ valueSum get a b c = sum.toNat)
      (fun _ => WithinValueType a b c) (fun _ _ => True) := by
  let h := balanceBoundProgram_verified s a b c sum hw.1 ha hb hc
  have sound (get : Lookup) (one : get (.primary 0) = 1)
      (rows : ((balanceBoundProgram a b c sum).run s).2.RowsHold get) (hg : AmountValid a b c get) :
      WithinValueType a b c get := by
    obtain ⟨_, eq⟩ := balanceBoundProgram_sound s a b c sum get one rows hg.1 hg.2.1 hg.2.2
    unfold WithinValueType
    rw [eq]
    exact (readAmount get ((balanceBoundProgram a b c sum).run s).1).toNat_lt
  refine ⟨h.extends, h.fits, h.scoped, sound, ?_⟩
  intro hs hf hr hp
  obtain ⟨htf, htr, _⟩ := h.complete hs hf hr ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩
  have he := h.extends.agrees hf
  exact ⟨htf, htr, sound _ htf.one htr
    ⟨bitsValid_agrees he ha hp.1.1, bitsValid_agrees he hb hp.1.2.1, bitsValid_agrees he hc hp.1.2.2⟩,
    trivial⟩

theorem balance_flow (s : Build) (hw : s.system.WellFormed)
    (a b c d e f : Vector Bit 64)
    (ha : BitsBounds s a) (hb : BitsBounds s b) (hc : BitsBounds s c)
    (hd : BitsBounds s d) (he : BitsBounds s e) (hf : BitsBounds s f) :
    Program.Flow s (balanceProgram a b c d e f)
      (fun get => AmountValid a b c get ∧ AmountValid d e f get)
      (fun get => (AmountValid a b c get ∧ AmountValid d e f get) ∧
        valueSum get a b c = valueSum get d e f)
      (fun _ get => valueSum get a b c = valueSum get d e f) (fun _ _ => True) := by
  let h := balanceProgram_verified s a b c d e f hw.1 ha hb hc hd he hf
  refine ⟨h.extends, h.fits, h.scoped, ?_, ?_⟩
  · intro get hone hr hp
    exact balanceProgram_sound s get hone hr hp.1.1 hp.1.2.1 hp.1.2.2 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro hW hF hR hp
    obtain ⟨hf, hr, hEq⟩ := h.complete hW hF hR
      ⟨hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hp.2⟩
    exact ⟨hf, hr, hEq, trivial⟩

end Zcash.Pools.Sprout.Circuit.JoinSplit
