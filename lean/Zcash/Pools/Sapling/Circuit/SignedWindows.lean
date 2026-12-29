module

public import Zcash.Pools.Sapling.Circuit.SignedWindowsGadgets
public import Zcash.Pools.Sapling.Circuit.MontgomeryMap
public import Zcash.Pools.Sapling.Circuit.SignedBounds

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.SignedWindows

open Statement Statement.Jubjub R1CS GadgetRows MontgomeryGadget
open Zcash.Primitives.Pedersen
open Zcash.Primitives.Pedersen.Protocol (segmentMeaning)

abbrev segmentSum (bits : BitVec width) (first len : Nat) (base : Affine) : Affine :=
  encode bits first len • base

private theorem linkedPort (σ : Var → Fr) (h1 : σ one = 1) (p : Port) (b : Bool)
    (h : (p.lc 1).eval σ = bit b) : p.Boolean σ ∧ p.read σ = b := by
  cases p with
  | constant c =>
    have e : ((Selector.constant c).lc 1).eval σ = bit c := by
      cases c <;> simp [Selector.lc, h1, bit]
    exact ⟨True.intro, by simpa only [Selector.read, readBit_bit] using congrArg readBit (e.symm.trans h)⟩
  | wire v =>
    have e : σ v = bit b := by simpa [Selector.lc] using h
    simp [Selector.Boolean, Selector.read, e]

/-- The window equations fix the signed table image, independently of
    whether each port is a literal or an externally constrained bit. -/
theorem windowAt_iff (σ : Var → Fr) (h1 : σ one = 1) (bits : BitVec width)
    (base : Affine) (ports : Nat → Port) (chunk aux : Nat)
    (ha : ((ports (3 * chunk)).lc 1).eval σ = bit (bits.getLsbD (3 * chunk)))
    (hb : ((ports (3 * chunk + 1)).lc 1).eval σ = bit (bits.getLsbD (3 * chunk + 1)))
    (hs : ((ports (3 * chunk + 2)).lc 1).eval σ = bit (bits.getLsbD (3 * chunk + 2))) :
    Holds σ (windowAt base ports chunk aux).rows ↔
      Holds σ (lookupAnd (ports (3 * chunk)) (ports (3 * chunk + 1)) (.aux (aux + 1))).2 ∧
      (windowAt base ports chunk aux).out.eval σ = image (window bits chunk • base) := by
  have ba := linkedPort σ h1 _ _ ha
  have bb := linkedPort σ h1 _ _ hb
  have bs := linkedPort σ h1 _ _ hs
  simpa only [windowAt, window, ba.2, bb.2, bs.2, signedEntry_windowTable] using
    lookup_iff σ h1 (fun i => (windowTable base)[i.val]) _ _ _ aux ba.1 bb.1 bs.1

/-- Both directions apply on the reached affine chart with its nonzero
    denominators. In reverse they give lambda, x′ and y′ for the local add. -/
theorem addRows_image_iff (σ : Var → Fr) (h1 : σ one = 1) (a b : PointLC) (lambda : Var)
    (out : XY) (p q : Affine) (ha : a.eval σ = image p) (hb : b.eval σ = image q)
    (hp : p.x ≠ 0) (hq : q.x ≠ 0) (hr : (p + q).x ≠ 0) (hne : p ≠ q) (hneg : p ≠ -q) :
    Holds σ (addRows a b lambda out) ↔
      σ lambda = slope (image p) (image q) ∧ (PointLC.ofXY out).eval σ = image (p + q) := by
  rw [addRows_iff σ h1, ha, hb]
  exact addition_image_iff p q hp hq hr hne hneg _ _

/-- In reverse, write the two Edwards coordinates into the conversion slots. -/
theorem conversionRows_image_iff (σ : Var → Fr) (h1 : σ one = 1) (p : PointLC) (out : XY)
    (a : Affine) (hp : p.eval σ = image a) (hx : a.x ≠ 0) :
    Holds σ (conversionRows p out) ↔ Reads σ out a := by
  rw [conversionRows_iff σ h1, hp]
  exact conversion_image_iff a hx _ _

private theorem compileTail_reads (bits : BitVec width) (first i : Nat) (ports : Nat → Port)
    (σ : Var → Fr) (hi : i < 4) (h1 : σ one = 1) (n j aux : Nat) (acc : PointLC)
    (hpos : 0 < j) (hmax : j + n ≤ 63)
    (hbits : ∀ k, 3 * (first + j) ≤ k → k < 3 * (first + (j + n)) →
      ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hacc : acc.eval σ = image (segmentSum bits first j (segmentMeaning i)))
    (h : Holds σ (compileTail ports n ((16 : Int)^j • segmentMeaning i) (first + j) aux acc).rows) :
    Reads σ (compileTail ports n ((16 : Int)^j • segmentMeaning i) (first + j) aux acc).out
      (segmentSum bits first (j + n) (segmentMeaning i)) := by
  induction n generalizing j aux acc with
  | zero =>
    rw [compileTail] at h ⊢
    exact (conversionRows_image_iff σ h1 _ _ _ hacc
      (SignedBounds.prefix_x_ne_zero bits first j i hi hpos (by omega))).mp h
  | succ n ih =>
    let base := (16 : Int)^j • segmentMeaning i
    let w := windowAt base ports (first + j) aux
    let out := adjacentPair (w.next + 1)
    simp only [compileTail, holds_append] at h ⊢
    have hw : w.out.eval σ = image (window bits (first + j) • base) :=
      ((windowAt_iff σ h1 bits base ports (first + j) aux (hbits _ (by omega) (by omega))
        (hbits _ (by omega) (by omega)) (hbits _ (by omega) (by omega))).mp h.1.1).2
    have domain := SignedBounds.step bits first j i hi hpos (by omega)
    have sumX : (window bits (first + j) • base + segmentSum bits first j (segmentMeaning i)).x ≠ 0 := by
      rw [add_comm]
      exact domain.sumX
    have notOpposite : window bits (first + j) • base ≠ -segmentSum bits first j (segmentMeaning i) := by
      intro e
      apply domain.notOpposite
      change segmentSum bits first j (segmentMeaning i) = -(window bits (first + j) • base)
      rw [e, neg_neg]
    have hadd := (addRows_image_iff σ h1 w.out acc (.aux w.next) out _ _ hw hacc
      domain.digitX domain.prefixX sumX domain.distinct.symm notOpposite).mp h.1.2
    have hnew : (PointLC.ofXY out).eval σ = image (segmentSum bits first (j + 1) (segmentMeaning i)) := by
      rw [hadd.2, add_comm, SignedBounds.append_smul]
    have hbase : nextBase base = (16 : Int)^(j + 1) • segmentMeaning i := by
      rw [nextBase_eq, pow_succ', mul_zsmul]
    have htail := h.2
    rw [hbase, Nat.add_assoc] at htail ⊢
    have result := ih (j + 1) (w.next + 3) (.ofXY out) (by omega) (by omega)
      (fun k lo up => hbits k (by omega) (by omega)) hnew htail
    simpa only [show j + 1 + n = j + (n + 1) by omega] using result

/-- Soundness of every reached segment, on arbitrary satisfying rows.
    `first` does not constrain the advice: any assignment of literal or
    positive bit ports is admitted when their evaluations equal their bits. -/
theorem compile_reads (bits : BitVec width) (first len i aux : Nat) (ports : Nat → Port)
    (σ : Var → Fr) (hi : i < 4) (hlen : 0 < len) (hmax : len ≤ 63) (h1 : σ one = 1)
    (hbits : ∀ k, 3 * first ≤ k → k < 3 * (first + len) → ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (h : Holds σ (compile (segmentMeaning i) ports first len aux).rows) :
    Reads σ (compile (segmentMeaning i) ports first len aux).out (segmentSum bits first len (segmentMeaning i)) := by
  let w := windowAt (segmentMeaning i) ports first aux
  simp only [compile, holds_append] at h ⊢
  have hw : w.out.eval σ = image (segmentSum bits first 1 (segmentMeaning i)) := by
    simpa only [segmentSum, Zcash.Primitives.Pedersen.encode, mul_zero, add_zero] using
      ((windowAt_iff σ h1 bits (segmentMeaning i) ports first aux (hbits _ (by omega) (by omega))
        (hbits _ (by omega) (by omega)) (hbits _ (by omega) (by omega))).mp h.1).2
  have ht := compileTail_reads bits first i ports σ hi h1 (len - 1) 1 w.next w.out (by omega)
    (by omega) (fun k lo up => hbits k (by omega) (by omega)) hw
  have result := ht (by simpa only [pow_one, ← nextBase_eq] using h.2)
  simpa only [pow_one, ← nextBase_eq, show 1 + (len - 1) = len by omega] using result

/-- The SDK segmentation is the independent weighted-sum specification. -/
theorem compile_segment_reads (bits : BitVec width) (i aux : Nat) (ports : Nat → Port)
    (σ : Var → Fr) (hi : i < 4) (hlen : 0 < segmentLength width i) (h1 : σ one = 1)
    (hbits : ∀ k, 3 * (63 * i) ≤ k → k < 3 * (63 * i + segmentLength width i) →
      ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (h : Holds σ (compile (segmentMeaning i) ports (63 * i) (segmentLength width i) aux).rows) :
    Reads σ (compile (segmentMeaning i) ports (63 * i) (segmentLength width i) aux).out
      (segment bits i • segmentMeaning i) := by
  rw [← SignedBounds.segment_smul bits i (segmentMeaning i)]
  exact compile_reads bits _ _ i aux ports σ hi hlen (Nat.min_le_left ..) h1 hbits h

end Zcash.Pools.Sapling.Circuit.SignedWindows
