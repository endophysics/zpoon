module

public import Zcash.Pools.Sapling.Circuit.SignedWindowsLocality

public section

namespace Zcash.Pools.Sapling.Circuit.SignedWindows

open Statement Statement.Jubjub R1CS GadgetRows MontgomeryGadget WitnessPatch
open Zcash.Primitives.Pedersen
open Zcash.Primitives.Pedersen.Protocol (segmentMeaning)

private def preValues (σ : Var → Fr) (a b : Port) : Array Fr :=
  match a, b with
  | .wire _, .wire _ => #[bit (a.read σ && b.read σ)]
  | _, _ => #[]

private def windowCoord (σ : Var → Fr) (ports : Nat → Port) (base : Affine) (chunk : Nat) : Coord :=
  image (signedDigit ((ports (3 * chunk)).read σ) ((ports (3 * chunk + 1)).read σ)
    ((ports (3 * chunk + 2)).read σ) • base)

private def windowValues (σ : Var → Fr) (ports : Nat → Port) (chunk : Nat) (w : Coord) : Array Fr :=
  #[w.y] ++ preValues σ (ports (3 * chunk)) (ports (3 * chunk + 1))

private def addWitness (a b : Coord) : Fr × Coord :=
  let m := slope a b
  let x := m*m - coefficient - a.x - b.x
  (m, ⟨x, (a.x - x)*m - a.y⟩)

private def tailValues (σ : Var → Fr) (ports : Nat → Port) :
    Nat → Affine → Nat → Coord → Array Fr → Array Fr
  | 0, _, _, acc, vals =>
    let (u, v) := edwardsCoordinates acc
    vals ++ #[u, v]
  | n + 1, base, chunk, acc, vals =>
    let w := windowCoord σ ports base chunk
    let (m, p) := addWitness w acc
    tailValues σ ports n (nextBase base) (chunk + 1) p
      (vals ++ (windowValues σ ports chunk w ++ #[m, p.x, p.y]))

/-- Emit precisely the segment's auxiliary slots in allocation order. The
    incoming selectors are read from `σ`, not from a provisional assignment
    to the region. The Montgomery scan computes each secant only once. -/
def segmentValues (σ : Var → Fr) (ports : Nat → Port) (first len i : Nat) : Array Fr :=
  let base := segmentMeaning i
  let w := windowCoord σ ports base first
  tailValues σ ports (len - 1) (nextBase base) (first + 1) w (windowValues σ ports first w)

/-- Only selector readings, not other values in the ambient valuation,
    influence the emitted region. -/
theorem segmentValues_congr {σ τ : Var → Fr} {ports : Nat → Port} {first len i : Nat}
    (h : ∀ k, (ports k).read σ = (ports k).read τ) :
    segmentValues σ ports first len i = segmentValues τ ports first len i := by
  have coord (base : Affine) (k : Nat) :
      windowCoord σ ports base k = windowCoord τ ports base k := by
    simp only [windowCoord, h]
  have values (k : Nat) (w : Coord) :
      windowValues σ ports k w = windowValues τ ports k w := by
    have ha := h (3 * k)
    have hb := h (3 * k + 1)
    unfold windowValues
    revert ha hb
    cases ports (3 * k) <;> cases ports (3 * k + 1) <;> intro ha hb <;> try rfl
    simp only [preValues, ha, hb]
  have tail (n : Nat) (base : Affine) (k : Nat) (acc : Coord) (vals : Array Fr) :
      tailValues σ ports n base k acc vals = tailValues τ ports n base k acc vals := by
    induction n generalizing base k acc vals with
    | zero => rfl
    | succ n ih => simp only [tailValues, coord, values, ih]
  simp only [segmentValues, coord, values, tail]

private theorem tailValues_prefix (σ : Var → Fr) (ports : Nat → Port) (n : Nat)
    (base : Affine) (chunk : Nat) (acc : Coord) (vals : Array Fr) :
    tailValues σ ports n base chunk acc vals = vals ++ tailValues σ ports n base chunk acc #[] := by
  induction n generalizing base chunk acc vals with
  | zero => simp [tailValues]
  | succ n ih =>
    let w := windowCoord σ ports base chunk
    let p := addWitness w acc
    let a := windowValues σ ports chunk w ++ #[p.1, p.2.x, p.2.y]
    change tailValues σ ports n (nextBase base) (chunk + 1) p.2 (vals ++ a) =
      vals ++ tailValues σ ports n (nextBase base) (chunk + 1) p.2 (#[] ++ a)
    rw [Array.empty_append, ih _ _ _ (vals ++ a), ih _ _ _ a, Array.append_assoc]

private theorem preValues_size (σ : Var → Fr) (a b : Port) (v : Var) :
    (preValues σ a b).size = (lookupAnd a b v).2.length := by
  cases a with
  | constant a =>
    cases b with
    | constant b => cases a <;> cases b <;> rfl
    | wire b => cases a <;> rfl
  | wire a => cases b with
    | constant b => cases b <;> rfl
    | wire b => rfl

private theorem windowValues_size (σ : Var → Fr) (ports : Nat → Port) (base : Affine)
    (chunk aux : Nat) (w : Coord) :
    aux + (windowValues σ ports chunk w).size = (windowAt base ports chunk aux).next := by
  simp [windowValues, windowAt, lookup, preValues_size σ _ _ (.aux (aux + 1)), Nat.add_assoc]

private theorem tailValues_size (σ : Var → Fr) (ports : Nat → Port) (n : Nat)
    (base : Affine) (chunk aux : Nat) (acc : Coord) (inLC : PointLC) (vals : Array Fr) :
    aux + (tailValues σ ports n base chunk acc vals).size =
      (compileTail ports n base chunk (aux + vals.size) inLC).next := by
  induction n generalizing base chunk aux acc inLC vals with
  | zero => simp [tailValues, compileTail, Nat.add_assoc]
  | succ n ih =>
    let w := windowCoord σ ports base chunk
    let p := addWitness w acc
    let a := windowValues σ ports chunk w
    let b := #[p.1, p.2.x, p.2.y]
    let next := (windowAt base ports chunk (aux + vals.size)).next
    have hw : (aux + vals.size) + a.size = next := windowValues_size σ ports base chunk _ w
    have e : aux + (vals ++ (a ++ b)).size = next + 3 := by
      simp only [Array.size_append, show b.size = 3 from rfl]
      omega
    change aux + (tailValues σ ports n (nextBase base) (chunk + 1) p.2 (vals ++ (a ++ b))).size =
      (compileTail ports n (nextBase base) (chunk + 1) (next + 3)
        (.ofXY (adjacentPair (next + 1)))).next
    rw [ih, e]

/-- The patch ends immediately before the first unused auxiliary slot. -/
theorem segmentValues_next (σ : Var → Fr) (ports : Nat → Port) (first len i aux : Nat) :
    aux + (segmentValues σ ports first len i).size = (compile (segmentMeaning i) ports first len aux).next := by
  let w := windowCoord σ ports (segmentMeaning i) first
  let a := windowAt (segmentMeaning i) ports first aux
  simp only [segmentValues, compile]
  rw [tailValues_size σ ports _ _ _ _ _ a.out, windowValues_size σ ports (segmentMeaning i)]

/-- Exactly one emitted auxiliary slot per row, including constant windows. -/
theorem segmentValues_size (σ : Var → Fr) (ports : Nat → Port) (first len i aux : Nat) :
    (segmentValues σ ports first len i).size = (compile (segmentMeaning i) ports first len aux).rows.length := by
  have a := segmentValues_next σ ports first len i aux
  have b := (compile_layout (segmentMeaning i) ports first len aux).1
  omega

theorem segmentValues_preserves_aux (σ : Var → Fr) (ports : Nat → Port) (first len i aux j : Nat)
    (h : j < aux ∨ (compile (segmentMeaning i) ports first len aux).next ≤ j) :
    overlay σ aux (segmentValues σ ports first len i) (.aux j) = σ (.aux j) := by
  rcases h with h | h
  · exact overlay_aux_below _ _ _ h
  · exact overlay_aux_above _ _ _ (segmentValues_next σ ports first len i aux ▸ h)

private def Written (τ : Var → Fr) (aux : Nat) (vals : Array Fr) : Prop :=
  ∀ j (h : j < vals.size), τ (.aux (aux + j)) = vals[j]

private theorem Written.split (τ : Var → Fr) (aux : Nat) (a b : Array Fr)
    (h : Written τ aux (a ++ b)) : Written τ aux a ∧ Written τ (aux + a.size) b := by
  constructor
  · intro j hj
    have e := h j (by simp; omega)
    rw [Array.getElem_append_left hj] at e
    exact e
  · intro j hj
    have e := h (a.size + j) (by simp; omega)
    rw [Array.getElem_append_right (Nat.le_add_right a.size j)] at e
    simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using e

private theorem overlay_written (σ : Var → Fr) (aux : Nat) (a : Array Fr) :
    Written (overlay σ aux a) aux a := by
  intro j hj
  simpa only [Nat.add_sub_cancel_left] using
    overlay_aux_inside σ aux a (j := aux + j) (by omega) (by omega)

private theorem selector_bit (τ : Var → Fr) (h1 : τ one = 1) (s : Port) (b : Bool)
    (h : (s.lc 1).eval τ = bit b) : s.Boolean τ ∧ s.read τ = b := by
  cases s with
  | constant c =>
    have e : ((Selector.constant c).lc 1).eval τ = bit c := by
      cases c <;> simp [Selector.lc, h1, bit]
    exact ⟨True.intro, by simpa only [Selector.read, readBit_bit] using congrArg readBit (e.symm.trans h)⟩
  | wire v =>
    have e : τ v = bit b := by simpa [Selector.lc] using h
    simp [Selector.Boolean, Selector.read, e]

private theorem preValues_holds (σ τ : Var → Fr) (a b : Port) (aux : Nat)
    (ha : a.Boolean τ) (hb : b.Boolean τ) (ea : a.read σ = a.read τ) (eb : b.read σ = b.read τ)
    (h : Written τ aux (preValues σ a b)) : Holds τ (lookupAnd a b (.aux aux)).2 := by
  cases a with
  | constant a =>
    cases b with
    | constant b => cases a <;> cases b <;> simp [lookupAnd]
    | wire b => cases a <;> simp [lookupAnd]
  | wire a =>
    cases b with
    | constant b => cases b <;> simp [lookupAnd]
    | wire b =>
      apply (lookupAnd_wire_iff τ a b _).mpr
      change bit ((Selector.wire a).read τ) = τ a at ha
      change bit ((Selector.wire b).read τ) = τ b at hb
      rw [← ha, ← hb, ← ea, ← eb]
      symm
      apply (and_row _ _ _).mpr
      exact h 0 (by simp [preValues])

private theorem window_filled (σ τ : Var → Fr) (h1 : τ one = 1) (bits : BitVec width)
    (base : Affine) (ports : Nat → Port) (chunk aux : Nat)
    (hσ : ∀ k, 3 * chunk ≤ k → k < 3 * (chunk + 1) → ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hτ : ∀ k, 3 * chunk ≤ k → k < 3 * (chunk + 1) → ((ports k).lc 1).eval τ = bit (bits.getLsbD k))
    (hσ1 : σ one = 1)
    (hw : Written τ aux (windowValues σ ports chunk (windowCoord σ ports base chunk))) :
    Holds τ (windowAt base ports chunk aux).rows ∧
      (windowAt base ports chunk aux).out.eval τ = image (window bits chunk • base) ∧
      windowCoord σ ports base chunk = image (window bits chunk • base) := by
  let a := ports (3 * chunk)
  let b := ports (3 * chunk + 1)
  let s := ports (3 * chunk + 2)
  have ea := hτ (3 * chunk) (by omega) (by omega)
  have eb := hτ (3 * chunk + 1) (by omega) (by omega)
  have es := hτ (3 * chunk + 2) (by omega) (by omega)
  have aa := selector_bit τ h1 a _ ea
  have bb := selector_bit τ h1 b _ eb
  have ss := selector_bit τ h1 s _ es
  have a0 := (selector_bit σ hσ1 a _ (hσ (3 * chunk) (by omega) (by omega))).2
  have b0 := (selector_bit σ hσ1 b _ (hσ (3 * chunk + 1) (by omega) (by omega))).2
  have s0 := (selector_bit σ hσ1 s _ (hσ (3 * chunk + 2) (by omega) (by omega))).2
  have hcoord : windowCoord σ ports base chunk = image (window bits chunk • base) := by
    change image (signedDigit (a.read σ) (b.read σ) (s.read σ) • base) = _
    rw [a0, b0, s0]
    rfl
  obtain ⟨hy, hp⟩ := Written.split τ aux _ _ hw
  have hpre := preValues_holds σ τ a b (aux + 1) aa.1 bb.1 (a0.trans aa.2.symm) (b0.trans bb.2.symm) hp
  have hrow : Holds τ (windowAt base ports chunk aux).rows := by
    apply (lookup_values_iff τ h1 (fun i => (windowTable base)[i.val]) a b s aux aa.1 bb.1 ss.1).mpr
    refine ⟨hpre, ?_⟩
    rw [aa.2, bb.2, ss.2, signedEntry_windowTable]
    have e : τ (.aux aux) = (windowCoord σ ports base chunk).y := by
      simpa using hy 0 (by simp)
    rw [e, hcoord]
    rfl
  exact ⟨hrow, ((windowAt_iff τ h1 bits base ports chunk aux ea eb es).mp hrow).2, hcoord⟩

private theorem tail_filled (σ τ : Var → Fr) (hσ1 : σ one = 1) (hτ1 : τ one = 1)
    (bits : BitVec width) (ports : Nat → Port) (first i n j aux : Nat) (inLC : PointLC) (acc : Coord)
    (hi : i < 4) (hj : 0 < j) (hmax : j + n ≤ 63)
    (hσ : ∀ k, 3 * (first + j) ≤ k → k < 3 * (first + (j + n)) → ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hτ : ∀ k, 3 * (first + j) ≤ k → k < 3 * (first + (j + n)) → ((ports k).lc 1).eval τ = bit (bits.getLsbD k))
    (hacc : acc = image (segmentSum bits first j (segmentMeaning i))) (hin : inLC.eval τ = acc)
    (hw : Written τ aux (tailValues σ ports n ((16 : Int)^j • segmentMeaning i) (first + j) acc #[])) :
    let c := compileTail ports n ((16 : Int)^j • segmentMeaning i) (first + j) aux inLC
    Holds τ c.rows ∧ Reads τ c.out (segmentSum bits first (j + n) (segmentMeaning i)) := by
  induction n generalizing j aux inLC acc with
  | zero =>
    let p := segmentSum bits first j (segmentMeaning i)
    let xy := edwardsCoordinates acc
    have h : Written τ aux #[xy.1, xy.2] := by simpa [tailValues, xy] using hw
    have hx : τ (.aux aux) = xy.1 := by simpa using h 0 (by simp)
    have hy : τ (.aux (aux + 1)) = xy.2 := h 1 (by simp)
    have px : p.x ≠ 0 := SignedBounds.prefix_x_ne_zero bits first j i hi hj (by omega)
    obtain ⟨dy, dx⟩ := image_denominators p px
    have he : Conversion (image p) xy.1 xy.2 := (conversion_iff _ _ _ dy dx).mpr (by
      dsimp only [xy]
      rw [hacc]
      exact ⟨rfl, rfl⟩)
    let out := adjacentPair aux
    have hr : Holds τ (conversionRows inLC out) := (conversionRows_iff τ hτ1 _ _).mpr (by
      change Conversion (inLC.eval τ) (τ (.aux aux)) (τ (.aux (aux + 1)))
      rw [hin, hacc, hx, hy]
      exact he)
    simpa only [compileTail, Nat.add_zero] using
      And.intro hr ((conversionRows_image_iff τ hτ1 inLC out p (hin.trans hacc) px).mp hr)
  | succ n ih =>
    let base := (16 : Int)^j • segmentMeaning i
    let w := windowCoord σ ports base (first + j)
    let p := addWitness w acc
    let a := windowValues σ ports (first + j) w
    let b := #[p.1, p.2.x, p.2.y]
    let wc := windowAt base ports (first + j) aux
    let out := adjacentPair (wc.next + 1)
    have hs : aux + a.size = wc.next := windowValues_size σ ports base (first + j) aux w
    have hw' : Written τ aux (a ++ (b ++ tailValues σ ports n (nextBase base) (first + j + 1) p.2 #[])) := by
      change Written τ aux (tailValues σ ports n (nextBase base) (first + j + 1) p.2 (#[] ++ (a ++ b))) at hw
      rwa [Array.empty_append, tailValues_prefix, Array.append_assoc] at hw
    obtain ⟨wa, rest⟩ := Written.split τ aux _ _ hw'
    rw [hs] at rest
    obtain ⟨wb, wt⟩ := Written.split τ wc.next _ _ rest
    have hσ' : ∀ k, 3 * (first + j) ≤ k → k < 3 * (first + j + 1) →
        ((ports k).lc 1).eval σ = bit (bits.getLsbD k) := fun k lo up => hσ k lo (by omega)
    have hτ' : ∀ k, 3 * (first + j) ≤ k → k < 3 * (first + j + 1) →
        ((ports k).lc 1).eval τ = bit (bits.getLsbD k) := fun k lo up => hτ k lo (by omega)
    obtain ⟨rwindow, ewindow, hw_eq⟩ := window_filled σ τ hτ1 bits base ports (first + j) aux hσ' hτ' hσ1 wa
    let digit := window bits (first + j) • base
    let prior := segmentSum bits first j (segmentMeaning i)
    have d := SignedBounds.step bits first j i hi hj (by omega)
    have notOpposite : digit ≠ -prior := by
      intro e
      apply d.notOpposite
      change prior = -digit
      rw [e, neg_neg]
    have sumX : (digit + prior).x ≠ 0 := by rw [add_comm]; exact d.sumX
    have sum_eq : p.2 = image (digit + prior) := by
      change MontgomeryGadget.sum w acc = _
      rw [show w = image digit from hw_eq, hacc]
      exact sum_image digit prior d.digitX d.prefixX sumX d.distinct.symm notOpposite
    have hlambda : τ (.aux wc.next) = p.1 := by simpa [b] using wb 0 (by simp [b])
    have hout : (PointLC.ofXY out).eval τ = p.2 := by
      rw [eval_ofXY]
      refine congrArg₂ Coord.mk (wb 1 (by simp [b])) ?_
      change τ (.aux (wc.next + 2)) = p.2.y
      exact wb 2 (by simp [b])
    have radd : Holds τ (addRows wc.out inLC (.aux wc.next) out) :=
      (addRows_image_iff τ hτ1 wc.out inLC _ out digit prior ewindow (hin.trans hacc)
        d.digitX d.prefixX sumX d.distinct.symm notOpposite).mpr
        ⟨by rw [hlambda]; change slope w acc = _; rw [show w = image digit from hw_eq, hacc], hout.trans sum_eq⟩
    have hnew : p.2 = image (segmentSum bits first (j + 1) (segmentMeaning i)) := by
      rw [sum_eq, add_comm]
      exact congrArg image (SignedBounds.append_smul bits first j (segmentMeaning i))
    have hbase : nextBase base = (16 : Int)^(j + 1) • segmentMeaning i := by
      rw [nextBase_eq, pow_succ', mul_zsmul]
    have hchunk : first + j + 1 = first + (j + 1) := Nat.add_assoc ..
    change Written τ (wc.next + 3) _ at wt
    rw [hbase, hchunk] at wt
    obtain ⟨rtail, otail⟩ := ih (j + 1) (wc.next + 3) (.ofXY out) p.2 (by omega) (by omega)
      (fun k lo up => hσ k (by omega) (by omega)) (fun k lo up => hτ k (by omega) (by omega)) hnew hout wt
    simp only [compileTail, holds_append]
    rw [hbase, hchunk]
    exact ⟨⟨⟨rwindow, radd⟩, rtail⟩, by simpa only [show j + (n + 1) = j + 1 + n by omega] using otail⟩

/-- The deterministic segment patch satisfies the exact placed rows and
    writes the independent weighted-sum result. Its only inputs are the
    incoming bit selectors and the implicit leading one, all preserved by
    the overlay. No part of the overwritten region is read. -/
theorem segmentValues_correct (bits : BitVec width) (first len i aux : Nat) (ports : Nat → Port)
    (σ : Var → Fr) (hi : i < 4) (hlen : 0 < len) (hmax : len ≤ 63) (h1 : σ one = 1)
    (hbits : ∀ k, 3 * first ≤ k → k < 3 * (first + len) → ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hports : ∀ k a, 3 * first ≤ k → k < 3 * (first + len) → ports k = .wire (.aux a) →
      a < aux ∨ (compile (segmentMeaning i) ports first len aux).next ≤ a) :
    let c := compile (segmentMeaning i) ports first len aux
    let τ := overlay σ aux (segmentValues σ ports first len i)
    Holds τ c.rows ∧ Reads τ c.out (segmentSum bits first len (segmentMeaning i)) := by
  let base := segmentMeaning i
  let w := windowCoord σ ports base first
  let wc := windowAt base ports first aux
  let a := windowValues σ ports first w
  let τ := overlay σ aux (segmentValues σ ports first len i)
  have hτ1 : τ one = 1 := h1
  have hτ : ∀ k, 3 * first ≤ k → k < 3 * (first + len) → ((ports k).lc 1).eval τ = bit (bits.getLsbD k) := by
    intro k lo up
    have e := hbits k lo up
    cases hk : ports k with
    | constant b => cases b <;> simp [hk, Selector.lc, h1, hτ1] at e ⊢ <;> exact e
    | wire v =>
      cases v with
      | primary a => simpa [hk, Selector.lc, τ] using e
      | aux a =>
        simp only [Selector.lc, LC.eval_cons, eval_nil, one_mul, add_zero]
        rw [show τ (.aux a) = σ (.aux a) from
          segmentValues_preserves_aux σ ports first len i aux a (hports k a lo up hk)]
        simpa [hk, Selector.lc] using e
  have hw := overlay_written σ aux (segmentValues σ ports first len i)
  change Written τ aux (tailValues σ ports (len - 1) (nextBase base) (first + 1) w a) at hw
  rw [tailValues_prefix] at hw
  obtain ⟨wa, wt⟩ := Written.split τ aux _ _ hw
  have hs : aux + a.size = wc.next := windowValues_size σ ports base first aux w
  have hσ' : ∀ k, 3 * first ≤ k → k < 3 * (first + 1) → ((ports k).lc 1).eval σ = bit (bits.getLsbD k) :=
    fun k lo up => hbits k lo (by omega)
  have hτ' : ∀ k, 3 * first ≤ k → k < 3 * (first + 1) → ((ports k).lc 1).eval τ = bit (bits.getLsbD k) :=
    fun k lo up => hτ k lo (by omega)
  obtain ⟨rwindow, ewindow, hw_eq⟩ := window_filled σ τ hτ1 bits base ports first aux hσ' hτ' h1 wa
  have hw_init : w = image (segmentSum bits first 1 base) := by
    simpa only [segmentSum, Zcash.Primitives.Pedersen.encode, mul_zero, add_zero] using hw_eq
  rw [hs, nextBase_eq, ← pow_one (16 : Int)] at wt
  obtain ⟨rtail, otail⟩ := tail_filled σ τ h1 hτ1 bits ports first i (len - 1) 1 wc.next wc.out w hi (by omega)
    (by omega) (fun k lo up => hbits k (by omega) (by omega)) (fun k lo up => hτ k (by omega) (by omega))
    hw_init (ewindow.trans hw_eq.symm) wt
  simp only [compile, holds_append]
  simpa only [pow_one, ← nextBase_eq, show 1 + (len - 1) = len by omega] using
    And.intro (And.intro rwindow rtail) otail

/-- Specialized to the protocol's global chunk offset and segment weight. -/
theorem segmentValues_segment_correct (bits : BitVec width) (i aux : Nat) (ports : Nat → Port)
    (σ : Var → Fr) (hi : i < 4) (hlen : 0 < segmentLength width i) (h1 : σ one = 1)
    (hbits : ∀ k, 3 * (63 * i) ≤ k → k < 3 * (63 * i + segmentLength width i) →
      ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hports : ∀ k a, 3 * (63 * i) ≤ k → k < 3 * (63 * i + segmentLength width i) →
      ports k = .wire (.aux a) → a < aux ∨
        (compile (segmentMeaning i) ports (63 * i) (segmentLength width i) aux).next ≤ a) :
    let c := compile (segmentMeaning i) ports (63 * i) (segmentLength width i) aux
    let τ := overlay σ aux (segmentValues σ ports (63 * i) (segmentLength width i) i)
    Holds τ c.rows ∧ Reads τ c.out (segment bits i • segmentMeaning i) := by
  rw [← SignedBounds.segment_smul bits i (segmentMeaning i)]
  exact segmentValues_correct bits _ _ i aux ports σ hi hlen (Nat.min_le_left ..) h1 hbits hports

end Zcash.Pools.Sapling.Circuit.SignedWindows
