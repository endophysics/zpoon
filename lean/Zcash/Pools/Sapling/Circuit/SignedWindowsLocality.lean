module

public import Zcash.Pools.Sapling.Circuit.SignedWindows
public import Zcash.Pools.Sapling.Circuit.WitnessPatch

public section

namespace Zcash.Pools.Sapling.Circuit.SignedWindows

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch

private def LCBefore (n : Nat) (lc : LC) : Prop := ∀ t ∈ lc, Before n t.var

private def PointBefore (n : Nat) (p : PointLC) : Prop := LCBefore n p.x ∧ LCBefore n p.y

private def PortBefore (n : Nat) : Port → Prop
  | .constant _ => True
  | .wire v => Before n v

private theorem portBefore_of_aux (ports : Nat → Port) (k n : Nat)
    (h : ∀ a, ports k = .wire (.aux a) → a < n) : PortBefore n (ports k) := by
  cases e : ports k with
  | constant _ => trivial
  | wire v => cases v with
    | primary _ => trivial
    | aux a => exact h a e

private theorem portBefore_mono {lo hi : Nat} {s : Port} (h : lo ≤ hi) (b : PortBefore lo s) :
    PortBefore hi s := by
  cases s with
  | constant _ => trivial
  | wire _ => exact before_mono h b

@[simp] private theorem lcBefore_nil (n : Nat) : LCBefore n [] := by simp [LCBefore]

@[simp] private theorem lcBefore_cons (n : Nat) (t : Term) (ts : LC) :
    LCBefore n (t :: ts) ↔ Before n t.var ∧ LCBefore n ts := by simp [LCBefore]

@[simp] private theorem lcBefore_append (n : Nat) (a b : LC) :
    LCBefore n (a ++ b) ↔ LCBefore n a ∧ LCBefore n b := by simp [LCBefore, or_imp, forall_and]

@[simp] private theorem lcBefore_sel (n : Nat) (s : Port) (c : Fr) :
    LCBefore n (s.lc c) ↔ PortBefore n s := by
  cases s with
  | constant s => cases s <;> simp [Selector.lc, PortBefore, Before]
  | wire v => simp [Selector.lc, PortBefore]

@[simp] private theorem lcBefore_negative (n : Nat) (a : LC) :
    LCBefore n (negativeLC a) ↔ LCBefore n a := by simp [LCBefore, negativeLC]

@[simp] private theorem lcBefore_scaled (n : Nat) (c : Fr) (a : LC) :
    LCBefore n (scaledLC c a) ↔ LCBefore n a := by simp [LCBefore, scaledLC]

@[simp] private theorem rowBefore_mk (n : Nat) (a b c : LC) :
    RowBefore n ⟨a, b, c⟩ ↔ LCBefore n a ∧ LCBefore n b ∧ LCBefore n c := Iff.rfl

@[simp] private theorem before_one (n : Nat) : Before n one := trivial

private theorem pointBefore_mono {lo hi : Nat} {p : PointLC} (h : lo ≤ hi) (b : PointBefore lo p) :
    PointBefore hi p := ⟨fun t ht => before_mono h (b.1 t ht), fun t ht => before_mono h (b.2 t ht)⟩

private theorem pointBefore_ofXY (n : Nat) (out : XY) (hx : Before n out.x) (hy : Before n out.y) :
    PointBefore n (.ofXY out) := by simpa [PointBefore, PointLC.ofXY, wire] using And.intro hx hy

private theorem lookupAnd_before (n : Nat) (a b : Port) (v : Var) (ha : PortBefore n a)
    (hb : PortBefore n b) (hv : (lookupAnd a b v).2 ≠ [] → Before n v) :
    PortBefore n (lookupAnd a b v).1 ∧ RowsBefore n (lookupAnd a b v).2 := by
  cases a with
  | constant a =>
    cases b with
    | constant b => cases a <;> cases b <;> simp [lookupAnd, PortBefore]
    | wire b => cases a <;> simp_all [lookupAnd, PortBefore]
  | wire a =>
    cases b with
    | constant b => cases b <;> simp_all [lookupAnd, PortBefore]
    | wire b =>
      have h := hv (by simp [lookupAnd])
      simp_all [lookupAnd, PortBefore, wire]

private theorem windowAt_next_gt (base : Affine) (ports : Nat → Port) (chunk aux : Nat) :
    aux < (windowAt base ports chunk aux).next := by
  simp only [windowAt, lookup]
  omega

private theorem windowAt_before (base : Affine) (ports : Nat → Port) (chunk aux : Nat)
    (h : ∀ k, 3 * chunk ≤ k → k < 3 * (chunk + 1) → PortBefore aux (ports k)) :
    let w := windowAt base ports chunk aux
    RowsBefore w.next w.rows ∧ PointBefore w.next w.out := by
  let a := ports (3 * chunk)
  let b := ports (3 * chunk + 1)
  let s := ports (3 * chunk + 2)
  let pre := lookupAnd a b (.aux (aux + 1))
  let w := windowAt base ports chunk aux
  have hn : aux < w.next := windowAt_next_gt base ports chunk aux
  have ha : PortBefore w.next a := portBefore_mono (Nat.le_of_lt hn) (h _ (by omega) (by omega))
  have hb : PortBefore w.next b := portBefore_mono (Nat.le_of_lt hn) (h _ (by omega) (by omega))
  have hs : PortBefore w.next s := portBefore_mono (Nat.le_of_lt hn) (h _ (by omega) (by omega))
  have hp : pre.2 ≠ [] → Before w.next (.aux (aux + 1)) := by
    intro nonempty
    have pos := List.length_pos_iff.mpr nonempty
    change aux + 1 < aux + 1 + pre.2.length
    omega
  obtain ⟨hpre, hrows⟩ := lookupAnd_before w.next a b (.aux (aux + 1)) ha hb hp
  change PortBefore w.next pre.1 at hpre
  change RowsBefore w.next pre.2 at hrows
  let t := windowTable base
  let x := windowLC a b pre.1 t[0].x t[1].x t[2].x t[3].x
  let y := windowY a b pre.1 t[0].y t[1].y t[2].y t[3].y
  change RowsBefore w.next (pre.2 ++ [⟨y ++ y, s.lc 1, y ++ [term (.aux aux) (-1)]⟩]) ∧
    PointBefore w.next ⟨x, wire (.aux aux)⟩
  have hx : LCBefore w.next x := by simp [x, windowLC, Before, ha, hb, hpre]
  have hy : LCBefore w.next y := by simp [y, windowY, Before, ha, hb, hpre]
  have hz : Before w.next (.aux aux) := hn
  simp [PointBefore, wire, hrows, hx, hy, hs, hz]

private theorem addRows_before (n : Nat) (p q : PointLC) (m : Var) (out : XY)
    (hp : PointBefore n p) (hq : PointBefore n q) (hm : Before n m)
    (hx : Before n out.x) (hy : Before n out.y) : RowsBefore n (addRows p q m out) := by
  simp [addRows, wire, hp.1, hp.2, hq.1, hq.2, hm, hx, hy]

private theorem conversionRows_before (n : Nat) (p : PointLC) (out : XY)
    (hp : PointBefore n p) (hx : Before n out.x) (hy : Before n out.y) :
    RowsBefore n (conversionRows p out) := by
  simp [conversionRows, wire, hp.1, hp.2, hx, hy]

private theorem compileTail_before (ports : Nat → Port) (n : Nat) (base : Affine) (chunk aux : Nat)
    (acc : PointLC) (ha : PointBefore aux acc)
    (h : ∀ k, 3 * chunk ≤ k → k < 3 * (chunk + n) → PortBefore aux (ports k)) :
    let c := compileTail ports n base chunk aux acc
    aux ≤ c.next ∧ RowsBefore c.next c.rows ∧ Before c.next c.out.x ∧ Before c.next c.out.y := by
  induction n generalizing base chunk aux acc with
  | zero =>
    have hx : Before (aux + 2) (adjacentPair aux).x := show aux < aux + 2 by omega
    have hy : Before (aux + 2) (adjacentPair aux).y := show aux + 1 < aux + 2 by omega
    simp only [compileTail]
    exact ⟨by omega, conversionRows_before (aux + 2) acc (adjacentPair aux)
      (pointBefore_mono (by omega) ha) hx hy, hx, hy⟩
  | succ n ih =>
    let w := windowAt base ports chunk aux
    let out := adjacentPair (w.next + 1)
    let start := w.next + 3
    have hw := windowAt_before base ports chunk aux (fun k lo up => h k lo (by omega))
    have hn : aux < w.next := windowAt_next_gt base ports chunk aux
    have hm : Before start (.aux w.next) := show w.next < w.next + 3 by omega
    have hx : Before start out.x := show w.next + 1 < w.next + 3 by omega
    have hy : Before start out.y := show w.next + 1 + 1 < w.next + 3 by omega
    have lw : w.next ≤ start := by omega
    have la := hn.le.trans lw
    have hadd := addRows_before start w.out acc (.aux w.next) out
      (pointBefore_mono lw hw.2) (pointBefore_mono la ha) hm hx hy
    obtain ⟨le, rows, ox, oy⟩ := ih (nextBase base) (chunk + 1) start (.ofXY out)
      (pointBefore_ofXY start out hx hy) (fun k lo up => portBefore_mono la (h k (by omega) (by omega)))
    simp only [compileTail, rowsBefore_append]
    exact ⟨la.trans le, ⟨⟨rowsBefore_mono (lw.trans le) hw.1, rowsBefore_mono le hadd⟩, rows⟩, ox, oy⟩

/-- With incoming wires allocated before the segment, every row and both
    outputs are unaffected by any later auxiliary-region write. -/
theorem compile_before (base : Affine) (ports : Nat → Port) (first len aux : Nat) (hlen : 0 < len)
    (hports : ∀ k a, 3 * first ≤ k → k < 3 * (first + len) → ports k = .wire (.aux a) → a < aux) :
    let c := compile base ports first len aux
    RowsBefore c.next c.rows ∧ Before c.next c.out.x ∧ Before c.next c.out.y := by
  let w := windowAt base ports first aux
  have hw := windowAt_before base ports first aux
    (fun k lo up => portBefore_of_aux ports k aux (fun a e => hports k a lo (by omega) e))
  have hn : aux < w.next := windowAt_next_gt base ports first aux
  obtain ⟨le, rows, ox, oy⟩ := compileTail_before ports (len - 1) (nextBase base) (first + 1) w.next w.out hw.2
    (fun k lo up => portBefore_mono (Nat.le_of_lt hn)
      (portBefore_of_aux ports k aux (fun a e => hports k a (by omega) (by omega) e)))
  simp only [compile, rowsBefore_append]
  exact ⟨⟨rowsBefore_mono le hw.1, rows⟩, ox, oy⟩

end Zcash.Pools.Sapling.Circuit.SignedWindows
