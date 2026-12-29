module

public import Zcash.Pools.Sapling.Circuit.GadgetFixed
public import Zcash.Pools.Sapling.Circuit.WitnessEdwards

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessFixed

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch WitnessEdwards

def selectorBefore (idx : Nat) : Selector → Prop
  | .wire v => Before idx v
  | .constant _ => True

def TripleBefore (idx : Nat) (t : TripleBits) : Prop :=
  selectorBefore idx t.a ∧ selectorBefore idx t.b ∧ selectorBefore idx t.c

theorem groupBits_before (idx : Nat) (ws : List Var) (h : ∀ b ∈ ws, Before idx b) :
    ∀ t ∈ groupBits ws, TripleBefore idx t := by
  fun_induction groupBits ws <;> simp_all [TripleBefore, selectorBefore]

private theorem selectorBefore_mono (h : i ≤ j) {s : Selector} (hs : selectorBefore i s) :
    selectorBefore j s := by
  cases s with
  | wire v => exact before_mono h hs
  | constant b => trivial

private theorem tripleBefore_mono (h : i ≤ j) {t : TripleBits} (ht : TripleBefore i t) :
    TripleBefore j t :=
  ⟨selectorBefore_mono h ht.1, selectorBefore_mono h ht.2.1, selectorBefore_mono h ht.2.2⟩

private theorem selector_read_overlay (σ : Var → Fr) (idx : Nat) (buf : Array Fr)
    {s : Selector} (h : selectorBefore idx s) : s.read (overlay σ idx buf) = s.read σ := by
  cases s with
  | constant b => rfl
  | wire v => exact congrArg readBit (overlay_before σ idx buf h)

private theorem selector_bool_overlay (σ : Var → Fr) (idx : Nat) (buf : Array Fr)
    {s : Selector} (h : selectorBefore idx s) (hb : s.Boolean σ) : s.Boolean (overlay σ idx buf) := by
  cases s with
  | constant b => trivial
  | wire v => simpa only [Selector.Boolean, overlay_before σ idx buf h] using hb

private theorem triple_digit_overlay (σ : Var → Fr) (idx : Nat) (buf : Array Fr)
    {t : TripleBits} (h : TripleBefore idx t) : t.digit (overlay σ idx buf) = t.digit σ := by
  simp only [TripleBits.digit, selector_read_overlay σ idx buf h.1,
    selector_read_overlay σ idx buf h.2.1, selector_read_overlay σ idx buf h.2.2]

private theorem triple_bool_overlay (σ : Var → Fr) (idx : Nat) (buf : Array Fr)
    {t : TripleBits} (h : TripleBefore idx t) (ht : t.Boolean σ) : t.Boolean (overlay σ idx buf) :=
  ⟨selector_bool_overlay σ idx buf h.1 ht.1, selector_bool_overlay σ idx buf h.2.1 ht.2.1,
    selector_bool_overlay σ idx buf h.2.2 ht.2.2⟩

def conjunctionValues (b c : Selector) (v : Fr) : Array Fr :=
  match b, c with
  | .wire _, .wire _ => #[v]
  | _, _ => #[]

def lookupPoint (σ : Var → Fr) (base : Affine) (t : TripleBits) : Affine :=
  (t.digit σ).val • base

def lookupSlots (σ : Var → Fr) (t : TripleBits) (p : Affine) : Array Fr :=
  pointValues p ++ conjunctionValues t.b t.c (bit (t.b.read σ && t.c.read σ))

def lookupValues (σ : Var → Fr) (base : Affine) (t : TripleBits) : Array Fr :=
  lookupSlots σ t (lookupPoint σ base t)

private theorem conjunctionValues_size (b c : Selector) (v : Fr) (pre : Var) :
    (conjunctionValues b c v).size = (lookupAnd b c pre).2.length := by
  cases b with
  | constant b =>
    cases c with
    | constant c => cases b <;> cases c <;> rfl
    | wire c => cases b <;> rfl
  | wire b => cases c with
    | constant c => cases c <;> rfl
    | wire c => rfl

private theorem lookupValues_end (σ : Var → Fr) (base : Affine) (idx : Nat) (t : TripleBits) :
    idx + (lookupValues σ base t).size = fixedAfter idx t := by
  simp [lookupValues, lookupSlots, fixedAfter, conjunctionValues_size _ _ _ (.aux (idx+2)), Nat.add_assoc]

private theorem lookupValues_overlay (σ : Var → Fr) (base : Affine) (t : TripleBits)
    (idx : Nat) (buf : Array Fr) (h : TripleBefore idx t) :
    lookupValues (overlay σ idx buf) base t = lookupValues σ base t := by
  simp only [lookupValues, lookupSlots, lookupPoint, triple_digit_overlay σ idx buf h,
    selector_read_overlay σ idx buf h.2.1, selector_read_overlay σ idx buf h.2.2]

private theorem lookup_end_ge (idx : Nat) (t : TripleBits) : idx + 2 ≤ fixedAfter idx t := by
  simp [fixedAfter]

private theorem adjacent_before (idx limit : Nat) (h : idx+2 ≤ limit) :
    Before limit (adjacentPair idx).x ∧ Before limit (adjacentPair idx).y := by
  simp [adjacentPair]
  omega

private theorem lookup_writes (σ : Var → Fr) (base : Affine) (idx : Nat) (t : TripleBits) :
    Reads (overlay σ idx (lookupValues σ base t)) (adjacentPair idx) (lookupPoint σ base t) := by
  rw [lookupValues, lookupSlots, overlay_append, pointValues_size]
  exact reads_preserved _ _ _ (adjacent_before idx (idx+2) (by omega)).1
    (adjacent_before idx (idx+2) (by omega)).2 (point_writes σ idx _)

private theorem conjunction_rows (σ : Var → Fr) (base : Affine) (idx : Nat) (a b c : Selector)
    (hB : b.Boolean σ) (hC : c.Boolean σ) (bB : selectorBefore idx b) (cB : selectorBefore idx c) :
    Holds (overlay σ idx (lookupValues σ base ⟨a,b,c⟩)) (lookupAnd b c (.aux (idx+2))).2 := by
  cases b with
  | constant b =>
    cases c with
    | constant c => cases b <;> cases c <;> exact holds_nil _
    | wire c => cases b <;> exact holds_nil _
  | wire b =>
    cases c with
    | constant c => cases c <;> simp [lookupAnd]
    | wire c =>
      let τ := overlay σ idx (lookupValues σ base ⟨a,.wire b,.wire c⟩)
      have hb : τ b = σ b := overlay_before _ _ _ bB
      have hc : τ c = σ c := overlay_before _ _ _ cB
      have hd : τ (.aux (idx+2)) = bit (readBit (σ b) && readBit (σ c)) := by
        exact overlay_at σ idx _ 2 (by simp [lookupValues, lookupSlots, conjunctionValues])
      change Holds τ [⟨wire b, wire c, wire (.aux (idx+2))⟩]
      simp only [holds_single, Constraint.Holds, LC.eval_cons, eval_nil, one_mul, add_zero, hb, hc, hd]
      calc
        σ b * σ c = bit (readBit (σ b)) * bit (readBit (σ c)) :=
          congrArg₂ (· * ·) (show bit (readBit (σ b)) = σ b from hB).symm
            (show bit (readBit (σ c)) = σ c from hC).symm
        _ = _ := by cases readBit (σ b) <;> cases readBit (σ c) <;> simp [bit]

private theorem lookup_rows (σ : Var → Fr) (base : Affine) (idx : Nat) (t : TripleBits)
    (h1 : σ one = 1) (ht : t.Boolean σ) (hb : TripleBefore idx t) :
    Holds (overlay σ idx (lookupValues σ base t)) (fixedLookup base idx t) := by
  let τ := overlay σ idx (lookupValues σ base t)
  have hpre : Holds τ (lookupAnd t.b t.c (.aux (idx+2))).2 :=
    conjunction_rows σ base idx t.a t.b t.c ht.2.1 ht.2.2 hb.2.1 hb.2.2
  have ha := selector_bool_overlay σ idx (lookupValues σ base t) hb.1 ht.1
  have hb' := selector_bool_overlay σ idx (lookupValues σ base t) hb.2.1 ht.2.1
  have hc := selector_bool_overlay σ idx (lookupValues σ base t) hb.2.2 ht.2.2
  have pre := lookupAnd_reads t.b t.c (.aux (idx+2)) τ hb' hc hpre
  have ho := lookup_writes σ base idx t
  have ed : t.digit τ = t.digit σ := triple_digit_overlay σ idx _ hb
  simp only [fixedLookup, lookupRows, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨hpre, (lookupCoordinate_iff τ h1 _ _ _ _ _ ha hb' hc pre.1 pre.2 _).mpr ?_,
    (lookupCoordinate_iff τ h1 _ _ _ _ _ ha hb' hc pre.1 pre.2 _).mpr ?_⟩
  · simp only [Vector.getElem_ofFn]
    change τ (adjacentPair idx).x = (lookupPoint τ base t).x
    simpa only [lookupPoint, ed] using ho.1
  · simp only [Vector.getElem_ofFn]
    change τ (adjacentPair idx).y = (lookupPoint τ base t).y
    simpa only [lookupPoint, ed] using ho.2

private theorem selector_lc_before (c : Fr) {s : Selector} (h : selectorBefore idx s) :
    ∀ v ∈ s.lc c, Before idx v.var := by
  cases s with
  | wire v => simpa [Selector.lc, selectorBefore] using h
  | constant b => cases b <;> simp [Selector.lc]

private theorem lookup_coordinate_before (table : Fin 8 → Fr) (a b c pre : Selector) (out : Var)
    (ha : selectorBefore idx a) (hb : selectorBefore idx b) (hc : selectorBefore idx c)
    (hp : selectorBefore idx pre) (ho : Before idx out) :
    RowBefore idx (lookupCoordinate table a b c pre out) := by
  simp only [RowBefore, lookupCoordinate, windowLC, List.mem_append, or_imp, forall_and,
    List.mem_singleton, forall_eq, before_primary, ho, true_and]
  exact ⟨⟨⟨selector_lc_before _ hb, selector_lc_before _ hc⟩, selector_lc_before _ hp⟩,
    selector_lc_before _ ha, ⟨⟨selector_lc_before _ hb, selector_lc_before _ hc⟩, selector_lc_before _ hp⟩⟩

private theorem conjunction_before (b c : Selector) (idx : Nat)
    (hb : selectorBefore idx b) (hc : selectorBefore idx c) :
    let next := idx + 2 + (lookupAnd b c (.aux (idx+2))).2.length
    RowsBefore next (lookupAnd b c (.aux (idx+2))).2 ∧
      selectorBefore next (lookupAnd b c (.aux (idx+2))).1 := by
  have hb' := selectorBefore_mono (show idx ≤ idx + 2 by omega) hb
  have hc' := selectorBefore_mono (show idx ≤ idx + 2 by omega) hc
  dsimp only
  cases b with
  | constant b =>
    cases c with
    | constant c => cases b <;> cases c <;> simp [lookupAnd, selectorBefore]
    | wire c => cases b <;> simp_all [lookupAnd, selectorBefore]
  | wire b =>
    cases c with
    | constant c => cases c <;> simp_all [lookupAnd, selectorBefore]
    | wire c =>
      have hb'' : Before (idx+2+1) b := before_mono (Nat.le_succ _) hb'
      have hc'' : Before (idx+2+1) c := before_mono (Nat.le_succ _) hc'
      simp [lookupAnd, RowBefore, selectorBefore, hb'', hc'']

private theorem lookup_before (base : Affine) (idx : Nat) (t : TripleBits) (h : TripleBefore idx t) :
    RowsBefore (fixedAfter idx t) (fixedLookup base idx t) := by
  have hpre := conjunction_before t.b t.c idx h.2.1 h.2.2
  have hd := lookup_end_ge idx t
  have h' := tripleBefore_mono (show idx ≤ fixedAfter idx t by omega) h
  have ho := adjacent_before idx (fixedAfter idx t) hd
  simp only [fixedLookup, lookupRows, rowsBefore_append, rowsBefore_cons, rowsBefore_nil, and_true]
  exact ⟨hpre.1, lookup_coordinate_before _ _ _ _ _ _ h'.1 h'.2.1 h'.2.2 hpre.2 ho.1,
    lookup_coordinate_before _ _ _ _ _ _ h'.1 h'.2.1 h'.2.2 hpre.2 ho.2⟩

def tailEnd (idx : Nat) : List TripleBits → Nat
  | [] => idx
  | t :: ts => tailEnd (fixedAfter idx t + 6) ts

/-- The first unused auxiliary slot, including the optional conjunction wire. -/
def fixedEnd (idx : Nat) : List TripleBits → Nat
  | [] => idx
  | t :: ts => tailEnd (fixedAfter idx t) ts

private theorem tailEnd_groupBits (idx : Nat) (ws : List Var) :
    tailEnd idx (groupBits ws) =
      idx + 9 * (ws.length / 3) + (if ws.length % 3 = 0 then 0 else 8) := by
  fun_induction groupBits ws generalizing idx
  case case4 a b c rest ih =>
    simp only [tailEnd, fixedAfter, lookupAnd, List.length_cons]
    rw [ih]
    simp only [List.length_nil, show (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 by omega]
    omega
  all_goals simp [tailEnd, fixedAfter, lookupAnd]

/-- Full windows use three lookup slots; a padded window uses two.
    Every window after the first also uses six addition slots. -/
theorem fixedEnd_groupBits (idx : Nat) (ws : List Var) :
    fixedEnd idx (groupBits ws) =
      idx + (9 * (ws.length / 3) + (if ws.length % 3 = 0 then 0 else 8) - 6) := by
  fun_cases groupBits ws
  case case4 a b c rest =>
    simp only [fixedEnd, fixedAfter, lookupAnd, tailEnd_groupBits, List.length_cons, List.length_nil,
      show (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 by omega]
    omega
  all_goals simp [fixedEnd, tailEnd, fixedAfter, lookupAnd]

private theorem tail_out_at_end (idx k : Nat) (ts : List TripleBits) (h : k+2 = idx) :
    fixedTailOut idx (adjacentPair k) ts = adjacentPair (tailEnd idx ts - 2) := by
  induction ts generalizing idx k with
  | nil =>
    simp only [fixedTailOut, tailEnd]
    congr 1
    omega
  | cons t ts ih => exact ih _ _ (by omega)

/-- Once there has been an addition, its output occupies the final two slots.
    The one-window case instead returns `adjacentPair idx` directly. -/
theorem fixedOut_at_end (idx : Nat) (t u : TripleBits) (ts : List TripleBits) :
    fixedOut idx (t :: u :: ts) = adjacentPair (fixedEnd idx (t :: u :: ts) - 2) :=
  tail_out_at_end _ _ ts (by omega)

private theorem tailEnd_ge (idx : Nat) (ts : List TripleBits) : idx ≤ tailEnd idx ts := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t ts ih =>
    have he := lookup_end_ge idx t
    exact (show idx ≤ fixedAfter idx t + 6 by omega).trans (ih _)

def tailValues (σ : Var → Fr) (base p : Affine) (buf : Array Fr) : List TripleBits → Array Fr
  | [] => buf
  | t :: ts =>
    let q := lookupPoint σ base t
    tailValues σ ((8 : Nat) • base) (p+q) (buf ++ lookupSlots σ t q ++ addValues p q) ts

/-- Write each selected point, its optional conjunction, and the six slots of
    each subsequent Edwards addition in Bellman's allocation order. -/
def fixedValues (σ : Var → Fr) (base : Affine) : List TripleBits → Array Fr
  | [] => #[]
  | t :: ts =>
    let p := lookupPoint σ base t
    tailValues σ ((8 : Nat) • base) p (lookupSlots σ t p) ts

private theorem tailValues_size (σ : Var → Fr) (base p : Affine) (start : Nat) (buf : Array Fr)
    (ts : List TripleBits) : start + (tailValues σ base p buf ts).size = tailEnd (start + buf.size) ts := by
  induction ts generalizing base p buf with
  | nil => rfl
  | cons t ts ih =>
    simp only [tailValues, tailEnd, ih, Array.size_append, addValues_size, ← Nat.add_assoc]
    change tailEnd (start + buf.size + (lookupValues σ base t).size + 6) ts = _
    rw [lookupValues_end σ base (start + buf.size) t]

theorem fixedValues_size (σ : Var → Fr) (base : Affine) (idx : Nat) (ts : List TripleBits) :
    idx + (fixedValues σ base ts).size = fixedEnd idx ts := by
  cases ts with
  | nil => simp [fixedValues, fixedEnd]
  | cons t ts =>
    simp only [fixedValues, fixedEnd, tailValues_size]
    change tailEnd (idx + (lookupValues σ base t).size) ts = _
    rw [lookupValues_end σ base idx t]

private theorem tail_before (base : Affine) (idx : Nat) (acc : XY) (ts : List TripleBits)
    (hx : Before idx acc.x) (hy : Before idx acc.y) (hb : ∀ t ∈ ts, TripleBefore idx t) :
    RowsBefore (tailEnd idx ts) (fixedTailRows base idx acc ts) := by
  induction ts generalizing idx acc base with
  | nil => exact rowsBefore_nil _
  | cons t ts ih =>
    let next := fixedAfter idx t
    have hl := lookup_end_ge idx t
    have hx' := before_mono (show idx ≤ next by omega) hx
    have hy' := before_mono (show idx ≤ next by omega) hy
    have hq := adjacent_before idx next hl
    have ho := adjacent_before (next+4) (next+6) (by omega)
    have hnext : idx ≤ next + 6 := by omega
    have tail := ih ((8 : Nat) • base) (next+6) (adjacentPair (next+4)) ho.1 ho.2
      (fun u hu => tripleBefore_mono hnext (hb u (List.mem_cons_of_mem _ hu)))
    have hend := tailEnd_ge (next+6) ts
    simp only [tailEnd, fixedTailRows, rowsBefore_append]
    exact ⟨⟨rowsBefore_mono ((show next ≤ next+6 by omega).trans hend)
      (lookup_before base idx t (hb t List.mem_cons_self)),
      rowsBefore_mono hend (add_before next acc (adjacentPair idx) hx' hy' hq.1 hq.2)⟩, tail⟩

theorem fixed_before (base : Affine) (idx : Nat) (ts : List TripleBits)
    (hb : ∀ t ∈ ts, TripleBefore idx t) : RowsBefore (fixedEnd idx ts) (fixedRows base idx ts) := by
  cases ts with
  | nil => exact rowsBefore_nil _
  | cons t ts =>
    let next := fixedAfter idx t
    have hl := lookup_end_ge idx t
    have hq := adjacent_before idx next hl
    have tail := tail_before ((8 : Nat) • base) next (adjacentPair idx) ts hq.1 hq.2
      (fun u hu => tripleBefore_mono (show idx ≤ next by omega) (hb u (List.mem_cons_of_mem _ hu)))
    simp only [fixedEnd, fixedRows, rowsBefore_append]
    exact ⟨rowsBefore_mono (tailEnd_ge next ts) (lookup_before base idx t (hb t List.mem_cons_self)), tail⟩

private theorem tail_out_before (idx : Nat) (acc : XY) (ts : List TripleBits)
    (hx : Before idx acc.x) (hy : Before idx acc.y) :
    Before (tailEnd idx ts) (fixedTailOut idx acc ts).x ∧ Before (tailEnd idx ts) (fixedTailOut idx acc ts).y := by
  induction ts generalizing idx acc with
  | nil => exact ⟨hx, hy⟩
  | cons t ts ih =>
    have h := adjacent_before (fixedAfter idx t+4) (fixedAfter idx t+6) (by omega)
    exact ih _ _ h.1 h.2

theorem fixed_out_before (idx : Nat) (ts : List TripleBits) (hne : ts ≠ []) :
    Before (fixedEnd idx ts) (fixedOut idx ts).x ∧ Before (fixedEnd idx ts) (fixedOut idx ts).y := by
  cases ts with
  | nil => exact (hne rfl).elim
  | cons t ts =>
    have hq := adjacent_before idx (fixedAfter idx t) (lookup_end_ge idx t)
    exact tail_out_before _ _ _ hq.1 hq.2

private theorem tail_preserves (σ : Var → Fr) (start : Nat) (buf : Array Fr) (base p : Affine)
    (ts : List TripleBits) {rows : List Constraint} (hr : RowsBefore (start + buf.size) rows)
    (h : Holds (overlay σ start buf) rows) :
    Holds (overlay σ start (tailValues σ base p buf ts)) rows := by
  induction ts generalizing buf base p with
  | nil => exact h
  | cons t ts ih =>
    simp only [tailValues]
    apply ih
    · exact rowsBefore_mono (by simp only [Array.size_append]; omega) hr
    · rw [overlay_append, overlay_append]
      exact (overlay_rows _ _ _ (rowsBefore_mono (by simp only [Array.size_append]; omega) hr)).mpr
        ((overlay_rows _ _ _ hr).mpr h)

private theorem tail_finish (σ : Var → Fr) (start : Nat) (buf : Array Fr) (base p : Affine)
    (acc : XY) (ts : List TripleBits) (h1 : σ one = 1)
    (hp : Reads (overlay σ start buf) acc p)
    (hx : Before (start + buf.size) acc.x) (hy : Before (start + buf.size) acc.y)
    (ht : ∀ t ∈ ts, t.Boolean σ) (hb : ∀ t ∈ ts, TripleBefore start t) :
    Holds (overlay σ start (tailValues σ base p buf ts)) (fixedTailRows base (start + buf.size) acc ts) := by
  induction ts generalizing buf base p acc with
  | nil => exact holds_nil _
  | cons t ts ih =>
    let idx := start + buf.size
    let next := fixedAfter idx t
    let stop := next + 6
    let q := lookupPoint σ base t
    let w := lookupValues σ base t
    let u := addValues p q
    let τ₀ := overlay σ start buf
    let τ₁ := overlay τ₀ idx w
    let τ₂ := overlay τ₁ next u
    let out := adjacentPair (next+4)
    have hb₀ := hb t List.mem_cons_self
    have hb₁ := tripleBefore_mono (show start ≤ idx by simp [idx]) hb₀
    have htb := ht t List.mem_cons_self
    have ht₀ := triple_bool_overlay σ start buf hb₀ htb
    have hw : start + buf.size + w.size = next := lookupValues_end σ base idx t
    have hbuf : start + (buf ++ w ++ u).size = stop := by
      simp only [Array.size_append, u, addValues_size, ← Nat.add_assoc, hw, stop]
    have he : overlay σ start (buf ++ w ++ u) = τ₂ := by
      simp only [overlay_append, Array.size_append, ← Nat.add_assoc, hw, τ₂, τ₁, τ₀, idx]
    have hl : Holds τ₁ (fixedLookup base idx t) := by
      simpa only [τ₀, τ₁, lookupValues_overlay σ base t start buf hb₀] using
        lookup_rows τ₀ base idx t h1 ht₀ hb₁
    have hq : Reads τ₁ (adjacentPair idx) q := by
      simpa only [τ₀, τ₁, q, lookupValues_overlay σ base t start buf hb₀, lookupPoint,
        triple_digit_overlay σ start buf hb₀] using lookup_writes τ₀ base idx t
    have hp' : Reads τ₁ acc p := reads_preserved τ₀ idx w hx hy hp
    have hn := lookup_end_ge idx t
    have hlx := before_mono (show idx ≤ next by omega) hx
    have hly := before_mono (show idx ≤ next by omega) hy
    have hqr := adjacent_before idx next hn
    have ha := add_rows τ₁ next acc (adjacentPair idx) p q h1 hp' hq hlx hly hqr.1 hqr.2
    have hs : Holds τ₂ (fixedLookup base idx t) :=
      (overlay_rows τ₁ next u (lookup_before base idx t hb₁)).mpr hl
    have hbound := adjacent_before (next+4) stop (by omega)
    have addBound := add_before next acc (adjacentPair idx) hlx hly hqr.1 hqr.2
    have hout : Reads (overlay σ start (buf ++ w ++ u)) out (p+q) := by
      rw [he]
      exact add_writes τ₁ next p q
    have tail := ih (buf ++ w ++ u) ((8 : Nat) • base) (p+q) out hout
      (by rw [hbuf]; exact hbound.1) (by rw [hbuf]; exact hbound.2)
      (fun s hs => ht s (List.mem_cons_of_mem _ hs)) (fun s hs => hb s (List.mem_cons_of_mem _ hs))
    rw [hbuf] at tail
    have orig := tail_preserves σ start (buf ++ w ++ u) ((8 : Nat) • base) (p+q) ts
      (by rw [hbuf]; exact rowsBefore_mono (show next ≤ stop by omega) (lookup_before base idx t hb₁))
      (by rwa [he])
    have step := tail_preserves σ start (buf ++ w ++ u) ((8 : Nat) • base) (p+q) ts
      (by rw [hbuf]; exact addBound) (by rwa [he])
    simp only [fixedTailRows, tailValues, holds_append]
    exact ⟨⟨orig, step⟩, tail⟩

private theorem fixed_cons_rows (σ : Var → Fr) (base : Affine) (idx : Nat) (t : TripleBits) (ts : List TripleBits)
    (h1 : σ one = 1) (ht : ∀ u ∈ t :: ts, u.Boolean σ) (hb : ∀ u ∈ t :: ts, TripleBefore idx u) :
    Holds (overlay σ idx (fixedValues σ base (t :: ts))) (fixedRows base idx (t :: ts)) := by
  let w := lookupValues σ base t
  let p := lookupPoint σ base t
  let next := fixedAfter idx t
  have hnext : idx + w.size = next := lookupValues_end σ base idx t
  have hxy := adjacent_before idx (idx + w.size) (by rw [hnext]; exact lookup_end_ge idx t)
  have tail := tail_finish σ idx w ((8 : Nat) • base) p (adjacentPair idx) ts h1
    (lookup_writes σ base idx t) hxy.1 hxy.2
    (fun u hu => ht u (List.mem_cons_of_mem _ hu)) (fun u hu => hb u (List.mem_cons_of_mem _ hu))
  rw [hnext] at tail
  have horig := lookup_rows σ base idx t h1 (ht t List.mem_cons_self) (hb t List.mem_cons_self)
  have bounds := lookup_before base idx t (hb t List.mem_cons_self)
  simp only [fixedValues, fixedRows, holds_append]
  exact ⟨tail_preserves σ idx w _ p ts (by rw [hnext]; exact bounds) horig, tail⟩

theorem fixed_rows (σ : Var → Fr) (base : Affine) (idx : Nat) (ts : List TripleBits)
    (h1 : σ one = 1) (ht : ∀ t ∈ ts, t.Boolean σ) (hb : ∀ t ∈ ts, TripleBefore idx t) :
    Holds (overlay σ idx (fixedValues σ base ts)) (fixedRows base idx ts) := by
  cases ts with
  | nil => exact holds_nil _
  | cons t ts => exact fixed_cons_rows σ base idx t ts h1 ht hb

theorem fixed_reads (σ : Var → Fr) (base : Affine) (idx : Nat) (ts : List TripleBits)
    (h1 : σ one = 1) (ht : ∀ t ∈ ts, t.Boolean σ) (hb : ∀ t ∈ ts, TripleBefore idx t)
    (hne : ts ≠ []) :
    Reads (overlay σ idx (fixedValues σ base ts)) (fixedOut idx ts) (windowValue (ts.map (·.digit σ)) • base) := by
  cases ts with
  | nil => exact (hne rfl).elim
  | cons t ts =>
    let buf := fixedValues σ base (t :: ts)
    let τ := overlay σ idx buf
    have digits : (t :: ts).map (·.digit τ) = (t :: ts).map (·.digit σ) :=
      List.map_congr_left (fun u hu => triple_digit_overlay σ idx buf (hb u hu))
    have hr := GadgetRows.fixed_reads τ h1 t ts
      (fun u hu => triple_bool_overlay σ idx buf (hb u hu) (ht u hu))
      (fixed_rows σ base idx (t :: ts) h1 ht hb)
    rwa [digits] at hr

theorem fixed_bits_rows (σ : Var → Fr) (base : Affine) (idx : Nat) (ws : List Var)
    (h1 : σ one = 1) (ht : ∀ b ∈ ws, bit (readBit (σ b)) = σ b) (hb : ∀ b ∈ ws, Before idx b) :
    Holds (overlay σ idx (fixedValues σ base (groupBits ws))) (fixedRows base idx (groupBits ws)) :=
  fixed_rows σ base idx (groupBits ws) h1 (groupBits_bool σ ws ht) (groupBits_before idx ws hb)

theorem fixed_bits_reads (σ : Var → Fr) (base : Affine) (idx : Nat) (ws : List Var)
    (h1 : σ one = 1) (ht : ∀ b ∈ ws, bit (readBit (σ b)) = σ b) (hb : ∀ b ∈ ws, Before idx b)
    (hne : ws ≠ []) :
    Reads (overlay σ idx (fixedValues σ base (groupBits ws))) (fixedOut idx (groupBits ws))
      (bitsNat (ws.map (readBit ∘ σ)) • base) := by
  rw [← groupBits_value]
  apply fixed_reads σ base idx (groupBits ws) h1 (groupBits_bool σ ws ht) (groupBits_before idx ws hb)
  intro eq
  fun_cases groupBits ws <;> simp_all [groupBits]

theorem fixed_bits_before (base : Affine) (idx : Nat) (ws : List Var) (hb : ∀ b ∈ ws, Before idx b) :
    RowsBefore (fixedEnd idx (groupBits ws)) (fixedRows base idx (groupBits ws)) :=
  fixed_before base idx (groupBits ws) (groupBits_before idx ws hb)

end Zcash.Pools.Sapling.Circuit.WitnessFixed
