module

public import Zcash.Pools.Sapling.Circuit.WitnessEdwards

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessVariable

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch WitnessEdwards

def stepValues (p acc : Affine) (b : Bool) : Array Fr :=
  let dbl := p+p
  let sel := if b then dbl else 0
  doubleValues p ++ pointValues sel ++ addValues acc sel

def tailValues (values : Array Fr) (p acc : Affine) : List Bool → Array Fr
  | [] => values
  | b :: bs =>
    let dbl := p+p
    let sel := if b then dbl else 0
    tailValues (values ++ stepValues p acc b) dbl (acc+sel) bs

/-- The selected variable-base region, including all products and selected
    points. The bit list is in low-to-high order and may be any width. -/
def values (p : Affine) : List Bool → Array Fr
  | [] => #[]
  | b :: bs =>
    let sel := if b then p else 0
    tailValues (pointValues sel) p sel bs

private theorem tail_append (pre values : Array Fr) (p a : Affine) (bs : List Bool) :
    tailValues (pre ++ values) p a bs = pre ++ tailValues values p a bs := by
  induction bs generalizing values p a with
  | nil => rfl
  | cons b bs ih =>
    simpa [tailValues, Array.append_assoc] using
      (ih (values ++ stepValues p a b) (p+p) (a + if b then p+p else 0))

private theorem tail_size (values : Array Fr) (p a : Affine) (bs : List Bool) :
    (tailValues values p a bs).size = values.size + 13 * bs.length := by
  induction bs generalizing values p a with
  | nil => simp [tailValues]
  | cons b bs ih =>
    rw [tailValues, ih, List.length_cons, Array.size_append]
    change values.size + 13 + 13 * bs.length = _
    omega

theorem values_size (p : Affine) (b : Bool) (bs : List Bool) :
    (values p (b :: bs)).size = 2 + 13 * bs.length := by
  simp [values, tail_size, pointValues]

def InputsBefore (idx : Nat) (p : XY) (ws : List Var) : Prop :=
  Before idx p.x ∧ Before idx p.y ∧ ∀ w ∈ ws, Before idx w

private theorem point_before (i j : Nat) (h : i+1 < j) :
    Before j (adjacentPair i).x ∧ Before j (adjacentPair i).y := ⟨by exact Nat.lt_of_succ_lt h, h⟩

private theorem step_spec (σ : Var → Fr) (idx : Nat) (p acc : XY) (P A : Affine) (b : Var)
    (inv : Var → Bool) (h1 : σ one = 1) (hp : Reads σ p P) (ha : Reads σ acc A)
    (hb : bit (readBit (σ b)) = σ b) (px : Before idx p.x) (py : Before idx p.y)
    (ax : Before idx acc.x) (ay : Before idx acc.y) (bb : Before idx b) :
    let choose := readSelect σ inv b
    let dbl := P+P
    let sum := A + if choose then dbl else 0
    let τ := overlay σ idx (stepValues P A choose)
    Holds τ (mulStepRows p acc idx b inv) ∧ RowsBefore (idx+13) (mulStepRows p acc idx b inv) ∧
      Reads τ (adjacentPair (idx+3)) dbl ∧ Reads τ (adjacentPair (idx+11)) sum := by
  dsimp only
  let dbl := P+P
  let sr := readSelect σ inv b
  let sel := if sr then dbl else 0
  let dp := doubleValues P
  let sp := pointValues sel
  let ap := addValues A sel
  let δ := overlay σ idx dp
  let ε := overlay δ (idx+5) sp
  have dsize : dp.size = 5 := rfl
  have ssize : sp.size = 2 := rfl
  have asize : ap.size = 6 := rfl
  have τeq : overlay σ idx (stepValues P A sr) = overlay ε (idx+7) ap := by
    change overlay σ idx ((dp ++ sp) ++ ap) = _
    rw [overlay_append, overlay_append, Array.size_append, dsize, ssize]
  have e5 : idx ≤ idx+5 := by omega
  have e7 : idx+5 ≤ idx+7 := by omega
  have d := double_rows σ idx p P h1 hp px py
  have dB := double_before idx p px py
  obtain ⟨dx, dy⟩ := point_before (idx+3) (idx+5) (by omega)
  have dbit : δ b = σ b := overlay_before σ idx dp bb
  have srEq : readSelect δ inv b = sr := by simp [readSelect, dbit, sr]
  have selRows := select_rows δ (idx+5) (adjacentPair (idx+3)) dbl b inv h1
    (double_writes σ idx P) (by rw [dbit]; exact hb) dx dy (before_mono e5 bb)
  rw [srEq] at selRows
  have sB := select_before (idx+5) (adjacentPair (idx+3)) b (inv b) dx dy (before_mono e5 bb)
  obtain ⟨sx, sy⟩ := point_before (idx+5) (idx+7) (by omega)
  have ea := reads_preserved δ (idx+5) sp (before_mono e5 ax) (before_mono e5 ay)
    (reads_preserved σ idx dp ax ay ha)
  have ar := add_rows ε (idx+7) acc (adjacentPair (idx+5)) A sel h1 ea
    (point_writes δ (idx+5) sel) (before_mono (e5.trans e7) ax)
    (before_mono (e5.trans e7) ay) sx sy
  have aB := add_before (idx+7) acc (adjacentPair (idx+5))
    (before_mono (e5.trans e7) ax) (before_mono (e5.trans e7) ay) sx sy
  rw [τeq]
  simp only [mulStepRows, holds_append, rowsBefore_append]
  exact ⟨⟨⟨(overlay_rows ε (idx+7) ap (rowsBefore_mono e7 dB)).mpr
    ((overlay_rows δ (idx+5) sp dB).mpr d),
    (overlay_rows ε (idx+7) ap sB).mpr selRows⟩, ar⟩,
    ⟨⟨rowsBefore_mono (by omega) dB, rowsBefore_mono (by omega) sB⟩, aB⟩,
    reads_preserved ε (idx+7) ap (before_mono e7 dx) (before_mono e7 dy)
      (reads_preserved δ (idx+5) sp dx dy (double_writes σ idx P)),
    add_writes ε (idx+7) A sel⟩

private def sumTail : Affine → Affine → List Bool → Affine
  | _, acc, [] => acc
  | p, acc, b :: bs => sumTail (p+p) (acc + if b then p+p else 0) bs

set_option maxHeartbeats 600000 in
private theorem tail_spec (σ : Var → Fr) (idx : Nat) (p acc : XY) (P A : Affine)
    (ws : List Var) (inv : Var → Bool) (h1 : σ one = 1) (hp : Reads σ p P) (ha : Reads σ acc A)
    (hb : ∀ b ∈ ws, bit (readBit (σ b)) = σ b)
    (hP : InputsBefore idx p ws) (ax : Before idx acc.x) (ay : Before idx acc.y) :
    let bits := ws.map (readSelect σ inv)
    let τ := overlay σ idx (tailValues #[] P A bits)
    let limit := idx + 13 * ws.length
    let out := mulTailOut acc idx ws
    Holds τ (mulTailRows p acc idx ws inv) ∧ RowsBefore limit (mulTailRows p acc idx ws inv) ∧
      Reads τ out (sumTail P A bits) ∧ Before limit out.x ∧ Before limit out.y := by
  induction ws generalizing σ idx p acc P A with
  | nil => simpa [tailValues, mulTailRows, mulTailOut, sumTail] using And.intro ha (And.intro ax ay)
  | cons b bs ih =>
    let choose := readSelect σ inv b
    let step := stepValues P A choose
    let τ := overlay σ idx step
    let dbl := P+P
    let sum := A + if choose then dbl else 0
    have size : step.size = 13 := rfl
    have hb' (v : Var) (hv : v ∈ bs) : τ v = σ v :=
      overlay_before _ _ _ (hP.2.2 _ (List.mem_cons_of_mem _ hv))
    have he : bs.map (readSelect τ inv) = bs.map (readSelect σ inv) :=
      List.map_congr_left (fun v hv => by simp [readSelect, hb' v hv])
    obtain ⟨rs, rB, rd, ra⟩ := step_spec σ idx p acc P A b inv h1 hp ha
      (hb _ List.mem_cons_self) hP.1 hP.2.1 ax ay (hP.2.2 _ List.mem_cons_self)
    obtain ⟨dx, dy⟩ := point_before (idx+3) (idx+13) (by omega)
    obtain ⟨sx, sy⟩ := point_before (idx+11) (idx+13) (by omega)
    have more := ih τ (idx+13) (adjacentPair (idx+3)) (adjacentPair (idx+11)) dbl sum h1 rd ra
      (fun v hv => hb' v hv ▸ hb v (List.mem_cons_of_mem _ hv))
      ⟨dx, dy, fun v hv => before_mono (by omega) (hP.2.2 _ (List.mem_cons_of_mem _ hv))⟩ sx sy
    dsimp only at more
    rw [he] at more
    dsimp only
    simp only [List.map_cons, tailValues, Array.empty_append,
      List.length_cons, mulTailRows, mulTailOut, sumTail, holds_append, rowsBefore_append]
    have joined : tailValues step dbl sum (bs.map (readSelect σ inv)) =
        step ++ tailValues #[] dbl sum (bs.map (readSelect σ inv)) := by
      simpa only [Array.append_empty] using (tail_append step #[] dbl sum (bs.map (readSelect σ inv)))
    rw [show stepValues P A (readSelect σ inv b) = step from rfl, joined, overlay_append, size]
    have hl : idx + 13 * (bs.length + 1) = idx+13 + 13 * bs.length := by omega
    rw [hl]
    exact ⟨⟨(overlay_rows τ (idx+13) _ rB).mpr rs, more.1⟩,
      ⟨rowsBefore_mono (by omega) rB, more.2.1⟩, more.2.2⟩

private theorem sumTail_eq (p acc : Affine) (bs : List Bool) :
    sumTail p acc bs = acc + bitsNat bs • (p+p) := by
  induction bs generalizing p acc with
  | nil => simp [sumTail, bitsNat]
  | cons b bs ih =>
    have epair : (p+p)+(p+p) = (2 : Nat) • (p+p) := (two_nsmul _).symm
    rw [sumTail, ih, epair, smul_smul, Nat.mul_comm (bitsNat bs) 2,
      bitsNat, add_nsmul, ← add_assoc]
    cases b <;> simp [Bool.toNat]

set_option maxHeartbeats 600000 in
theorem complete (σ : Var → Fr) (idx : Nat) (p : XY) (P : Affine) (b : Var) (bs : List Var)
    (inv : Var → Bool) (h1 : σ one = 1) (hp : Reads σ p P)
    (hb : ∀ v ∈ b :: bs, bit (readBit (σ v)) = σ v) (before : InputsBefore idx p (b :: bs)) :
    let bits := (b :: bs).map (readSelect σ inv)
    let τ := overlay σ idx (values P bits)
    let limit := idx + 2 + 13 * bs.length
    let out := mulOut p idx (b :: bs)
    Holds τ (mulRows p idx (b :: bs) inv) ∧ RowsBefore limit (mulRows p idx (b :: bs) inv) ∧
      Reads τ out (bitsNat bits • P) ∧ Before limit out.x ∧ Before limit out.y := by
  let sel := if readSelect σ inv b then P else 0
  let sp := pointValues sel
  let τ := overlay σ idx sp
  have e : idx ≤ idx+2 := by omega
  have hb' (v : Var) (hv : v ∈ bs) : τ v = σ v :=
    overlay_before _ _ _ (before.2.2 _ (List.mem_cons_of_mem _ hv))
  have he : bs.map (readSelect τ inv) = bs.map (readSelect σ inv) :=
    List.map_congr_left (fun v hv => by simp [readSelect, hb' v hv])
  obtain ⟨sx, sy⟩ := point_before idx (idx+2) (by omega)
  have t := tail_spec τ (idx+2) p (adjacentPair idx) P sel bs inv h1
    (reads_preserved σ idx sp before.1 before.2.1 hp) (point_writes σ idx sel)
    (fun v hv => hb' v hv ▸ hb v (List.mem_cons_of_mem _ hv))
    ⟨before_mono e before.1, before_mono e before.2.1,
      fun v hv => before_mono e (before.2.2 _ (List.mem_cons_of_mem _ hv))⟩ sx sy
  dsimp only at t
  rw [he, sumTail_eq] at t
  have sr := select_rows σ idx p P b inv h1 hp (hb _ List.mem_cons_self) before.1 before.2.1
    (before.2.2 _ List.mem_cons_self)
  have rb := select_before idx p b (inv b) before.1 before.2.1 (before.2.2 _ List.mem_cons_self)
  have ar : sp.size = 2 := rfl
  dsimp only
  simp only [List.map_cons, values, mulRows, mulOut, rowsBefore_append, holds_append]
  have joined : tailValues sp P sel (bs.map (readSelect σ inv)) =
      sp ++ tailValues #[] P sel (bs.map (readSelect σ inv)) := by
    simpa only [Array.append_empty] using (tail_append sp #[] P sel (bs.map (readSelect σ inv)))
  rw [show pointValues (if readSelect σ inv b then P else 0) = sp from rfl, joined, overlay_append, ar]
  refine ⟨⟨(overlay_rows τ (idx+2) _ rb).mpr sr, t.1⟩, ⟨rowsBefore_mono (by omega) rb, t.2.1⟩, ?_⟩
  have hs : sel + bitsNat (bs.map (readSelect σ inv)) • (P+P) =
      bitsNat (readSelect σ inv b :: bs.map (readSelect σ inv)) • P := by
    rw [bitsNat, add_nsmul, ← two_nsmul P, smul_smul,
      Nat.mul_comm (bitsNat (bs.map (readSelect σ inv))) 2]
    cases he : readSelect σ inv b <;> simp [sel, he, Bool.toNat]
  simpa only [hs] using t.2.2

end Zcash.Pools.Sapling.Circuit.WitnessVariable
