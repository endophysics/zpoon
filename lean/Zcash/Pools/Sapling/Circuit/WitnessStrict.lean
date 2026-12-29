module

public import Zcash.Pools.Sapling.Circuit.SystemStrictRange
public import Zcash.Pools.Sapling.Circuit.WitnessPatch
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System.Strict

open R1CS WitnessPatch

-- The compiler's state allocates each emitted gate at the next auxiliary slot.
private def Consecutive (next : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.out = .aux next ∧ Consecutive (next + 1) gs

private theorem consecutive_snoc {first : Nat} {gs : List Gate} {g : Gate}
    (hc : Consecutive first gs) (hg : g.out = .aux (first + gs.length)) :
    Consecutive first (gs ++ [g]) := by
  induction gs generalizing first with
  | nil => exact ⟨hg, trivial⟩
  | cons a rest ih =>
    refine ⟨hc.1, ih hc.2 ?_⟩
    have e : first + 1 + rest.length = first + (a :: rest).length := by simp; omega
    exact e.symm ▸ hg

private def Linear (first : Nat) (s : State) : Prop :=
  s.nextAux = first + s.backwardGates.length ∧ Consecutive first s.backwardGates.reverse

private theorem linear_emit {first : Nat} {s : State} {g : Gate} (hs : Linear first s)
    (hg : g.out = .aux s.nextAux) : Linear first (s.emit g) := by
  refine ⟨?_, ?_⟩
  · simp [State.emit, hs.1, Nat.add_assoc]
  · simp only [State.emit, List.reverse_cons]
    apply consecutive_snoc hs.2
    simpa only [List.length_reverse, ← hs.1] using hg

private theorem linear_andNext {first : Nat} {p : State × Option Var} (b : Var)
    (hp : Linear first p.1) : Linear first (andNext p b).1 := by
  obtain ⟨s, prev⟩ := p
  cases prev with
  | none => exact hp
  | some a => exact linear_emit hp rfl

private theorem linear_finishRun {first : Nat} {s : State} (hs : Linear first s) :
    Linear first (finishRun s) := by
  have run (xs : List Var) :
      Linear first (xs.foldr (fun b p => andNext p b) (s, none)).1 := by
    induction xs with
    | nil => exact hs
    | cons b rest ih => exact linear_andNext b ih
  have last (xs : List Var) (p : State × Option Var) (hp : Linear first p.1) :
      Linear first (xs.foldl andNext p).1 := by
    induction xs generalizing p with
    | nil => exact hp
    | cons b rest ih => exact ih _ (linear_andNext b hp)
  unfold finishRun
  split
  · exact hs
  · have hh := last s.lastRun.toList _ (run s.currentRun)
    dsimp only
    generalize s.lastRun.toList.foldl andNext
      (s.currentRun.foldr (fun b p => andNext p b) (s, none)) = p at hh ⊢
    cases p
    exact hh

private theorem linear_scanBit {first : Nat} {s t : State} {i : Nat} (hs : Linear first s)
    (he : scanBit s i = some t) : Linear first t := by
  unfold scanBit at he
  split at he
  · cases he
    exact linear_emit hs (g := .alloc (.aux s.nextAux)) rfl
  · simp only [Bind.bind, Option.bind] at he
    split at he
    · contradiction
    · rename_i stop _
      cases he
      exact linear_emit (linear_finishRun hs) (g := .conditional stop (.aux (finishRun s).nextAux)) rfl

private theorem linear_fold {first : Nat} {s t : State} (xs : List Nat) (hs : Linear first s)
    (he : xs.foldlM scanBit s = some t) : Linear first t := by
  induction xs generalizing s with
  | nil => cases he; exact hs
  | cons i rest ih =>
    rw [List.foldlM_cons] at he
    cases e : scanBit s i with
    | none => simp [e] at he
    | some next => exact ih (linear_scanBit hs e) (by simpa [e] using he)

private theorem compile_consecutive {first : Nat} {coord : Var} {b : Block}
    (h : compile first coord = some b) : Consecutive first b.gates := by
  unfold compile at h
  simp only [Bind.bind, Option.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i s hs
    dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      exact (linear_fold _ (by simp [Linear, Consecutive]) hs).2
    · simp only [reduceCtorEq] at h

-- Allocation numbering is immaterial to the size, including at the
-- nonzero starting offsets used by all selected representation sites.
private def shiftVar (k : Nat) : Var → Var
  | .primary i => .primary i
  | .aux i => .aux (k + i)

private def shiftGate (k : Nat) : Gate → Gate
  | .alloc out => .alloc (shiftVar k out)
  | .conditional stop out => .conditional (shiftVar k stop) (shiftVar k out)
  | .conjunction a b out => .conjunction (shiftVar k a) (shiftVar k b) (shiftVar k out)

private def shiftState (k : Nat) (s : State) : State :=
  ⟨k + s.nextAux, s.backwardGates.map (shiftGate k), s.bits.map (shiftVar k),
    s.currentRun.map (shiftVar k), s.lastRun.map (shiftVar k)⟩

private def shiftRun (k : Nat) (p : State × Option Var) : State × Option Var :=
  (shiftState k p.1, p.2.map (shiftVar k))

private theorem andNext_shift (k : Nat) (p : State × Option Var) (b : Var) :
    andNext (shiftRun k p) (shiftVar k b) = shiftRun k (andNext p b) := by
  obtain ⟨s, prev⟩ := p
  cases prev <;> rfl

private theorem foldr_andNext_shift (k : Nat) (bs : List Var) (p : State × Option Var) :
    (bs.map (shiftVar k)).foldr (fun b p => andNext p b) (shiftRun k p) =
      shiftRun k (bs.foldr (fun b p => andNext p b) p) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, andNext_shift]

private theorem foldl_andNext_shift (k : Nat) (bs : List Var) (p : State × Option Var) :
    (bs.map (shiftVar k)).foldl andNext (shiftRun k p) =
      shiftRun k (bs.foldl andNext p) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldl_cons, andNext_shift, ih]

private theorem isEmpty_shift (k : Nat) (s : State) :
    (shiftState k s).currentRun.isEmpty = s.currentRun.isEmpty := by
  simp [shiftState]

private theorem finishRun_shift (k : Nat) (s : State) :
    finishRun (shiftState k s) = shiftState k (finishRun s) := by
  unfold finishRun
  rw [isEmpty_shift]
  split
  · rfl
  · dsimp only [shiftState]
    have hmap : (s.lastRun.map (shiftVar k)).toList = s.lastRun.toList.map (shiftVar k) := by
      cases s.lastRun <;> rfl
    rw [hmap]
    let pair := s.currentRun.foldr (fun b p => andNext p b) (s, none)
    have hfold : (s.currentRun.map (shiftVar k)).foldr (fun b p => andNext p b)
        (shiftState k s, none) = shiftRun k pair := foldr_andNext_shift k s.currentRun (s, none)
    simp only [shiftState] at hfold
    rw [hfold, foldl_andNext_shift]
    rfl

private theorem scanBit_shift (k : Nat) (s : State) (i : Nat) :
    scanBit (shiftState k s) i = (scanBit s i).map (shiftState k) := by
  unfold scanBit
  split
  · rfl
  · dsimp only
    rw [finishRun_shift]
    generalize finishRun s = t
    cases e : t.lastRun <;> simp only [Bind.bind, Option.bind, shiftState, State.emit, e, Option.map]
    rfl

private theorem foldl_scanBit_shift (k : Nat) (is : List Nat) (s : State) :
    is.foldlM scanBit (shiftState k s) = (is.foldlM scanBit s).map (shiftState k) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldlM_cons, List.foldlM_cons, scanBit_shift]
    cases scanBit s i with
    | none => rfl
    | some t => exact ih t

private def shiftBlock (k : Nat) (coord : Var) (b : Block) : Block :=
  ⟨b.gates.map (shiftGate k), b.bits.map (shiftVar k), coord⟩

private theorem compile_shift (first : Nat) (coord baseCoord : Var) :
    compile first coord = (compile 0 baseCoord).map (shiftBlock first coord) := by
  unfold compile
  have h : (List.range 255).reverse.foldlM scanBit { nextAux := first } =
      ((List.range 255).reverse.foldlM scanBit { nextAux := 0 }).map (shiftState first) :=
    foldl_scanBit_shift first _ { nextAux := 0 }
  rw [h]
  generalize (List.range 255).reverse.foldlM scanBit { nextAux := 0 } = r
  cases r with
  | none => rfl
  | some s =>
    simp only [Bind.bind, Option.bind, Option.map, isEmpty_shift]
    split
    · simp [shiftBlock, shiftState, List.map_reverse]
    · rfl

set_option maxRecDepth 8192 in
private theorem compile_zero_count :
    (compile 0 (.primary 0)).map (fun b => b.gates.length) = some 387 := by
  decide

/-- All strict coordinate decompositions allocate the same number of gates,
    regardless of the starting slot or the coordinate wire. -/
theorem compile_gates_length {first : Nat} {coord : Var} {b : Block}
    (h : compile first coord = some b) : b.gates.length = 387 := by
  have e := congrArg (Option.map fun (b : Block) => b.gates.length) h
  rw [compile_shift first coord (.primary 0), Option.map_map] at e
  simpa only [Function.comp_def, shiftBlock, List.length_map, compile_zero_count, Option.map_some,
    Option.some.injEq] using e.symm

attribute [local irreducible] Strict.compile

/-- The allocated value and remaining digits after one gate. -/
def GateStep (read : Var → Fr) (digits : List Bool) (g : Gate) : Fr × List Bool :=
  match g with
  | .conjunction a b _ => (bit (readBit (read a) && readBit (read b)), digits)
  | .alloc _ | .conditional _ _ => (bit (digits.headD false), digits.tail)

/-- The scan reads previously allocated prefix products and appends exactly one
    value per row. An ordinary or conditional bit consumes one big-endian digit. -/
def fill (σ : Var → Fr) (first : Nat) (acc : Array Fr) (digits : List Bool) :
    List Gate → Array Fr
  | [] => acc
  | g :: gs =>
    let step := GateStep (overlay σ first acc) digits g
    fill σ first (acc.push step.1) step.2 gs

private theorem fill_size (σ : Var → Fr) (first : Nat) (acc : Array Fr) (digits : List Bool)
    (gs : List Gate) : (fill σ first acc digits gs).size = acc.size + gs.length := by
  induction gs generalizing acc digits with
  | nil => simp [fill]
  | cons g gs ih =>
    rw [fill, ih, Array.size_push, List.length_cons]
    omega

private theorem fill_extends (σ : Var → Fr) (first : Nat) (acc : Array Fr) (digits : List Bool)
    (gs : List Gate) : ∃ tail, fill σ first acc digits gs = acc ++ tail := by
  induction gs generalizing acc digits with
  | nil => exact ⟨#[], by simp [fill]⟩
  | cons g gs ih =>
    rw [fill]
    obtain ⟨tail, ht⟩ := ih (acc.push (GateStep (overlay σ first acc) digits g).1)
      (GateStep (overlay σ first acc) digits g).2
    exact ⟨#[(GateStep (overlay σ first acc) digits g).1] ++ tail,
      by rw [ht, Array.push_eq_append, Array.append_assoc]⟩

private theorem fill_prefix (σ : Var → Fr) (first : Nat) (acc : Array Fr) (digits : List Bool)
    (gs : List Gate) (suffix : Array Fr) {v : Var} (hv : Before (first + acc.size) v) :
    overlay σ first (fill σ first acc digits gs ++ suffix) v = overlay σ first acc v := by
  obtain ⟨tail, ht⟩ := fill_extends σ first acc digits gs
  rw [ht, Array.append_assoc, overlay_append]
  exact overlay_before _ _ _ hv

private theorem overlay_push_new (σ : Var → Fr) (first : Nat) (acc : Array Fr) (x : Fr) :
    overlay σ first (acc.push x) (.aux (first + acc.size)) = x := by
  rw [overlay_aux_inside _ _ _ (by omega) (by simp)]
  simp

private theorem gate_before {n : Nat} (g : Gate) (ho : Before n g.out)
    (hu : ∀ v ∈ g.uses, Before n v) : RowBefore n g.row := by
  cases g <;> simp_all [Gate.row, Gate.uses, Gate.out, RowBefore, GadgetRows.boolean,
    GadgetRows.conditionalBoolean, Before]

private def Supports.Before (supports : Supports) (n : Nat) : Prop :=
  ∀ v ws, (v, ws) ∈ supports → WitnessPatch.Before n v

private theorem findSupport_mem {supports : Supports} {v : Var} {ws : List Var}
    (h : findSupport v supports = some ws) : (v, ws) ∈ supports := by
  unfold findSupport at h
  cases hf : supports.find? (fun p => decide (p.1 = v)) with
  | none => simp [hf] at h
  | some p =>
    have he := of_decide_eq_true (List.find?_some (p := fun p : Var × List Var => decide (p.1 = v)) hf)
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨w, bs⟩ := p
    have hw : w = v := he
    have hb : bs = ws := by simpa [hf] using h
    simpa [hw, hb] using hm

private structure ScanResult (τ : Var → Fr) (last : Nat) (gs : List Gate)
    (bits : List Var) (digits : List Bool) : Prop where
  holds : GadgetRows.Holds τ (gs.map Gate.row)
  locality : RowsBefore last (gs.map Gate.row)
  boolean : ∀ v ∈ bits, IsBit τ v ∧ Before last v
  read : bits.map (readBit ∘ τ) = digits

private theorem ScanResult.cons_gate {τ : Var → Fr} {last : Nat} {g : Gate} {gs : List Gate}
    {bits : List Var} {digits : List Bool} (res : ScanResult τ last gs bits digits)
    (hr : g.row.Holds τ) (hl : RowBefore last g.row) : ScanResult τ last (g :: gs) bits digits :=
  ⟨(GadgetRows.holds_cons ..).mpr ⟨hr, res.holds⟩, (rowsBefore_cons ..).mpr ⟨hl, res.locality⟩,
    res.boolean, res.read⟩

private theorem ScanResult.cons_bit {τ : Var → Fr} {last : Nat} {g : Gate} {gs : List Gate}
    {bits : List Var} {digits : List Bool} {d : Bool} (res : ScanResult τ last gs bits digits)
    (hr : g.row.Holds τ) (hl : RowBefore last g.row) (hv : τ g.out = bit d)
    (hb : Before last g.out) : ScanResult τ last (g :: gs) (g.out :: bits) (d :: digits) := by
  refine ⟨(res.cons_gate hr hl).holds, (res.cons_gate hr hl).locality, ?_, ?_⟩
  · intro v hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by simp [IsBit, hv], hb⟩
    · exact res.boolean v hm
  · simp only [List.map_cons, Function.comp_apply, hv, readBit_bit, res.read]

private theorem checked_fill (σ : Var → Fr) (first : Nat) (final : Array Fr)
    (h1 : σ (.primary 0) = 1) (gs : List Gate) (acc : Array Fr) (suffix : Array Fr)
    (limit digits : List Bool) (bits ones : List Var) (support : Supports)
    (hc : Consecutive (first + acc.size) gs)
    (hFinal : final = fill σ first acc digits gs ++ suffix)
    (hRange : checkScan gs limit bits support ones = true)
    (hS : support.Sound (overlay σ first final)) (hB : support.Before (first + acc.size))
    (hscan : StrictScan (ones.all (readBit ∘ overlay σ first final)) limit digits) :
    ScanResult (overlay σ first final) (first + final.size) gs bits digits := by
  let τ := overlay σ first final
  change support.Sound τ at hS
  change StrictScan (ones.all (readBit ∘ τ)) limit digits at hscan
  change ScanResult τ (first + final.size) gs bits digits
  induction gs generalizing acc limit digits bits ones support with
  | nil =>
    have ⟨hl, hb⟩ : limit = [] ∧ bits = [] := by simpa [checkScan] using hRange
    subst limit bits
    cases digits with
    | nil => exact ⟨by simp, by simp, by simp, rfl⟩
    | cons => contradiction
  | cons g gs ih =>
    let next := acc.push (GateStep (overlay σ first acc) digits g).1
    let rest := (GateStep (overlay σ first acc) digits g).2
    have hNext : final = fill σ first next rest gs ++ suffix := hFinal
    have hLen : next.size = acc.size + 1 := by simp [next]
    have hCon : Consecutive (first + next.size) gs := by
      rw [hLen, ← Nat.add_assoc]
      exact hc.2
    have hOut : τ g.out = (GateStep (overlay σ first acc) digits g).1 := by
      rw [hc.1]
      calc
        τ (.aux (first + acc.size)) = overlay σ first next (.aux (first + acc.size)) := by
          change overlay σ first final _ = _
          rw [hNext]
          exact fill_prefix _ _ _ _ _ _ (show first + acc.size < first + next.size by omega)
        _ = _ := overlay_push_new ..
    have hRead {v} (hv : Before (first + acc.size) v) : τ v = overlay σ first acc v := by
      change overlay σ first final v = _
      rw [hFinal]
      exact fill_prefix _ _ _ _ _ _ hv
    have hSize : acc.size < final.size := by
      rw [hFinal, Array.size_append, fill_size, List.length_cons]
      omega
    have hOutLast : Before (first + final.size) g.out := by
      rw [hc.1]
      exact Nat.add_lt_add_left hSize first
    have oldNext : support.Before (first + next.size) :=
      fun v ws hm => before_mono (by omega) (hB v ws hm)
    have addBefore (ws : List Var) : Supports.Before ((g.out, ws) :: support) (first + next.size) := by
      intro v vs hm
      rcases List.mem_cons.mp hm with he | hm
      · rw [(Prod.mk.inj he).1, hc.1]
        exact show first + acc.size < first + next.size by omega
      · exact oldNext v vs hm
    have useLast {v ws} (hm : findSupport v support = some ws) : Before (first + final.size) v :=
      before_mono (by omega) (hB v ws (findSupport_mem hm))
    have useRead {v ws} (hm : findSupport v support = some ws) : τ v = overlay σ first acc v :=
      hRead (hB v ws (findSupport_mem hm))
    have hOne : τ (.primary 0) = 1 := h1
    cases g with
    | conjunction a b out =>
      cases ha : findSupport a support with
      | none => simp [checkScan, ha] at hRange
      | some xs =>
        cases hb : findSupport b support with
        | none => simp [checkScan, ha, hb] at hRange
        | some ys =>
          have hA := findSupport_sound τ support hS a xs ha
          have hB := findSupport_sound τ support hS b ys hb
          have hout : τ out = bit (readBit (τ a) && readBit (τ b)) := by
            simpa only [Gate.out, GateStep, ← useRead ha, ← useRead hb] using hOut
          have hr : (Gate.conjunction a b out).row.Holds τ := by
            have e := (and_row (readBit (τ a)) (readBit (τ b)) (τ out)).mpr hout
            unfold IsBit at hA hB
            rw [hA.1, hB.1] at e
            simpa [Gate.row, Constraint.Holds] using e
          have hs : Supports.Sound ((out, xs ++ ys) :: support) τ := by
            intro v ws hm
            rcases List.mem_cons.mp hm with he | hm
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
              simp [IsBit, hout, hA.2, hB.2, List.all_append]
            · exact hS v ws hm
          have result := ih next limit rest bits ones ((out, xs ++ ys) :: support) hCon hNext
            (by simpa [checkScan, ha, hb] using hRange) (addBefore _) hs hscan
          exact result.cons_gate hr (gate_before _ hOutLast (by
            simpa [Gate.uses] using (And.intro (useLast ha) (useLast hb))))
    | alloc out =>
      cases limit with
      | nil => simp [checkScan] at hRange
      | cons k ks =>
        cases k with
        | false => cases bits <;> simp [checkScan] at hRange
        | true =>
          cases bits with
          | nil => simp [checkScan] at hRange
          | cons v vs =>
            obtain ⟨he, hTail⟩ : v = out ∧ checkScan gs ks vs ((out, [out]) :: support) (out :: ones) = true := by
              simpa [checkScan] using hRange
            subst v
            cases digits with
            | nil => contradiction
            | cons d ds =>
              have hout : τ out = bit d := hOut
              have hr := (GadgetRows.boolean_holds τ hOne out).mpr (by simp [hout])
              have hs : Supports.Sound ((out, [out]) :: support) τ := by
                intro v ws hm
                rcases List.mem_cons.mp hm with he | hm
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
                  simp [IsBit, hout]
                · exact hS v ws hm
              have hscan' : StrictScan ((out :: ones).all (readBit ∘ τ)) ks ds := by
                simpa [StrictScan, hout, Bool.and_comm] using hscan
              have result := ih next ks rest vs (out :: ones) ((out, [out]) :: support)
                hCon hNext hTail (addBefore _) hs hscan'
              exact result.cons_bit hr (gate_before _ hOutLast (by simp [Gate.uses])) hout hOutLast
    | conditional stop out =>
      cases limit with
      | nil => simp [checkScan] at hRange
      | cons k ks =>
        cases k with
        | true => cases bits <;> simp [checkScan] at hRange
        | false =>
          cases bits with
          | nil => simp [checkScan] at hRange
          | cons v vs =>
            cases hf : findSupport stop support with
            | none => simp [checkScan, hf] at hRange
            | some seen =>
              obtain ⟨⟨he, same⟩, hTail⟩ : (v = out ∧ sameSupport seen ones = true) ∧
                  checkScan gs ks vs support ones = true := by
                simpa only [checkScan, hf, Bool.and_eq_true, decide_eq_true_eq] using hRange
              subst v
              cases digits with
              | nil => contradiction
              | cons d ds =>
                have hout : τ out = bit d := hOut
                have hstop := findSupport_sound τ support hS stop seen hf
                have hguard := hstop.2.trans (sameSupport_all seen ones same (readBit ∘ τ))
                have hr := (GadgetRows.conditional_boolean_holds τ hOne stop out hstop.1).mpr
                  ⟨by simp [hout], fun he => by simpa [hout] using hscan.1 (hguard.symm.trans he)⟩
                have result := ih next ks rest vs ones support hCon hNext hTail oldNext hS hscan.2
                exact result.cons_bit hr (gate_before _ hOutLast (by
                  simpa [Gate.uses] using (useLast hf))) hout hOutLast

private theorem bitsNat_leBits {n x : Nat} (hx : x < 2 ^ n) :
    bitsNat (NoteTree.leBits n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitsNat_bit]
  by_cases hi : i < n
  · simp [NoteTree.leBits, hi]
  · have hi' : (NoteTree.leBits n x).length ≤ i := by simpa [NoteTree.leBits] using hi
    rw [List.getElem?_eq_none hi', Option.getD_none, Nat.testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]

/-- The canonical field residue, in the order of the strict scan. -/
def coordinateDigits (x : Fr) : List Bool := (NoteTree.leBits 255 x.val).reverse

private theorem coordinateScan (x : Fr) : StrictScan true limitBits (coordinateDigits x) := by
  apply (strictScan_iff ..).mpr
  refine ⟨by simp only [coordinateDigits, limitBits, NoteTree.leBits, List.length_reverse,
    List.length_ofFn, List.length_map, List.length_range], fun _ => ?_⟩
  rw [limitBits_value]
  have hx : x.val < Statement.jubjubQ := x.val_lt
  have hfit : x.val < 2 ^ 255 := hx.trans (by decide)
  simpa only [bitsBE, coordinateDigits, List.reverse_reverse, bitsNat_leBits hfit] using
    Nat.le_sub_one_of_lt hx

private theorem unpack_before {n : Nat} {coord : Var} {bs : List Var}
    (hc : Before n coord) (hb : ∀ b ∈ bs, Before n b) : RowBefore n (GadgetRows.unpack coord bs) := by
  have packed (lc : Fr) (t : Term) (hm : t ∈ GadgetRows.packLC bs lc) : Before n t.var := by
    induction bs generalizing lc with
    | nil => simp [GadgetRows.packLC] at hm
    | cons b bs ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hb b (by simp)
      · exact ih (fun v hv => hb v (by simp [hv])) _ hm
  have h (t : Term) (ht : t ∈ GadgetRows.packLC bs ++ [GadgetRows.term coord (-1)]) :
      Before n t.var := by
    rcases List.mem_append.mp ht with ht | ht
    · exact packed _ _ ht
    · rw [List.mem_singleton.mp ht]
      exact hc
  simpa [RowBefore, GadgetRows.unpack] using h

/-- Append a block to a contiguous strict region already under construction. -/
def Block.fill (b : Block) (first : Nat) (σ : Var → Fr) (acc : Array Fr) : Array Fr :=
  Strict.fill σ first acc (coordinateDigits (σ b.coord)) b.gates

private theorem Block.fill_size (b : Block) (first : Nat) (σ : Var → Fr) (acc : Array Fr) :
    (b.fill first σ acc).size = acc.size + b.gates.length := Strict.fill_size ..

private theorem Block.fill_spec (b : Block) (first : Nat) (σ : Var → Fr) (acc suffix final : Array Fr)
    (hFinal : final = b.fill first σ acc ++ suffix)
    (hCompile : compile (first + acc.size) b.coord = some b) (hRange : b.checkRange = true)
    (hCoord : Before first b.coord) (h1 : σ (.primary 0) = 1) :
    let τ := overlay σ first final
    GadgetRows.Holds τ b.rows ∧ RowsBefore (first + final.size) b.rows ∧
      (∀ v ∈ b.bits, IsBit τ v ∧ Before (first + final.size) v) ∧
      b.bits.map (readBit ∘ τ) = NoteTree.leBits 255 (σ b.coord).val := by
  let τ := overlay σ first final
  have hscan := checked_fill σ first final h1 b.gates acc suffix limitBits
    (coordinateDigits (σ b.coord)) b.bits.reverse [] [] (compile_consecutive hCompile) hFinal hRange
    (by simp [Supports.Sound]) (by simp [Supports.Before]) (coordinateScan (σ b.coord))
  have hBits : b.bits.map (readBit ∘ τ) = NoteTree.leBits 255 (σ b.coord).val := by
    have e := congrArg List.reverse hscan.read
    simpa only [τ, List.map_reverse, coordinateDigits, List.reverse_reverse] using e
  have hBit (v) (hv : v ∈ b.bits) : IsBit τ v ∧ Before (first + final.size) v :=
    hscan.boolean _ (List.mem_reverse.mpr hv)
  have hu : (GadgetRows.unpack b.coord b.bits).Holds τ := by
    apply (GadgetRows.unpack_holds τ b.coord b.bits (fun v hv => boolean_row.mpr (hBit v hv).1)).mpr
    have hkeep : τ b.coord = σ b.coord := overlay_before _ _ _ hCoord
    rw [hBits, hkeep, bitsNat_leBits ((σ b.coord).val_lt.trans (by decide)), ZMod.natCast_zmod_val]
  have hlocal := unpack_before (before_mono (Nat.le_add_right _ _) hCoord) (fun v hv => (hBit v hv).2)
  refine ⟨?_, (rowsBefore_append ..).mpr ⟨hscan.locality, ?_⟩, hBit, hBits⟩
  · intro row hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hscan.holds row hm
    · simpa only [List.mem_singleton.mp hm] using hu
  · intro row hm
    simpa only [List.mem_singleton.mp hm] using hlocal

/-- Deterministic strict decomposition of the canonical residue of the
    coordinate, with prefix products in exact Bellman allocation order. -/
def Block.witnessValues (b : Block) (first : Nat) (σ : Var → Fr) : Array Fr := b.fill first σ #[]

@[simp] theorem Block.witnessValues_size (b : Block) (first : Nat) (σ : Var → Fr) :
    (b.witnessValues first σ).size = b.gates.length := by
  simp [Block.witnessValues, Block.fill_size]

theorem Block.witnessValues_spec {first : Nat} {b : Block} (σ : Var → Fr)
    (hCompile : compile first b.coord = some b) (hRange : b.checkRange = true)
    (hCoord : Before first b.coord) (h1 : σ (.primary 0) = 1) :
    let values := b.witnessValues first σ
    let τ := overlay σ first values
    GadgetRows.Holds τ b.rows ∧ RowsBefore (first + values.size) b.rows ∧
      (∀ v ∈ b.bits, IsBit τ v ∧ Before (first + values.size) v) ∧
      b.bits.map (readBit ∘ τ) = NoteTree.leBits 255 (σ b.coord).val :=
  b.fill_spec first σ #[] #[] _ (by simp [Block.witnessValues]) (by simpa using hCompile) hRange hCoord h1

/-- Fill the two contiguous strict blocks. The selected site's structural
    admission supplies the compiled blocks, independently of any valuation. -/
def ReprSite.witnessValues (site : ReprSite) (σ : Var → Fr) : Array Fr :=
  match site.compile with
  | none => #[]
  | some (u, v) => v.fill site.firstAux σ (u.witnessValues site.firstAux σ)

theorem ReprSite.witnessValues_size (site : ReprSite) (σ : Var → Fr) {u v : Block}
    (hCompile : site.compile = some (u, v)) :
    (site.witnessValues σ).size = u.gates.length + v.gates.length := by
  simp only [ReprSite.witnessValues, hCompile, Block.fill_size, Block.witnessValues_size]

private theorem ReprSite.compile_parts {site : ReprSite} {u v : Block}
    (h : site.compile = some (u, v)) :
    Strict.compile site.firstAux site.point.x = some u ∧
      Strict.compile (site.firstAux + u.gates.length) site.point.y = some v := by
  unfold ReprSite.compile at h
  simp only [Bind.bind, Option.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i x hu
    dsimp only at h
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i y hv
      have ⟨hxu, hyv⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hxu ▸ hu, hxu ▸ hyv ▸ hv⟩

attribute [local irreducible] ReprSite.compile Block.checkRange

/-- Every compiled strict representation site writes precisely 774 slots. -/
theorem ReprSite.witnessValues_size_eq_774 (site : ReprSite) (σ : Var → Fr) {u v : Block}
    (hCompile : site.compile = some (u, v)) : (site.witnessValues σ).size = 774 := by
  obtain ⟨hu, hv⟩ := site.compile_parts hCompile
  rw [site.witnessValues_size σ hCompile, compile_gates_length hu, compile_gates_length hv]

/-- For every pair of coordinate field elements, the produced site holds all
    exact rows, keeps its input coordinates, and exposes the canonical point
    representation. Structural premises do not inspect a witness or a solver. -/
theorem ReprSite.witnessValues_spec (site : ReprSite) (σ : Var → Fr) {u v : Block} {ports : List Var}
    (hCompile : site.compile = some (u, v)) (hPorts : site.ports = some ports)
    (hRange : site.checkRange = true) (h1 : σ (.primary 0) = 1)
    (hx : Before site.firstAux site.point.x) (hy : Before site.firstAux site.point.y) :
    let values := site.witnessValues σ
    let τ := overlay σ site.firstAux values
    values.size = u.gates.length + v.gates.length ∧ GadgetRows.Holds τ (u.rows ++ v.rows) ∧
      RowsBefore (site.firstAux + values.size) (u.rows ++ v.rows) ∧
      (∀ w ∈ ports, IsBit τ w ∧ Before (site.firstAux + values.size) w) ∧
      ports.map (readBit ∘ τ) = NoteTree.leBits 256 (site.point.read σ).representation.toNat := by
  let first := site.firstAux
  let values := site.witnessValues σ
  let τ := overlay σ first values
  have ⟨hcu, hcv⟩ := site.compile_parts hCompile
  have ⟨hxu, hyv⟩ := ReprSite.compile_coords hCompile
  unfold ReprSite.checkRange at hRange
  rw [hCompile] at hRange
  change (u.checkRange && v.checkRange) = true at hRange
  rw [Bool.and_eq_true] at hRange
  obtain ⟨hru, hrv⟩ := hRange
  let acc := u.witnessValues first σ
  have hFill : values = v.fill first σ acc := by
    simp only [values, ReprSite.witnessValues, hCompile, first, acc]
  have ⟨suffix, hSuffix⟩ : ∃ tail, v.fill first σ acc = acc ++ tail :=
    fill_extends σ first acc (coordinateDigits (σ v.coord)) v.gates
  have hu := u.fill_spec first σ #[] suffix values (hFill.trans hSuffix)
    (by simpa only [Array.size_empty, Nat.add_zero, first, hxu] using hcu) hru (hxu ▸ hx) h1
  have hv := v.fill_spec first σ acc #[] values (by simpa only [Array.append_empty] using hFill)
    (by simpa only [acc, Block.witnessValues_size, first, hyv] using hcv) hrv (hyv ▸ hy) h1
  cases hsign : u.bits with
  | nil => simp [ReprSite.ports, hCompile, hsign] at hPorts
  | cons sign tail =>
    have hp : ports = v.bits ++ [sign] := by
      simpa [ReprSite.ports, hCompile, hsign, eq_comm] using hPorts
    have hsignMem : sign ∈ u.bits := by simp [hsign]
    have hPortsBits : ∀ w ∈ ports, IsBit τ w ∧ Before (first + values.size) w := by
      intro w hm
      rw [hp, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hv.2.2.1 w hm
      · exact (List.mem_singleton.mp hm) ▸ hu.2.2.1 sign hsignMem
    refine ⟨site.witnessValues_size σ hCompile, ?_, (rowsBefore_append ..).mpr ⟨hu.2.1, hv.2.1⟩,
      hPortsBits, ?_⟩
    · intro row hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hu.1 row hm
      · exact hv.1 row hm
    · have hU : u.bits.map (readBit ∘ τ) = _ := hu.2.2.2
      have hV : v.bits.map (readBit ∘ τ) = _ := hv.2.2.2
      have hlenV := congrArg List.length hV
      have hlenV : v.bits.length = 255 := by
        simpa only [NoteTree.leBits, List.length_ofFn, List.length_map] using hlenV
      have hxlt : (σ site.point.x).val < Statement.jubjubQ := (σ site.point.x).val_lt
      have hylt : (σ site.point.y).val < Statement.jubjubQ := (σ site.point.y).val_lt
      have hq : Statement.jubjubQ < 2 ^ 255 := by decide
      have hsignVal : (readBit (τ sign)).toNat = (σ site.point.x).val % 2 := by
        have e := congrArg bitsNat hU
        rw [bitsNat_leBits ((σ u.coord).val_lt.trans hq), hxu] at e
        rw [← e, hsign, List.map_cons, Function.comp_apply, bitsNat]
        change (readBit (τ sign)).toNat = _
        cases readBit (τ sign) <;> simp
      have hLen : (ports.map (readBit ∘ τ)).length = 256 := by simp [hp, hlenV]
      have hVal : bitsNat (ports.map (readBit ∘ τ)) =
          (σ site.point.y).val + 2 ^ 255 * ((σ site.point.x).val % 2) := by
        rw [hp, List.map_append, bitsNat_append, List.length_map, hlenV, hV,
          bitsNat_leBits ((σ v.coord).val_lt.trans hq), hyv]
        simp only [List.map_cons, List.map_nil, Function.comp_apply, bitsNat, mul_zero, add_zero, hsignVal]
      have hFit := bitsNat_lt (ports.map (readBit ∘ τ))
      rw [hLen, hVal] at hFit
      have hRep : (site.point.read σ).representation.toNat =
          (σ site.point.y).val + 2 ^ 255 * ((σ site.point.x).val % 2) := by
        simp [GadgetRows.XY.read, Statement.Coordinates.point, Statement.baseOfNat,
          Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]
        exact hFit
      have he := leBits_bitsNat (ports.map (readBit ∘ τ))
      rw [hLen, hVal, ← hRep] at he
      exact he.symm

end Zcash.Pools.Sapling.Circuit.System.Strict
