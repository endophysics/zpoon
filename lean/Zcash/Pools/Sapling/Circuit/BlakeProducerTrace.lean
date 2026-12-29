module

public import Zcash.Pools.Sapling.Circuit.BlakeProducerCore
public import Zcash.Pools.Sapling.Circuit.GadgetRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS

private def LCBefore (n : Nat) (lc : LC) : Prop := ∀ t ∈ lc, Before n t.var

private theorem before_append {n : Nat} {xs ys : LC} (hx : LCBefore n xs) (hy : LCBefore n ys) :
    LCBefore n (xs ++ ys) := fun t ht => (List.mem_append.mp ht).elim (hx t) (hy t)

private theorem before_scale {n : Nat} {xs : LC} (h : LCBefore n xs) (c : Fr) :
    LCBefore n (scale c xs) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h s hs

private theorem before_weighted {n : Nat} {ls : List LC} (h : ∀ l ∈ ls, LCBefore n l) :
    LCBefore n (weighted ls) := by
  induction ls with
  | nil => simp [weighted, LCBefore]
  | cons l ls ih =>
    exact before_append (h l (by simp)) (before_scale (ih fun s hs => h s (by simp [hs])) 2)

private theorem wire_before {n : Nat} (w : Wire) (h : Before n w.var) : LCBefore n w.lc := by
  obtain ⟨v, neg⟩ := w
  cases neg <;> simpa [Wire.lc, LCBefore, one, Before] using h

/-- The physical terms in a packed signed word refer only to its input wires
    or to the distinguished primary one. -/
theorem wiresLC_before {n k : Nat} (w : Vector Wire k) (h : ∀ i : Fin k, Before n w[i].var) :
    ∀ t ∈ wiresLC w, Before n t.var := by
  apply before_weighted
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact wire_before w[i] (h i)

private theorem word_lc_before {n : Nat} (x : UInt32Ref)
    (h : ∀ w ∈ x.wiresUsed, Before n w.var) : LCBefore n x.lc := by
  cases x with
  | wires w => exact wiresLC_before w (fun i => h _ (by simp [UInt32Ref.wiresUsed]))
  | constant x =>
    apply before_weighted
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    split <;> simp [LCBefore, one, Before]

private theorem xor_lc_before {n : Nat} {x y z : Var}
    (hx : Before n x) (hy : Before n y) (hz : Before n z) (lc : LC)
    (hl : lc ∈ [(xorRow x y z).a, (xorRow x y z).b, (xorRow x y z).c]) : LCBefore n lc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · simp [xorRow, LCBefore, hx]
  · simp [xorRow, LCBefore, hy]
  · simp [xorRow, LCBefore, hx, hy, hz]

private theorem action_scope (a : Action) (read : ∀ w ∈ a.reads, Before a.start w.var) :
    ∀ lc ∈ a.forms, LCBefore a.limit lc := by
  have old (w : Wire) (hw : w ∈ a.reads) : Before a.limit w.var :=
    (read w hw).mono (Nat.le_add_right _ _)
  cases a with
  | xor x y start =>
    intro lc hl
    simp only [Action.forms, Action.lanes, List.flatMap_nil, List.append_nil, List.mem_flatMap] at hl
    obtain ⟨r, hr, hl⟩ := hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    have hx : Before ((Action.xor x y start).limit) x[i].var := old _ (by simp [Action.reads])
    have hy : Before ((Action.xor x y start).limit) y[i].var := old _ (by simp [Action.reads])
    have hz : Before ((Action.xor x y start).limit) (.aux (start + i.val)) :=
      Nat.add_lt_add_left i.isLt _
    unfold xorWireRow at hl
    split at hl
    · exact xor_lc_before hy hx hz lc hl
    · exact xor_lc_before hx hy hz lc hl
  | add s start =>
    intro lc hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      have hz : Before ((Action.add s start).limit) (.aux (start + i.val)) :=
        Nat.add_lt_add_left i.isLt _
      rcases List.mem_cons.mp hl with he | hl
      · rw [he]; simp [booleanRow, LCBefore, one, Before, Action.limit, Action.start, Action.size, i.isLt]
      · rcases List.mem_cons.mp hl with he | hl
        · rw [he]; simp [booleanRow, LCBefore, hz]
        · rw [List.mem_singleton.mp hl]; simp [booleanRow, LCBefore]
    · simp only [Action.lanes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hl
      rcases List.mem_cons.mp hl with he | hl
      · rw [he]
        intro t ht
        obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
        exact word_lc_before x (fun w hw => old w (List.mem_flatMap.mpr ⟨x, hx, hw⟩)) t ht
      · rw [List.mem_singleton.mp hl]
        apply wiresLC_before
        intro i
        simp [allocate, Action.limit, Action.start, Action.size, Before]

private theorem packed_side_before {n : Nat} (pending : List Lane) (f : Lane → LC)
    (hf : ∀ e ∈ pending, LCBefore n (f e)) : LCBefore n (pack f pending) := by
  induction pending with
  | nil => simp [pack, LCBefore]
  | cons e es ih =>
    exact before_append (hf _ (by simp))
      (before_scale (ih fun e he => hf e (by simp [he])) _)

private theorem packed_before {n : Nat} (pending : List Lane)
    (h : ∀ e ∈ pending, LCBefore n e.left ∧ LCBefore n e.right) :
    WitnessPatch.RowBefore n (packedRow pending) :=
  ⟨packed_side_before _ _ (fun e he => (h e he).1), by simp [packedRow, one, WitnessPatch.Before],
    packed_side_before _ _ (fun e he => (h e he).2)⟩

private theorem render_before {n : Nat} (pending : List Lane) (as : List Action)
    (h : ∀ e ∈ pending, LCBefore n e.left ∧ LCBefore n e.right)
    (ha : ∀ a ∈ as, ∀ lc ∈ a.forms, LCBefore n lc) : WitnessPatch.RowsBefore n (render pending as) := by
  induction as generalizing pending with
  | nil =>
    rw [render]
    split
    · simp
    · exact (WitnessPatch.rowsBefore_cons ..).mpr ⟨packed_before pending h, by simp⟩
  | cons a as ih =>
    rw [render, WitnessPatch.rowsBefore_append]
    have head := ha a (by simp)
    have tail (b : Action) (hb : b ∈ as) := ha b (List.mem_cons_of_mem _ hb)
    have lane (e : Lane) (he : e ∈ a.lanes) : LCBefore n e.left ∧ LCBefore n e.right := by
      have member (lc : LC) (hl : lc ∈ [e.left, e.right]) : lc ∈ a.forms :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hl⟩)
      exact ⟨head _ (member _ (by simp)), head _ (member _ (by simp))⟩
    constructor
    · intro r hr
      have member (lc : LC) (hl : lc ∈ [r.a, r.b, r.c]) : lc ∈ a.forms :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)
      exact ⟨head _ (member _ (by simp)), head _ (member _ (by simp)), head _ (member _ (by simp))⟩
    · split
      · exact ih _ (fun e he => (List.mem_append.mp he).elim (h e) (lane e)) tail
      · exact (WitnessPatch.rowsBefore_cons ..).mpr ⟨packed_before pending h, ih _ lane tail⟩

private def Live (first next : Nat) (source : List Var) (v : Var) : Prop :=
  Before next v ∧ (Before first v → v ∈ source)

private instance (first next : Nat) (source : List Var) (v : Var) : Decidable (Live first next source v) := by
  unfold Live
  infer_instance

private def LiveBits (first next : Nat) (source : List Var) (get : Lookup) : Prop :=
  ∀ v, Live first next source v → (Wire.mk v false).IsBit get

/-- `Program.Verified` is parametric in the ambient field valuation. Mark
    out-of-scope locations by a non-Boolean value to show that its bit
    obligations cannot read one of those locations. -/
private theorem live_of_all_bits {first next : Nat} {source : List Var} {w : Wire}
    (h : ∀ get, LiveBits first next source get → w.IsBit get) : Live first next source w.var := by
  let get (v : Var) : Fr := if Live first next source v then bit false else 2
  have bits : LiveBits first next source get := by
    intro v hv
    simp [get, hv, Wire.IsBit]
  by_contra hb
  have impossible : (2 : Fr) = bit (readBit 2) := by simpa [get, hb, Wire.IsBit] using h get bits
  have different₀ : (2 : Fr) ≠ 0 := by decide
  have different₁ : (2 : Fr) ≠ 1 := by decide
  generalize readBit (2 : Fr) = b at impossible
  cases b
  · exact different₀ impossible
  · exact different₁ impossible

private theorem fresh_live {first next n : Nat} {source : List Var} (h : first ≤ next)
    (i : Fin n) : Live first (next + n) source (.aux (next + i.val)) :=
  ⟨Nat.add_lt_add_left i.isLt next, fun hi => by change next + i.val < first at hi; omega⟩

private theorem live_step {first next extra : Nat} {source : List Var} {get : Lookup}
    (h : LiveBits first (next + extra) source get) : LiveBits first next source get :=
  fun v hv => h v ⟨hv.1.mono (Nat.le_add_right _ _), hv.2⟩

private theorem Program.run_scopes (p : Program α) (first start : Nat) (source : List Var)
    (le : first ≤ start) (post : α → Lookup → Prop)
    (verified : ∀ get, LiveBits first start source get → p.Verified get false (fun o => post o get)) :
    let r := p.run start
    start ≤ r.nextAux ∧ Ordered start r.actions ∧ SourcePorts source first r.actions ∧
      (∀ a ∈ r.actions, a.limit ≤ r.nextAux) ∧
      ∀ get, LiveBits first r.nextAux source get → post r.output get := by
  induction p generalizing start with
  | done o => exact ⟨Nat.le_refl _, trivial, by simp [SourcePorts, Program.run], by simp [Program.run], verified⟩
  | xor x y k ih =>
    let a := Action.xor x y start
    let dst := UInt32Ref.wires (xorWires x y start)
    have reads (w : Wire) (hw : w ∈ a.reads) : Live first start source w.var := by
      apply live_of_all_bits
      intro get bits
      have v := verified get bits
      change (UInt32Ref.wires x).IsBitWord get ∧ (UInt32Ref.wires y).IsBitWord get ∧ _ at v
      rcases List.mem_append.mp hw with hx | hy
      · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hx)
        exact v.1 ⟨i, hi⟩
      · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hy)
        exact v.2.1 ⟨i, hi⟩
    have step : ∀ get, LiveBits first (start + 32) source get →
        (k dst).Verified get false (fun o => post o get) := by
      intro get bits
      apply (verified get (live_step bits)).2.2 dst
      refine ⟨?_, by simp⟩
      intro i
      simpa only [dst, xorWires, Fin.getElem_fin, Vector.getElem_ofFn, Wire.IsBit] using
        bits (.aux (start + i.val)) (fresh_live (source := source) le i)
    obtain ⟨le', ordered, ports, bound, out⟩ := ih dst (start + 32) (by omega) step
    refine ⟨(Nat.le_add_right _ _).trans le', ⟨⟨rfl, fun w hw => (reads w hw).1,
      action_scope a (fun w hw => (reads w hw).1)⟩, ordered⟩, ?_, ?_, out⟩
    · intro b hb w hw before
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (reads w hw).2 before
      · exact ports b hb w hw before
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le'
      · exact bound b hb
  | add s k ih =>
    let a := Action.add s start
    let dst := truncate (allocate s.width start) s.width_ge
    have reads (w : Wire) (hw : w ∈ a.reads) : Live first start source w.var := by
      apply live_of_all_bits
      intro get bits
      obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
      have xb := (verified get bits).1 x hx
      cases x with
      | constant => simp [UInt32Ref.wiresUsed] at hw
      | wires x =>
        obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hw)
        exact xb ⟨i, hi⟩
    have step : ∀ get, LiveBits first (start + s.width) source get →
        (k dst).Verified get false (fun o => post o get) := by
      intro get bits
      apply (verified get (live_step bits)).2 dst
      refine ⟨?_, by simp⟩
      intro i
      let j : Fin s.width := ⟨i.val, i.isLt.trans_le s.width_ge⟩
      simpa only [dst, truncate, allocate, Fin.getElem_fin, Vector.getElem_ofFn, Wire.IsBit, j] using
        bits (.aux (start + i.val)) (fresh_live (source := source) le j)
    obtain ⟨le', ordered, ports, bound, out⟩ := ih dst (start + s.width) (by omega) step
    refine ⟨(Nat.le_add_right _ _).trans le', ⟨⟨rfl, fun w hw => (reads w hw).1,
      action_scope a (fun w hw => (reads w hw).1)⟩, ordered⟩, ?_, ?_, out⟩
    · intro b hb w hw before
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (reads w hw).2 before
      · exact ports b hb w hw before
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le'
      · exact bound b hb

private def traceEnd (start : Nat) (as : List Action) : Nat := as.foldl (fun n a => n + a.size) start

private theorem traceEnd_append (start : Nat) (as bs : List Action) :
    traceEnd start (as ++ bs) = traceEnd (traceEnd start as) bs := List.foldl_append ..

private theorem Program.traceEnd (p : Program α) (start : Nat) :
    Blake.traceEnd start (p.run start).actions = (p.run start).nextAux := by
  induction p generalizing start with
  | done x => rfl
  | xor x y k ih => exact ih _ _
  | add s k ih => exact ih _ _

private theorem ordered_append {n : Nat} {as bs : List Action}
    (ha : Ordered n as) (hb : Ordered (traceEnd n as) bs) : Ordered n (as ++ bs) := by
  induction as generalizing n with
  | nil => exact hb
  | cons a as ih =>
    obtain ⟨head, tail⟩ := ha
    refine ⟨head, ih tail ?_⟩
    have e : a.limit = n + a.size := congrArg (· + a.size) head.1
    rwa [e]

private theorem words_live {first next n : Nat} {source : List Var} (w : Words n)
    (h : ∀ get, LiveBits first next source get → w.Bits get) :
    ∀ i : Fin n, ∀ v ∈ w[i].wiresUsed, Live first next source v.var := by
  intro i v hv
  apply live_of_all_bits
  intro get bits
  have hw := h get bits i
  cases e : w[i] with
  | constant => rw [e] at hv; simp [UInt32Ref.wiresUsed] at hv
  | wires x =>
    rw [e] at hv hw
    obtain ⟨j, hj, hj'⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hv)
    exact hj' ▸ hw ⟨j, hj⟩

open Zcash.Primitives.Blake2s256

private theorem input_live (input : Vector Wire 512) (start : Nat)
    (before : ∀ i : Fin 512, Before start input[i].var) (get : Lookup)
    (h : LiveBits start start (input.toList.map Wire.var) get) : (inputWords input).Bits get := by
  intro i
  simp only [inputWords, Fin.getElem_fin, Vector.getElem_ofFn, UInt32Ref.IsBitWord]
  intro j
  simp only [Wire.IsBit]
  let k : Fin 512 := ⟨32 * i.val + j.val, by omega⟩
  exact h input[k].var ⟨before k, fun _ => List.mem_map.mpr ⟨input[k], by simp, rfl⟩⟩

private theorem stages_scopes (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (before : ∀ i : Fin 512, Before start input[i].var) (r : Run (Words 16)) (f : Run (Words 8))
    (hr : (roundsProg p input).run start = r) (hf : (feedProg p r.output).run r.nextAux = f) :
    let b := Block.ofRuns r f
    start ≤ b.nextAux ∧ Ordered start (r.actions ++ f.actions) ∧
      SourcePorts (input.toList.map Wire.var) start (r.actions ++ f.actions) ∧
      WitnessPatch.RowsBefore b.nextAux b.rows ∧
      ∀ i : Fin 8, ∀ v ∈ b.output[i].wiresUsed, Before b.nextAux v.var := by
  dsimp only [Block.ofRuns]
  let source := input.toList.map Wire.var
  have constBits {n : Nat} (get : Lookup) (xs : Vector (BitVec 32) n) :
      Words.Bits get (xs.map UInt32Ref.constant) := by
    intro i; simp [UInt32Ref.IsBitWord]
  have verR (get : Lookup) (h : LiveBits start start source get) :
      (roundsProg p input).Verified get false (Words.Bits get) := by
    unfold roundsProg
    exact Program.verified_mono _ get false
      (rounds_verified get false (inputWords input) ((workInitial p).map .constant) 10
        (input_live input start before get h) (constBits get (workInitial p))) fun _ h => h.1
  have runR :=
    Program.run_scopes (roundsProg p input) start start source (Nat.le_refl _) (fun o get => o.Bits get) verR
  rw [hr] at runR
  obtain ⟨leR, ordR, srcR, endR, outR⟩ := runR
  have verF (get : Lookup) (h : LiveBits start r.nextAux source get) :
      (feedProg p r.output).Verified get false (Words.Bits get) := by
    unfold feedProg
    exact Program.verified_mono _ get false
      (feed_verified get false ((Model.initial p).map .constant) r.output
        (constBits get (Model.initial p)) (outR get h)) fun _ h => h.1
  have runF := Program.run_scopes (feedProg p r.output) start r.nextAux source leR (fun o get => o.Bits get) verF
  rw [hf] at runF
  obtain ⟨leF, ordF, srcF, endF, outF⟩ := runF
  have endEq := Program.traceEnd (roundsProg p input) start
  rw [hr] at endEq
  refine ⟨leR.trans leF, ordered_append ordR (endEq.symm ▸ ordF), ?_, ?_, ?_⟩
  · intro a ha w hw b
    exact (List.mem_append.mp ha).elim (fun ha => srcR a ha w hw b) (fun ha => srcF a ha w hw b)
  · have scope {n} {as} (h : Ordered n as) : ∀ a ∈ as, ∀ lc ∈ a.forms, LCBefore a.limit lc := by
      induction as generalizing n with
      | nil => simp
      | cons a as ih =>
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h.1.2.2
        · exact ih h.2 b hb
    apply (WitnessPatch.rowsBefore_append ..).mpr
    exact ⟨render_before [] _ (by simp) (fun a ha lc hl t ht =>
      (scope ordR a ha lc hl t ht).mono ((endR a ha).trans leF)),
      render_before [] _ (by simp) (fun a ha lc hl t ht => (scope ordF a ha lc hl t ht).mono (endF a ha))⟩
  · intro i v hv
    exact (words_live _ outF i v hv).1

private theorem appendAction_overlay (get : Lookup) (start : Nat) (acc : Array Fr) (a : Action)
    (ha : a.start = start + acc.size) :
    WitnessPatch.overlay get start (appendAction get start acc a) = a.fill (WitnessPatch.overlay get start acc) := by
  rw [appendAction, WitnessPatch.overlay_append]
  generalize WitnessPatch.overlay get start acc = initial
  rw [← ha]
  funext v
  cases v with
  | primary j => rfl
  | aux j =>
    by_cases h₁ : j < a.start
    · exact (WitnessPatch.overlay_aux_below _ _ _ h₁).trans (a.fill_old _ (.aux j) h₁).symm
    · by_cases h₂ : j < a.limit
      · rw [WitnessPatch.overlay_aux_inside _ _ _ (by omega) (by simpa [Action.limit] using h₂), Array.getElem_ofFn]
        simp [Action.fill, Action.fillSnapshot, splice, Nat.le_of_not_gt h₁, show j < a.start + a.size from h₂]
      · refine (WitnessPatch.overlay_aux_above _ _ _ ?_).trans (a.fill_outside _ _ (by omega)).symm
        simpa only [Array.size_ofFn] using (Nat.le_of_not_gt h₂ : a.start + a.size ≤ j)

private theorem action_fold (get : Lookup) (start : Nat) (acc : Array Fr) (as : List Action)
    (h : Ordered (start + acc.size) as) :
    let values := as.foldl (appendAction get start) acc
    start + values.size = traceEnd (start + acc.size) as ∧
      WitnessPatch.overlay get start values = fill (WitnessPatch.overlay get start acc) as := by
  induction as generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨head, tail⟩ := h
    have sz : start + (appendAction get start acc a).size = a.limit := by
      simp [appendAction, Action.limit, head.1, Nat.add_assoc]
    obtain ⟨size, overlay⟩ := ih (appendAction get start acc a) (by rwa [sz])
    refine ⟨?_, ?_⟩
    · change _ = traceEnd (start + acc.size + a.size) as
      rw [← head.1, ← Action.limit]
      exact size.trans (congrArg (fun n => traceEnd n as) sz)
    · change WitnessPatch.overlay get start (as.foldl _ (appendAction get start acc a)) = _
      rw [overlay, appendAction_overlay _ _ _ _ head.1]
      cases as <;> rfl

private theorem action_fold_empty (get : Lookup) (start next : Nat) (as : List Action)
    (h : Ordered start as) (endEq : traceEnd start as = next) :
    start + (as.foldl (appendAction get start) #[]).size = next ∧
      WitnessPatch.overlay get start (as.foldl (appendAction get start) #[]) = fill get as := by
  have hc := action_fold get start #[] as (by simpa only [Array.size_empty, Nat.add_zero] using h)
  simp only [Array.size_empty, Nat.add_zero, WitnessPatch.overlay_empty] at hc
  exact ⟨hc.1.trans endEq, hc.2⟩

private theorem stages_values_spec (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (get : Lookup) (r : Run (Words 16)) (f : Run (Words 8))
    (hr : (roundsProg p input).run start = r) (hf : (feedProg p r.output).run r.nextAux = f)
    (order : Ordered start (r.actions ++ f.actions)) :
    let values := (r.actions ++ f.actions).foldl (appendAction get start) #[]
    start + values.size = f.nextAux ∧
      WitnessPatch.overlay get start values = fill get (r.actions ++ f.actions) := by
  have endR := Program.traceEnd (roundsProg p input) start
  have endF := Program.traceEnd (feedProg p r.output) r.nextAux
  rw [hr] at endR
  rw [hf] at endF
  exact action_fold_empty get start f.nextAux _ order (by rw [traceEnd_append, endR, endF])

private theorem stages_values_layout (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (before : ∀ i : Fin 512, Before start input[i].var) (get : Lookup)
    (r : Run (Words 16)) (f : Run (Words 8))
    (hr : (roundsProg p input).run start = r) (hf : (feedProg p r.output).run r.nextAux = f) :
    let b := Block.ofRuns r f
    let values := (r.actions ++ f.actions).foldl (appendAction get start) #[]
    start + values.size = b.nextAux ∧ WitnessPatch.RowsBefore b.nextAux b.rows ∧
      ∀ i : Fin 8, ∀ v ∈ b.output[i].wiresUsed, Before b.nextAux v.var := by
  obtain ⟨_, order, _, rows, output⟩ := stages_scopes p start input before r f hr hf
  exact ⟨(stages_values_spec p start input get r f hr hf order).1, rows, output⟩

private theorem message_agree (x y : Lookup) (input : Vector Wire 512)
    (h : ∀ i : Fin 512, x input[i].var = y input[i].var) : message x input = message y input := by
  have words : (inputWords input).read x = (inputWords input).read y := by
    apply Vector.ext
    intro i hi
    let k : Fin 16 := ⟨i, hi⟩
    change ((inputWords input).read x)[k] = ((inputWords input).read y)[k]
    rw [Words.read_get, Words.read_get]
    simp only [inputWords, Fin.getElem_fin, Vector.getElem_ofFn, UInt32Ref.read]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [readWires_get _ _ ⟨j, hj⟩, readWires_get _ _ ⟨j, hj⟩]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Wire.read]
    let v := input[32 * k.val + j]'(by omega)
    exact congrArg (fun a => readBit a ^^ v.inverted) (h ⟨32 * k.val + j, by omega⟩)
  unfold message
  rw [words]

private theorem stages_values_complete (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (before : ∀ i : Fin 512, Before start input[i].var) (get : Lookup) (hOne : get one = 1)
    (hBits : ∀ i : Fin 512, input[i].IsBit get) (r : Run (Words 16)) (f : Run (Words 8))
    (hr : (roundsProg p input).run start = r) (hf : (feedProg p r.output).run r.nextAux = f) :
    let τ := WitnessPatch.overlay get start ((r.actions ++ f.actions).foldl (appendAction get start) #[])
    let b := Block.ofRuns r f
    GadgetRows.Holds τ b.rows ∧ b.output.Bits τ ∧ b.digest τ = Model.hash p (message get input) := by
  obtain ⟨_, order, ports, _⟩ := stages_scopes p start input before r f hr hf
  have hl (w : Wire) (hw : w ∈ input.toList) : w.IsBit get := by
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hw)
    exact hBits ⟨i, hi⟩
  obtain ⟨_, holds⟩ := stages_complete r.actions f.actions start input.toList get hOne hl order ports
  let values := (r.actions ++ f.actions).foldl (appendAction get start) #[]
  let τ := WitnessPatch.overlay get start values
  have patch : τ = fill get (r.actions ++ f.actions) := (stages_values_spec p start input get r f hr hf order).2
  have rows : GadgetRows.Holds τ (Block.ofRuns r f).rows := by
    rw [patch]
    exact holds
  have agree (i : Fin 512) : τ input[i].var = get input[i].var :=
    WitnessPatch.overlay_before get start values (v := input[i].var) (before i)
  have out := stages_sound p start input τ hOne
    (fun i => by simpa only [Wire.IsBit, agree i] using hBits i) r f hr hf rows
  exact ⟨rows, out.1, out.2.trans (congrArg (Model.hash p) (message_agree τ get input agree))⟩

-- Only the projections of the compiled runs are needed during specialization.
attribute [local irreducible] roundsProg feedProg Program.run

/-- Exact contiguous width and support of the compiled rows and outputs. -/
theorem compileValues_layout (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (before : ∀ i : Fin 512, Before start input[i].var) (get : Lookup) :
    start + (compileValues p start input get).size = (compile p start input).nextAux ∧
      WitnessPatch.RowsBefore (compile p start input).nextAux (compile p start input).rows ∧
      ∀ i : Fin 8, ∀ v ∈ (compile p start input).output[i].wiresUsed,
        Before (compile p start input).nextAux v.var := by
  simp only [compileValues, actions, compile, compileCertified]
  exact stages_values_layout p start input before get ((roundsProg p input).run start)
    ((feedProg p ((roundsProg p input).run start).output).run ((roundsProg p input).run start).nextAux)
    (Eq.refl _) (Eq.refl _)

/-- Produce every literal row, including the two separate MultiEq emission
    scopes, with the semantic digest determined by the unchanged input words. -/
theorem compileValues_complete (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (before : ∀ i : Fin 512, Before start input[i].var) (get : Lookup) (hOne : get one = 1)
    (hBits : ∀ i : Fin 512, input[i].IsBit get) :
    let τ := WitnessPatch.overlay get start (compileValues p start input get)
    let b := compile p start input
    GadgetRows.Holds τ b.rows ∧ b.output.Bits τ ∧ b.digest τ = Model.hash p (message get input) := by
  simp only [compileValues, actions, compile, compileCertified]
  exact stages_values_complete p start input before get hOne hBits ((roundsProg p input).run start)
    ((feedProg p ((roundsProg p input).run start).output).run ((roundsProg p input).run start).nextAux)
    (Eq.refl _) (Eq.refl _)

end Zcash.Pools.Sapling.Circuit.Blake
