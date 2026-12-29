module

public import Zcash.Pools.Sapling.Circuit.Blake

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS

/-- Read-only primary or already allocated auxiliary location. -/
def Before (n : Nat) : Var → Prop
  | .primary _ => True
  | .aux j => j < n

instance (n : Nat) (v : Var) : Decidable (Before n v) := by
  cases v
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (_ < _))

theorem Before.mono {a b : Nat} {v : Var} (h : Before a v) (ab : a ≤ b) : Before b v := by
  cases v
  · trivial
  · exact h.trans_le ab

def AgreeBefore (n : Nat) (old new : Lookup) : Prop := ∀ v, Before n v → new v = old v

def UInt32Ref.wiresUsed : UInt32Ref → List Wire
  | .constant _ => []
  | .wires w => w.toList

private theorem word_bit_iff (get : Lookup) (x : UInt32Ref) :
    x.IsBitWord get ↔ ∀ w ∈ x.wiresUsed, w.IsBit get := by
  cases x with
  | constant => simp [UInt32Ref.wiresUsed, UInt32Ref.IsBitWord]
  | wires w =>
    change (∀ i : Fin 32, w[i].IsBit get) ↔ _
    simp only [UInt32Ref.wiresUsed, Vector.mem_toList_iff, Vector.mem_iff_getElem, forall_exists_index,
      Fin.getElem_fin]
    constructor
    · intro h wire k hk e
      rw [← e]
      exact h ⟨k, hk⟩
    · intro h i
      exact h _ i.val i.isLt rfl

private theorem read_word_ext (get get' : Lookup) (x : UInt32Ref)
    (h : ∀ w ∈ x.wiresUsed, get' w.var = get w.var) : x.read get' = x.read get := by
  cases x with
  | constant => rfl
  | wires w =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (readWires get' w).getLsbD i = (readWires get w).getLsbD i
    rw [readWires_get _ _ ⟨i, hi⟩, readWires_get _ _ ⟨i, hi⟩]
    simp only [Wire.read, Fin.getElem_fin]
    rw [h w[i] (by simp [UInt32Ref.wiresUsed, Vector.getElem_mem])]

def Action.start : Action → Nat
  | .xor _ _ n | .add _ n => n

def Action.size : Action → Nat
  | .xor .. => 32
  | .add s _ => s.width

def Action.limit (a : Action) : Nat := a.start + a.size

def Action.reads : Action → List Wire
  | .xor x y _ => x.toList ++ y.toList
  | .add s _ => s.words.flatMap UInt32Ref.wiresUsed

def Action.forms (a : Action) : List LC :=
  (a.rows.flatMap fun r => [r.a, r.b, r.c]) ++ (a.lanes.flatMap fun e => [e.left, e.right])

/-- Pure structural conditions. An operation reads earlier bits, reserves its
    contiguous result interval, and its rows only mention locations in scope. -/
def Action.InOrder (a : Action) (start : Nat) : Prop :=
  a.start = start ∧ (∀ w ∈ a.reads, Before start w.var) ∧
    ∀ lc ∈ a.forms, ∀ t ∈ lc, Before a.limit t.var

def Action.checkOrder (a : Action) (start : Nat) : Bool :=
  (a.start == start) && (a.reads.all fun w => decide (Before start w.var)) &&
    (a.forms.all fun lc => lc.all fun t => decide (Before a.limit t.var))

@[simp] theorem Action.checkOrder_iff (a : Action) (start : Nat) :
    checkOrder a start = true ↔ a.InOrder start := by simp [checkOrder, InOrder, and_assoc]

def Ordered (start : Nat) : List Action → Prop
  | [] => True
  | a :: as => a.InOrder start ∧ Ordered a.limit as

def checkOrder (start : Nat) : List Action → Bool
  | [] => true
  | a :: as => a.checkOrder start && checkOrder a.limit as

@[simp] theorem checkOrder_iff (start : Nat) (as : List Action) :
    checkOrder start as = true ↔ Ordered start as := by
  induction as generalizing start <;> simp [checkOrder, Ordered, *]

def InitialBits (get : Lookup) (start : Nat) (as : List Action) : Prop :=
  ∀ a ∈ as, ∀ w ∈ a.reads, Before start w.var → w.IsBit get

def Action.Satisfied (a : Action) (get : Lookup) : Prop :=
  (∀ row ∈ a.rows, row.Holds get) ∧ (∀ e ∈ a.lanes, e.Equal get)

private theorem eval_agree (get get' : Lookup) (l : LC) (n : Nat)
    (h : AgreeBefore n get get') (b : ∀ t ∈ l, Before n t.var) : l.eval get' = l.eval get := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [LC.eval_cons]
    rw [h t.var (b _ (by simp)), ih (fun s hs => b s (List.mem_cons_of_mem _ hs))]

private theorem Action.sat_agree (a : Action) (get get' : Lookup)
    (scope : ∀ lc ∈ a.forms, ∀ t ∈ lc, Before a.limit t.var)
    (same : AgreeBefore a.limit get get') (h : a.Satisfied get) : a.Satisfied get' := by
  have preserves (lc : LC) (hm : lc ∈ a.forms) := eval_agree get get' lc a.limit same (scope lc hm)
  constructor
  · intro r hr
    have mem (l : LC) (hl : l ∈ [r.a, r.b, r.c]) : l ∈ a.forms :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)
    unfold Constraint.Holds
    rw [preserves _ (mem _ (by simp)), preserves _ (mem _ (by simp)), preserves _ (mem _ (by simp))]
    exact h.1 r hr
  · intro e he
    have mem (l : LC) (hl : l ∈ [e.left, e.right]) : l ∈ a.forms :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hl⟩)
    unfold Lane.Equal
    rw [preserves _ (mem _ (by simp)), preserves _ (mem _ (by simp))]
    exact h.2 e he

def splice (get : Lookup) (start len : Nat) (digits : Nat → Bool) : Lookup
  | .primary i => get (.primary i)
  | .aux i => if start ≤ i ∧ i < start + len then bit (digits (i - start)) else get (.aux i)

private theorem splice_before (get : Lookup) (start len : Nat) (digits : Nat → Bool) :
    AgreeBefore start get (splice get start len digits) := by
  intro v hv
  cases v with
  | primary => rfl
  | aux i =>
    have h : ¬ (start ≤ i ∧ i < start + len) := fun hs => Nat.not_lt_of_ge hs.1 hv
    simp [splice, h]

private theorem splice_at (get : Lookup) (start n : Nat) (digits : Nat → Bool) (i : Nat) (hi : i < n) :
    splice get start n digits (.aux (start + i)) = bit (digits i) := by
  simp [splice, hi]

def Action.digits (a : Action) (get : Lookup) : BitVec a.size :=
  match a with
  | .xor x y _ => fromBits fun i : Fin 32 => readBit (get x[i].var) ^^ readBit (get y[i].var)
  | .add s _ => BitVec.ofNat s.width (s.value get)

structure Filled where
  get : Lookup
  nextAux : Nat

/-- Construct the literal carries and allocated XOR outputs, without replacing
    any input word or choosing a digest in advance. The snapshot computes the
    packed value once; its lookup only tests one bit. -/
def Action.fillSnapshot (a : Action) (get : Lookup) : Filled :=
  let value := (a.digits get).toNat
  ⟨splice get a.start a.size (fun i => value.testBit i), a.limit⟩

def Action.fill (a : Action) (get : Lookup) : Lookup := (a.fillSnapshot get).get

private theorem Action.fill_at (a : Action) (get : Lookup) (i : Nat) (hi : i < a.size) :
    a.fill get (.aux (a.start + i)) = bit ((a.digits get).getLsbD i) :=
  splice_at get a.start a.size (fun j => (a.digits get).toNat.testBit j) i hi

theorem Action.fill_old (a : Action) (get : Lookup) : AgreeBefore a.start get (a.fill get) :=
  splice_before _ _ _ _

theorem Action.fill_outside (a : Action) (get : Lookup) (i : Nat) (hi : a.limit ≤ i) :
    a.fill get (.aux i) = get (.aux i) := by
  have h : ¬ (a.start ≤ i ∧ i < a.start + a.size) := fun hs => Nat.not_lt_of_ge hi hs.2
  simp [Action.fill, Action.fillSnapshot, splice, h]

private theorem Action.fill_new (a : Action) (get : Lookup) (w : Wire)
    (hlo : ¬ Before a.start w.var) (hhi : Before a.limit w.var) : w.IsBit (a.fill get) := by
  obtain ⟨v, neg⟩ := w
  cases v with
  | primary => exact False.elim (hlo trivial)
  | aux i =>
    have h : a.start ≤ i ∧ i < a.start + a.size := ⟨Nat.le_of_not_gt hlo, hhi⟩
    simp [Wire.IsBit, fill, fillSnapshot, splice, h]

private theorem Action.fill_sat (a : Action) (get : Lookup) (hOne : get one = 1)
    (earlier : ∀ w ∈ a.reads, Before a.start w.var) (bits : ∀ w ∈ a.reads, w.IsBit get) :
    a.Satisfied (a.fill get) := by
  have stay (w : Wire) (h : w ∈ a.reads) := a.fill_old get w.var (earlier w h)
  have after (w : Wire) (h : w ∈ a.reads) : w.IsBit (a.fill get) := by
    simpa only [Wire.IsBit, stay w h] using bits w h
  have one' : a.fill get one = 1 := (a.fill_old get one trivial).trans hOne
  cases a with
  | xor x y start =>
    have hx (i : Fin 32) : x[i] ∈ (Action.xor x y start).reads := by
      simp [Action.reads, Vector.getElem_mem]
    have hy (i : Fin 32) : y[i] ∈ (Action.xor x y start).reads := by
      simp [Action.reads, Vector.getElem_mem]
    constructor
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      apply (xorWireRow_iff _ _ _ _ (after x[i] (hx i)) (after y[i] (hy i))).mpr
      rw [stay x[i] (hx i), stay y[i] (hy i)]
      have e := Action.fill_at (.xor x y start) get i.val i.isLt
      let f (j : Fin 32) := readBit (get x[j].var) ^^ readBit (get y[j].var)
      change (Action.xor x y start).fill get (.aux (start + i.val)) = bit ((fromBits f).getLsbD i.val) at e
      rw [fromBits_get f i] at e
      exact e
    · simp [Action.lanes]
  | add s start =>
    let op := Action.add s start
    let w := allocate s.width start
    have filled (i : Fin s.width) :
        op.fill get (.aux (start + i.val)) = bit ((BitVec.ofNat s.width (s.value get)).getLsbD i.val) :=
      Action.fill_at op get i.val i.isLt
    have resultBits (i : Fin s.width) : w[i].IsBit (op.fill get) := by
      simp only [w, allocate, Fin.getElem_fin, Vector.getElem_ofFn, Wire.IsBit]
      rw [filled i, readBit_bit]
    have value : s.value (op.fill get) = s.value get := by
      unfold Sum.value
      congr 1
      apply List.map_congr_left
      intro x hx
      exact congrArg BitVec.toNat (read_word_ext _ _ x (fun w hw =>
        stay w (List.mem_flatMap.mpr ⟨x, hx, hw⟩)))
    have inputBits (x : UInt32Ref) (hx : x ∈ s.words) : x.IsBitWord (op.fill get) :=
      (word_bit_iff _ x).mpr fun w hw => after w (List.mem_flatMap.mpr ⟨x, hx, hw⟩)
    constructor
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simpa only [w, allocate, Fin.getElem_fin, Vector.getElem_ofFn] using
        (booleanRow_iff _ one' (w[i])).mpr (resultBits i)
    · intro e he
      rcases List.mem_singleton.mp he with rfl
      apply (s.lane_iff _ one' _ inputBits resultBits).mpr
      have enc : readWires (op.fill get) w = BitVec.ofNat s.width (s.value get) := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [readWires_get _ _ ⟨i, hi⟩]
        simp only [w, allocate, Fin.getElem_fin, Vector.getElem_ofFn, Wire.read]
        rw [filled ⟨i, hi⟩, readBit_bit, Bool.xor_false]
      rw [enc, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.value_lt get)]

def fillSnapshot (get : Lookup) (start : Nat) (actions : List Action) : Filled :=
  actions.foldl (fun snapshot a => a.fillSnapshot snapshot.get) ⟨get, start⟩

/-- The mathematical witness map. Executable consumers reading it repeatedly
    should retain a `fillSnapshot` rather than rebuilding the map per lookup. -/
def fill (get : Lookup) (actions : List Action) : Lookup := (fillSnapshot get 0 actions).get

theorem fillSnapshot_get (get : Lookup) (start : Nat) (as : List Action) :
    (fillSnapshot get start as).get = fill get as := by
  cases as <;> rfl

private theorem fill_cons (get : Lookup) (a : Action) (as : List Action) :
    fill get (a :: as) = fill (a.fill get) as := by
  cases as <;> rfl

/-- Fill every fresh action in order; seed bits only at the external ports.
    Other field values of the prior circuit assignment can be arbitrary. -/
theorem fill_satisfies (get : Lookup) (start : Nat) (actions : List Action)
    (hOne : get one = 1) (order : Ordered start actions) (inputs : InitialBits get start actions) :
    AgreeBefore start get (fill get actions) ∧ ∀ a ∈ actions, a.Satisfied (fill get actions) := by
  induction actions generalizing start get with
  | nil => exact ⟨fun _ _ => rfl, by simp⟩
  | cons a as ih =>
    rw [fill_cons]
    obtain ⟨⟨he, hread, hterms⟩, htail⟩ := order
    subst start
    have ho := a.fill_old get one trivial
    have supplied (w : Wire) (hw : w ∈ a.reads) := inputs a (by simp) w hw (hread w hw)
    have head := a.fill_sat get hOne hread supplied
    have seed : InitialBits (a.fill get) a.limit as := by
      intro b hb w hw hBefore
      by_cases prev : Before a.start w.var
      · simpa only [Wire.IsBit, a.fill_old get _ prev] using inputs b (List.mem_cons_of_mem _ hb) w hw prev
      · exact a.fill_new get w prev hBefore
    obtain ⟨preserve, sat⟩ := ih (a.fill get) a.limit (ho.trans hOne) htail seed
    refine ⟨fun v hv => (preserve v (hv.mono (Nat.le_add_right _ _))).trans (a.fill_old get v hv), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Action.sat_agree b _ _ hterms preserve head
    · exact sat b hb

theorem render_satisfied (get : Lookup) (hOne : get one = 1) (pending : List Lane) (as : List Action)
    (eqs : ∀ e ∈ pending, e.Equal get) (sat : ∀ a ∈ as, a.Satisfied get) :
    ∀ r ∈ render pending as, r.Holds get := by
  induction as generalizing pending with
  | nil =>
    intro r hr
    rw [render] at hr
    split at hr
    · simp at hr
    · rcases List.mem_singleton.mp hr with rfl
      exact packedRow_of_equal get hOne pending eqs
  | cons a as ih =>
    intro r hr
    have head := sat a (by simp)
    have tail (b : Action) (hb : b ∈ as) := sat b (List.mem_cons_of_mem _ hb)
    rw [render] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact head.1 r hr
    · split at hr
      · exact ih _ (fun e he => (List.mem_append.mp he).elim (eqs e) (head.2 e)) tail _ hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact packedRow_of_equal get hOne _ eqs
        · exact ih _ head.2 tail _ hr

/-- The two execution scopes are separate because MultiEq flushes at the end
    of mixing, not after the final output XORs. -/
def actions (p : Zcash.Primitives.Blake2s256.Personalization) (start : Nat)
    (input : Vector Wire 512) : List Action :=
  let r := (roundsProg p input).run start
  let f := (feedProg p r.output).run r.nextAux
  r.actions ++ f.actions

/-- Only external wire identities are inputs, regardless of polarity. -/
def SourcePorts (source : List Var) (start : Nat) (as : List Action) : Prop :=
  ∀ a ∈ as, ∀ w ∈ a.reads, Before start w.var → w.var ∈ source

def checkPorts (source : List Var) (start : Nat) (as : List Action) : Bool :=
  as.all fun a => a.reads.all fun w => !decide (Before start w.var) || source.contains w.var

@[simp] theorem checkPorts_iff (source : List Var) (start : Nat) (as : List Action) :
    checkPorts source start as = true ↔ SourcePorts source start as := by
  simp [checkPorts, SourcePorts, or_iff_not_imp_left]

theorem stages_complete (ra fa : List Action) (start : Nat) (source : List Wire) (get : Lookup)
    (hOne : get one = 1) (hBits : ∀ w ∈ source, w.IsBit get)
    (order : Ordered start (ra ++ fa))
    (ports : SourcePorts (source.map Wire.var) start (ra ++ fa)) :
    let witness := fill get (ra ++ fa)
    AgreeBefore start get witness ∧ ∀ row ∈ render [] ra ++ render [] fa, row.Holds witness := by
  let witness := fill get (ra ++ fa)
  have inheritBits : InitialBits get start (ra ++ fa) := by
    intro a ha w hw h
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp (ports a ha w hw h)
    simpa only [Wire.IsBit, eq] using hBits v hv
  obtain ⟨preserve, sat⟩ := fill_satisfies get start (ra ++ fa) hOne order inheritBits
  have one' : witness one = 1 := (preserve one trivial).trans hOne
  refine ⟨preserve, ?_⟩
  intro row hr
  rcases List.mem_append.mp hr with hr | hr
  · exact render_satisfied witness one' [] ra (by simp)
      (fun a ha => sat a (List.mem_append_left _ ha)) row hr
  · exact render_satisfied witness one' [] fa (by simp)
      (fun a ha => sat a (List.mem_append_right _ ha)) row hr

/-- Useful witness domain: Boolean values at the original 512 input wires
    and a contiguous allocation schedule whose only earlier dependencies are
    those wires. The two shape conditions are independent of any assignment;
    `checkOrder` and `checkPorts` check the concrete captured layouts. -/
theorem compile_complete_rows (p : Zcash.Primitives.Blake2s256.Personalization)
    (start : Nat) (input : Vector Wire 512) (get : Lookup) (hOne : get one = 1)
    (hBits : ∀ w ∈ input.toList, w.IsBit get)
    (ra fa : List Action) (order : Ordered start (ra ++ fa))
    (ports : SourcePorts (input.toList.map Wire.var) start (ra ++ fa))
    (layout : (compile p start input).rows = render [] ra ++ render [] fa) :
    let witness := fill get (ra ++ fa)
    AgreeBefore start get witness ∧ ∀ r ∈ (compile p start input).rows, r.Holds witness := by
  rw [layout]
  exact stages_complete ra fa start input.toList get hOne hBits order ports

end Zcash.Pools.Sapling.Circuit.Blake
