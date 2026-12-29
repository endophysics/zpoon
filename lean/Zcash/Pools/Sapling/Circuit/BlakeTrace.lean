module

public import Zcash.Pools.Sapling.Circuit.BlakeWord

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS

inductive Action where
  | xor (x y : Vector Wire 32) (start : Nat)
  | add (s : Sum) (start : Nat)

def Action.lanes : Action → List Lane
  | .xor .. => []
  | .add s start => [s.lane (allocate s.width start)]

def Action.rows : Action → List Constraint
  | .xor x y start => xorRows x y start
  | .add s start => List.ofFn fun i : Fin s.width => booleanRow (.aux (start + i.val))

/-- Straight-line word operations with the same allocation elisions as
    Bellman's `Boolean::xor` and `UInt32::addmany`. Rotations need no row. -/
inductive Program (α : Type) where
  | done (a : α)
  | xor (x y : Vector Wire 32) (k : UInt32Ref → Program α)
  | add (s : Sum) (k : UInt32Ref → Program α)

def Program.bind (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .done a => f a
  | .xor x y k => .xor x y fun w => (k w).bind f
  | .add s k => .add s fun w => (k w).bind f

instance : Monad Program where
  pure := .done
  bind := Program.bind

def xor (x y : UInt32Ref) : Program UInt32Ref :=
  match x, y with
  | .constant x, .constant y => pure (.constant (x ^^^ y))
  | .wires x, .constant y => pure (xorConstant x y)
  | .constant x, .wires y => pure (xorConstant y x)
  | .wires x, .wires y => .xor x y .done

def add2 (x y : UInt32Ref) : Program UInt32Ref :=
  match x, y with
  | .constant x, .constant y => pure (.constant (x + y))
  | x, y => .add (.two x y) .done

def add3 (x y z : UInt32Ref) : Program UInt32Ref :=
  match x, y, z with
  | .constant x, .constant y, .constant z => pure (.constant (x + y + z))
  | x, y, z => .add (.three x y z) .done

structure Run (α : Type) where
  output : α
  nextAux : Nat
  actions : List Action

/-- Absolute auxiliary indices; the first bit allocated uses `start`. -/
def Program.run (p : Program α) (start : Nat) : Run α :=
  match p with
  | .done a => ⟨a, start, []⟩
  | .xor x y k =>
    let r := (k (.wires (xorWires x y start))).run (start + 32)
    { r with actions := .xor x y start :: r.actions }
  | .add s k =>
    let r := (k (truncate (allocate s.width start) s.width_ge)).run (start + s.width)
    { r with actions := .add s start :: r.actions }

/-- The non-strict pass establishes Boolean validity independently of any
    packed equalities; the strict pass establishes the word semantics. -/
def WordResult (get : Lookup) (strict : Bool) (expected : BitVec 32) (w : UInt32Ref) : Prop :=
  w.IsBitWord get ∧ (strict = true → w.read get = expected)

def Program.Verified (get : Lookup) (strict : Bool) (p : Program α) (post : α → Prop) : Prop :=
  match p with
  | .done a => post a
  | .xor x y k =>
      (UInt32Ref.wires x).IsBitWord get ∧ (UInt32Ref.wires y).IsBitWord get ∧
        ∀ w, WordResult get strict (readWires get x ^^^ readWires get y) w → (k w).Verified get strict post
  | .add s k =>
      (∀ w ∈ s.words, w.IsBitWord get) ∧
        ∀ w, WordResult get strict (s.modular get) w → (k w).Verified get strict post

theorem Program.verified_bind (p : Program α) (f : α → Program β) (get : Lookup) (strict : Bool)
    (post : β → Prop) (h : p.Verified get strict (fun a => (f a).Verified get strict post)) :
    (p.bind f).Verified get strict post := by
  induction p with
  | done a => exact h
  | xor x y k ih =>
    exact ⟨h.1, h.2.1, fun w hw => ih w (h.2.2 w hw)⟩
  | add s k ih => exact ⟨h.1, fun w hw => ih w (h.2 w hw)⟩

theorem Program.verified_mono (p : Program α) (get : Lookup) (strict : Bool)
    {post post' : α → Prop} (h : p.Verified get strict post) (f : ∀ a, post a → post' a) :
    p.Verified get strict post' := by
  induction p with
  | done a => exact f a h
  | xor x y k ih => exact ⟨h.1, h.2.1, fun w hw => ih w (h.2.2 w hw)⟩
  | add s k ih => exact ⟨h.1, fun w hw => ih w (h.2 w hw)⟩

theorem xor_verified (get : Lookup) (strict : Bool) (x y : UInt32Ref)
    (hx : x.IsBitWord get) (hy : y.IsBitWord get) :
    (xor x y).Verified get strict (WordResult get strict (x.read get ^^^ y.read get)) := by
  cases x <;> cases y
  · exact ⟨True.intro, fun _ => rfl⟩
  · exact ⟨xorConstant_bits get _ _ hy, fun _ => (xorConstant_read get _ _).trans (BitVec.xor_comm _ _)⟩
  · exact ⟨xorConstant_bits get _ _ hx, fun _ => xorConstant_read get _ _⟩
  · exact ⟨hx, hy, fun _ h => h⟩

theorem add2_verified (get : Lookup) (strict : Bool) (x y : UInt32Ref)
    (hx : x.IsBitWord get) (hy : y.IsBitWord get) :
    (add2 x y).Verified get strict (WordResult get strict (x.read get + y.read get)) := by
  have addStep : (Program.add (.two x y) Program.done).Verified get strict
      (WordResult get strict (x.read get + y.read get)) := by
    change (∀ z ∈ (Sum.two x y).words, z.IsBitWord get) ∧ _
    simp [Sum.words, hx, hy, Sum.modular_two, Program.Verified]
  cases x <;> cases y <;> first | exact addStep | exact ⟨True.intro, fun _ => rfl⟩

theorem add3_verified (get : Lookup) (strict : Bool) (x y z : UInt32Ref)
    (hx : x.IsBitWord get) (hy : y.IsBitWord get) (hz : z.IsBitWord get) :
    (add3 x y z).Verified get strict (WordResult get strict (x.read get + y.read get + z.read get)) := by
  have addStep : (Program.add (.three x y z) Program.done).Verified get strict
      (WordResult get strict (x.read get + y.read get + z.read get)) := by
    change (∀ w ∈ (Sum.three x y z).words, w.IsBitWord get) ∧ _
    simp [Sum.words, hx, hy, hz, Sum.modular_three, Program.Verified]
  cases x <;> cases y <;> cases z <;> first | exact addStep | exact ⟨True.intro, fun _ => rfl⟩

/-- Verify a compiled program against actual interpreted rows. The packed
    equalities can be passed in only after their bounds have been proved. -/
theorem Program.run_verified (p : Program α) (start : Nat) (get : Lookup) (strict : Bool)
    (hOne : get one = 1) (post : α → Prop) (verified : p.Verified get strict post)
    (rows : ∀ a ∈ (p.run start).actions, ∀ row ∈ a.rows, row.Holds get)
    (eqs : strict = true → ∀ a ∈ (p.run start).actions, ∀ e ∈ a.lanes, e.Equal get) :
    post (p.run start).output ∧
      ∀ a ∈ (p.run start).actions, ∀ e ∈ a.lanes, e.Bounded get := by
  induction p generalizing start with
  | done x => exact ⟨verified, by simp [run]⟩
  | xor x y k ih =>
    let a := Action.xor x y start
    let dst := UInt32Ref.wires (xorWires x y start)
    have r := xorWires_correct get x y start verified.1 verified.2.1 (rows a (by simp [run, a]))
    have tail := ih dst (start + 32) (verified.2.2 dst ⟨r.1, fun _ => r.2⟩)
      (fun a ha => rows a (List.mem_cons_of_mem _ ha))
      (fun h a ha => eqs h a (List.mem_cons_of_mem _ ha))
    refine ⟨tail.1, ?_⟩
    intro b hb e he
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [Action.lanes] at he
    · exact tail.2 b hb e he
  | add s k ih =>
    let a := Action.add s start
    let w := allocate s.width start
    let dst := truncate w s.width_ge
    have hb (i : Fin s.width) : w[i].IsBit get :=
      (booleanRow_iff get hOne w[i]).mp <|
        rows a (by simp [run, a]) _ (List.mem_ofFn.mpr ⟨i, by simp [w, allocate]⟩)
    have hd : dst.IsBitWord get := by
      intro i
      simpa only [dst, truncate, Fin.getElem_fin, Vector.getElem_ofFn] using
        hb ⟨i.val, i.isLt.trans_le s.width_ge⟩
    have val : strict = true → dst.read get = s.modular get := fun h =>
      s.read_truncate get w <| (s.lane_iff get hOne w verified.1 hb).mp <|
        eqs h a (by simp [run, a]) _ (by simp [Action.lanes, a, w])
    have tail := ih dst (start + s.width) (verified.2 dst ⟨hd, val⟩)
      (fun a ha => rows a (List.mem_cons_of_mem _ ha))
      (fun h a ha => eqs h a (List.mem_cons_of_mem _ ha))
    refine ⟨tail.1, ?_⟩
    intro b h e he
    rcases List.mem_cons.mp h with rfl | h
    · have h : e = s.lane w := List.mem_singleton.mp he
      rw [h]
      exact s.bounded get hOne w verified.1 hb
    · exact tail.2 b h e he

/-- Bellman's exact emission order. `addmany` allocates and constrains all its
    carry/result bits before `enforce_equal`, which may flush the previous group.
    `Drop` flushes the trailing group, before the final feed-forward XORs. -/
def render (pending : List Lane) : List Action → List Constraint
  | [] => if pending.isEmpty then [] else [packedRow pending]
  | a :: as =>
    let next := pending ++ a.lanes
    a.rows ++ if width next < 254 then render next as
      else packedRow pending :: render a.lanes as

theorem render_row_mem (pending : List Lane) (actions : List Action)
    (a : Action) (ha : a ∈ actions) (row : Constraint) (hr : row ∈ a.rows) :
    row ∈ render pending actions := by
  induction actions generalizing pending with
  | nil => simp at ha
  | cons b bs ih =>
    rw [render]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_append_left _ hr
    · apply List.mem_append_right
      split
      · exact ih _ ha
      · exact List.mem_cons_of_mem _ (ih _ ha)

private theorem Action.lanes_cap (a : Action) : width a.lanes < 254 := by
  cases a with
  | xor => simp [Action.lanes, width]
  | add s _ => cases s <;> simp [Action.lanes, width, Sum.lane, Sum.width]

theorem render_equal (get : Lookup) (hOne : get one = 1) (pending : List Lane)
    (actions : List Action) (cap : width pending < 254)
    (bounded : ∀ e ∈ pending, e.Bounded get)
    (bounds : ∀ a ∈ actions, ∀ e ∈ a.lanes, e.Bounded get)
    (holds : ∀ r ∈ render pending actions, r.Holds get) :
    (∀ e ∈ pending, e.Equal get) ∧ (∀ a ∈ actions, ∀ e ∈ a.lanes, e.Equal get) := by
  induction actions generalizing pending with
  | nil =>
    refine ⟨?_, by simp⟩
    cases pending with
    | nil => simp
    | cons hd tl =>
      exact (packedRow_iff get hOne _ cap bounded).mp (holds _ (by simp [render]))
  | cons a as ih =>
    let next := pending ++ a.lanes
    have act := bounds a (by simp)
    have rest (b : Action) (hb : b ∈ as) := bounds b (List.mem_cons_of_mem _ hb)
    have h : ∀ r ∈ (if width next < 254 then render next as
        else packedRow pending :: render a.lanes as), r.Holds get :=
      fun r hr => holds r (List.mem_append_right _ hr)
    have splitResult (p : ∀ e ∈ pending, e.Equal get)
        (head : ∀ e ∈ a.lanes, e.Equal get) (tail : ∀ b ∈ as, ∀ e ∈ b.lanes, e.Equal get) :
        (∀ e ∈ pending, e.Equal get) ∧ (∀ b ∈ a :: as, ∀ e ∈ b.lanes, e.Equal get) := by
      refine ⟨p, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact head
      · exact tail _ hb
    by_cases ok : width next < 254
    · simp only [ok, ite_true] at h
      have bn (e : Lane) (he : e ∈ next) := (List.mem_append.mp he).elim (bounded e) (act e)
      obtain ⟨hn, ht⟩ := ih next ok bn rest h
      exact splitResult (fun e he => hn e (List.mem_append_left _ he))
        (fun e he => hn e (List.mem_append_right _ he)) ht
    · simp only [ok, ite_false] at h
      have hp := (packedRow_iff get hOne _ cap bounded).mp (h _ (by simp))
      obtain ⟨hn, ht⟩ := ih a.lanes a.lanes_cap act rest
        (fun r hr => h r (List.mem_cons_of_mem _ hr))
      exact splitResult hp hn ht

/-- Boolean carry bits and XOR constraints are checked before using MultiEq
    to derive each modular addition, so no sum equality is assumed in the bounds. -/
theorem Program.run_rendered (p : Program α) (start : Nat) (get : Lookup)
    (hOne : get one = 1) (post0 post1 : α → Prop)
    (v0 : p.Verified get false post0) (v1 : p.Verified get true post1)
    (holds : ∀ r ∈ render [] (p.run start).actions, r.Holds get) :
    post1 (p.run start).output := by
  have hr (a : Action) (ha : a ∈ (p.run start).actions) (r : Constraint) (h : r ∈ a.rows) :=
    holds _ (render_row_mem [] _ a ha r h)
  have ranges := (p.run_verified start get false hOne post0 v0 hr (by simp)).2
  have sums := (render_equal get hOne [] _ (by decide) (by simp) ranges holds).2
  exact (p.run_verified start get true hOne post1 v1 hr (fun _ => sums)).1

end Zcash.Pools.Sapling.Circuit.Blake
