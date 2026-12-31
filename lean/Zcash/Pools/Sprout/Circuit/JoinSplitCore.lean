module

public import Zcash.Pools.Sprout.Circuit.JoinSplitBalance
public import Zcash.Pools.Sprout.Circuit.JoinSplitHeader
public import Zcash.Pools.Sprout.Circuit.JoinSplitOldSpec
public import Zcash.Pools.Sprout.Circuit.JoinSplitNewSpec

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

def layoutHeader (l : Layout) : Header := ⟨l.vpubOld, l.vpubNew, l.anchor, l.hSig, l.phi⟩

structure LayoutBounds (s : Build) (l : Layout) : Prop where
  header : HeaderBounds s (layoutHeader l)
  old : ∀ i, OldBounds s (l.old.get i)
  new : ∀ i, NewBounds s (l.new.get i)

structure LayoutMeaning (l : Layout) (get : Lookup) : Prop where
  header : HeaderValid (layoutHeader l) get
  old : ∀ i, OldSemantics i l.hSig l.anchor (l.old.get i) get
  new : ∀ i, NewMeaning i l.phi l.hSig (l.new.get i) get
  bound : valueSum get l.vpubOld (l.old.get 0).value (l.old.get 1).value < 2 ^ 64
  conserved : valueSum get l.vpubOld (l.old.get 0).value (l.old.get 1).value =
    valueSum get l.vpubNew (l.new.get 0).value (l.new.get 1).value

structure LayoutProduced (source : Source) (l : Layout) (get : Lookup) : Prop where
  header : HeaderRealizes source (layoutHeader l) get
  old : ∀ i, OldRealizes source i (l.old.get i) get
  new : ∀ i, NewRealizes source i (l.new.get i) get

def SourceHolds (source : Source) : Prop :=
  match source with
  | none => False
  | some (p, w) => Holds p w

private theorem left_amount {p : PublicInputs} {w : Witness} {h : Header} {x y : OldPorts} {get : Lookup}
    (header : HeaderRealizes (some (p, w)) h get)
    (hx : OldRealizes (some (p, w)) 0 x get) (hy : OldRealizes (some (p, w)) 1 y get) :
    valueSum get h.vpubOld x.value y.value = p.vpubOld.toNat + w.oldValue := by
  have left : readAmount get x.value = (w.old 0).note.value := congrArg (fun o : OldNote => o.note.value) hx.1
  have right : readAmount get y.value = (w.old 1).note.value := congrArg (fun o : OldNote => o.note.value) hy.1
  have pub : readAmount get h.vpubOld = p.vpubOld := header.vpubOld
  simp only [valueSum, Witness.oldValue, left, right, pub]

private theorem right_amount {p : PublicInputs} {w : Witness} {h : Header} {x y : NewPorts} {get : Lookup}
    (header : HeaderRealizes (some (p, w)) h get)
    (hx : NewRealizes (some (p, w)) 0 x get) (hy : NewRealizes (some (p, w)) 1 y get) :
    valueSum get h.vpubNew x.value y.value = p.vpubNew.toNat + w.newValue := by
  have left : readAmount get x.value = (w.new 0).value := congrArg Note.value hx.1
  have right : readAmount get y.value = (w.new 1).value := congrArg Note.value hy.1
  have pub : readAmount get h.vpubNew = p.vpubNew := header.vpubNew
  simp only [valueSum, Witness.newValue, left, right, pub]

private theorem oldContext {s : Build} {slot : Slot} {h : Header} {ports : OldPorts}
    (hb : HeaderBounds s h) (ob : OldBounds s ports) :
    Program.Stable s (OldSemantics slot h.hSig h.anchor ports) :=
  fun _ _ he hg => hg.agrees he ob hb.hSig hb.anchor

private theorem newContext {s : Build} {slot : Slot} {h : Header} {ports : NewPorts}
    (hb : HeaderBounds s h) (nb : NewBounds s ports) :
    Program.Stable s (NewMeaning slot h.phi h.hSig ports) :=
  fun _ _ he hg => hg.agrees he nb hb.phi hb.hSig

abbrev OldStageOn (build : Source → Slot → Vector Bit 256 → Vector Bit 256 → Program OldPorts) : Prop :=
  ∀ (s : Build), s.system.WellFormed → ∀ (source : Source) (slot : Slot) (hSig anchor : Vector Bit 256),
    BitsBounds s hSig → BitsBounds s anchor →
    Program.Flow s (build source slot hSig anchor)
      (fun get => BitsValid get hSig ∧ BitsValid get anchor)
      (fun get => (BitsValid get hSig ∧ BitsValid get anchor) ∧ OldInputMatches source hSig anchor get)
      (OldSemantics slot hSig anchor) (OldRealizes source slot) ∧
    OldBounds ((build source slot hSig anchor).run s).2 ((build source slot hSig anchor).run s).1

abbrev NewStageOn (build : Source → Slot → Vector Bit 252 → Vector Bit 256 → Program NewPorts) : Prop :=
  ∀ (s : Build), s.system.WellFormed → ∀ (source : Source) (slot : Slot) (phi : Vector Bit 252) (hSig : Vector Bit 256),
    BitsBounds s phi → BitsBounds s hSig →
    Program.Flow s (build source slot phi hSig) (NewInputValid phi hSig)
      (fun get => NewInputValid phi hSig get ∧ NewInputMatches source phi hSig get)
      (NewMeaning slot phi hSig) (NewRealizes source slot) ∧
    NewBounds ((build source slot phi hSig).run s).2 ((build source slot phi hSig).run s).1

abbrev OldStageCorrect := OldStageOn oldProgram

abbrev NewStageCorrect := NewStageOn newProgram

private theorem oldInput {source : Source} {h : Header} {get : Lookup}
    (hc : HeaderRealizes source h get) (valid : SourceHolds source) :
    OldInputMatches source h.hSig h.anchor get := by
  cases source with
  | none => exact False.elim valid
  | some d =>
    obtain ⟨p, w⟩ := d
    exact ⟨valid, hc.hSig, hc.anchor⟩

private theorem newInput {source : Source} {h : Header} {get : Lookup}
    (hc : HeaderRealizes source h get) (valid : SourceHolds source) :
    NewInputMatches source h.phi h.hSig get := by
  cases source with
  | none => exact False.elim valid
  | some d =>
    obtain ⟨p, w⟩ := d
    exact ⟨valid, hc.phi, hc.hSig⟩

private theorem boundInput {source : Source} {h : Header} {x y : OldPorts} {get : Lookup}
    (hc : HeaderRealizes source h get) (ox : OldRealizes source 0 x get) (oy : OldRealizes source 1 y get)
    (valid : SourceHolds source) : valueSum get h.vpubOld x.value y.value = (sourceSum source).toNat := by
  cases source with
  | none => exact False.elim valid
  | some d =>
    obtain ⟨p, w⟩ := d
    have holds : Holds p w := valid
    exact (left_amount hc ox oy).trans (wrapped_sum_toNat _ _ _ holds.balance.inValueType).symm

private theorem conservationInput {source : Source} {h : Header}
    {x y : OldPorts} {u v : NewPorts} {get : Lookup}
    (hc : HeaderRealizes source h get) (ox : OldRealizes source 0 x get) (oy : OldRealizes source 1 y get)
    (nu : NewRealizes source 0 u get) (nv : NewRealizes source 1 v get) (valid : SourceHolds source) :
    valueSum get h.vpubOld x.value y.value = valueSum get h.vpubNew u.value v.value := by
  cases source with
  | none => exact False.elim valid
  | some d =>
    obtain ⟨p, w⟩ := d
    have holds : Holds p w := valid
    exact (balance_witness_equations holds.balance get (left_amount hc ox oy) (right_amount hc nu nv)).2

private theorem bothSlots {spec : Slot → Prop} (h0 : spec 0) (h1 : spec 1) (i : Slot) : spec i := by
  fin_cases i <;> assumption

private structure CoreOps where
  header : Source → Program Header
  old : Source → Slot → Vector Bit 256 → Vector Bit 256 → Program OldPorts
  bound : Vector Bit 64 → Vector Bit 64 → Vector Bit 64 → UInt64 → Program (Vector Bit 64)
  new : Source → Slot → Vector Bit 252 → Vector Bit 256 → Program NewPorts
  balance : Vector Bit 64 → Vector Bit 64 → Vector Bit 64 →
    Vector Bit 64 → Vector Bit 64 → Vector Bit 64 → Program Unit

/-- Proof-only view of the sequencing, definitionally equal to the selected
    program at the actual gadget operations. Keeping the operations abstract
    avoids reducing the historical SHA programs to check a binder's type. -/
private def coreVia (ops : CoreOps) (source : Source) : Program Layout := do
  let h ← ops.header source
  let old0 ← ops.old source 0 h.hSig h.anchor
  let old1 ← ops.old source 1 h.hSig h.anchor
  let total ← ops.bound h.vpubOld old0.value old1.value (sourceSum source)
  let new0 ← ops.new source 0 h.phi h.hSig
  let new1 ← ops.new source 1 h.phi h.hSig
  ops.balance h.vpubOld old0.value old1.value h.vpubNew new0.value new1.value
  return ⟨h.vpubOld, h.vpubNew, h.anchor, h.hSig, h.phi, #v[old0, old1], total, #v[new0, new1]⟩

private structure CoreVerified (ops : CoreOps) : Prop where
  header : ∀ s source,
    Program.Flow s (ops.header source) (fun _ => True) (fun _ => True)
      HeaderValid (HeaderRealizes source) ∧
    HeaderBounds ((ops.header source).run s).2 ((ops.header source).run s).1
  old : OldStageOn ops.old
  new : NewStageOn ops.new
  bound : ∀ (s : Build), s.system.WellFormed → ∀ (a b c : Vector Bit 64) (sum : UInt64),
    BitsBounds s a → BitsBounds s b → BitsBounds s c →
    Program.Flow s (ops.bound a b c sum) (AmountValid a b c)
      (fun get => AmountValid a b c get ∧ valueSum get a b c = sum.toNat)
      (fun _ => WithinValueType a b c) (fun _ _ => True)
  balance : ∀ (s : Build), s.system.WellFormed → ∀ (a b c d e f : Vector Bit 64),
    BitsBounds s a → BitsBounds s b → BitsBounds s c → BitsBounds s d → BitsBounds s e → BitsBounds s f →
    Program.Flow s (ops.balance a b c d e f) (fun get => AmountValid a b c get ∧ AmountValid d e f get)
      (fun get => (AmountValid a b c get ∧ AmountValid d e f get) ∧ valueSum get a b c = valueSum get d e f)
      (fun _ get => valueSum get a b c = valueSum get d e f) (fun _ _ => True)

set_option maxHeartbeats 300000 in
private theorem staged_flow (ops : CoreOps) (verified : CoreVerified ops)
    (s : Build) (hw : s.system.WellFormed) (source : Source) :
    Program.Flow s (coreVia ops source) (fun _ => True) (fun _ => SourceHolds source)
      LayoutMeaning (LayoutProduced source) ∧
    LayoutBounds ((coreVia ops source).run s).2 ((coreVia ops source).run s).1 := by
  let rH := (ops.header source).run s
  let h := rH.1
  let r0 := (ops.old source 0 h.hSig h.anchor).run rH.2
  let r1 := (ops.old source 1 h.hSig h.anchor).run r0.2
  let rt := (ops.bound h.vpubOld r0.1.value r1.1.value (sourceSum source)).run r1.2
  let r2 := (ops.new source 0 h.phi h.hSig).run rt.2
  let r3 := (ops.new source 1 h.phi h.hSig).run r2.2
  obtain ⟨fh, bh⟩ := verified.header s source
  have W0 := fh.scoped hw
  obtain ⟨f0, b0⟩ := verified.old rH.2 W0 source 0 h.hSig h.anchor bh.hSig bh.anchor
  have bh0 := bh.mono f0.extends
  have W1 := f0.scoped W0
  obtain ⟨f1, b1⟩ := verified.old r0.2 W1 source 1 h.hSig h.anchor bh0.hSig bh0.anchor
  have bh1 := bh0.mono f1.extends
  have b01 := b0.mono f1.extends
  have Wt := f1.scoped W1
  have ft := verified.bound r1.2 Wt h.vpubOld r0.1.value r1.1.value (sourceSum source)
    bh1.vpubOld b01.value b1.value
  have bht := bh1.mono ft.extends
  have b0t := b01.mono ft.extends
  have b1t := b1.mono ft.extends
  have W2 := ft.scoped Wt
  obtain ⟨f2, b2⟩ := verified.new rt.2 W2 source 0 h.phi h.hSig bht.phi bht.hSig
  have bh2 := bht.mono f2.extends
  have b02 := b0t.mono f2.extends
  have b12 := b1t.mono f2.extends
  have W3 := f2.scoped W2
  obtain ⟨f3, b3⟩ := verified.new r2.2 W3 source 1 h.phi h.hSig bh2.phi bh2.hSig
  have bh3 := bh2.mono f3.extends
  have b03 := b02.mono f3.extends
  have b13 := b12.mono f3.extends
  have b23 := b2.mono f3.extends
  have Wb := f3.scoped W3
  have fb := verified.balance r3.2 Wb h.vpubOld r0.1.value r1.1.value h.vpubNew r2.1.value r3.1.value
    bh3.vpubOld b03.value b13.value bh3.vpubNew b23.value b3.value
  constructor
  · unfold coreVia
    have H : Program.Flow s (ops.header source) (fun _ => True) (fun _ => SourceHolds source)
        HeaderValid (fun h get => HeaderRealizes source h get ∧ SourceHolds source) :=
      (fh.frame (Program.Stable.triv s) (Program.Stable.constant s (SourceHolds source))).mono
      (fun _ (_ : True) => ⟨trivial, trivial⟩) (fun _ hS => ⟨trivial, trivial, hS⟩)
      (fun _ _ x => x.1) (fun _ _ _ x => x)
    refine H.bind ?_
    have hS := HeaderValid.stable bh
    have hC := (HeaderRealizes.stable bh source).conj (Program.Stable.constant _ (SourceHolds source))
    refine (f0.inContext hS hC (fun _ hg => ⟨hg.hSig, hg.anchor⟩) ?_).bind ?_
    · intro get hg hc
      exact ⟨⟨hg.hSig, hg.anchor⟩, oldInput hc.1 hc.2⟩
    have s0 := (oldContext (slot := 0) bh0 b0).conj (hS.mono f0.extends)
    have c0 := (show Program.Stable r0.2 (OldRealizes source 0 r0.1) from
      fun _ _ he ho => ho.agrees he b0).conj (hC.mono f0.extends)
    refine (f1.inContext s0 c0 (fun _ hg => ⟨hg.2.hSig, hg.2.anchor⟩) ?_).bind ?_
    · intro get hg hc
      exact ⟨⟨hg.2.hSig, hg.2.anchor⟩, oldInput hc.2.1 hc.2.2⟩
    have s1 := (oldContext (slot := 1) bh1 b1).conj (s0.mono f1.extends)
    have c1 := (show Program.Stable r1.2 (OldRealizes source 1 r1.1) from
      fun _ _ he ho => ho.agrees he b1).conj (c0.mono f1.extends)
    have validLeft get (hg : OldSemantics 1 h.hSig h.anchor r1.1 get ∧
        OldSemantics 0 h.hSig h.anchor r0.1 get ∧ HeaderValid h get) :
        AmountValid h.vpubOld r0.1.value r1.1.value get :=
      ⟨hg.2.2.vpubOld, hg.2.1.valid.value, hg.1.valid.value⟩
    refine ((ft.inContext s1 c1 validLeft ?_).mono (fun _ x => x) (fun _ x => x)
      (fun _ _ x => x) (fun _ _ _ x => x.2)).bind ?_
    · intro get hg ⟨o1, o0, hSrc, ok⟩
      exact ⟨validLeft get hg, boundInput hSrc o0 o1 ok⟩
    have st := (sumBound_stable bht.vpubOld b0t.value b1t.value).conj (s1.mono ft.extends)
    have ct := c1.mono ft.extends
    refine (f2.inContext st ct (fun _ hg => ⟨hg.2.2.2.phi, hg.2.2.2.hSig⟩) ?_).bind ?_
    · intro get hg hc
      exact ⟨⟨hg.2.2.2.phi, hg.2.2.2.hSig⟩, newInput hc.2.2.1 hc.2.2.2⟩
    have s2 := (newContext (slot := 0) bh2 b2).conj (st.mono f2.extends)
    have c2 := (show Program.Stable r2.2 (NewRealizes source 0 r2.1) from
      fun _ _ he hn => hn.agrees he b2).conj (ct.mono f2.extends)
    refine (f3.inContext s2 c2 (fun _ hg => ⟨hg.2.2.2.2.phi, hg.2.2.2.2.hSig⟩) ?_).bind ?_
    · intro get hg hc
      exact ⟨⟨hg.2.2.2.2.phi, hg.2.2.2.2.hSig⟩, newInput hc.2.2.2.1 hc.2.2.2.2⟩
    have s3 := (newContext (slot := 1) bh3 b3).conj (s2.mono f3.extends)
    have c3 := (show Program.Stable r3.2 (NewRealizes source 1 r3.1) from
      fun _ _ he hn => hn.agrees he b3).conj (c2.mono f3.extends)
    have validBoth (get : Lookup)
        (hg : NewMeaning 1 h.phi h.hSig r3.1 get ∧ NewMeaning 0 h.phi h.hSig r2.1 get ∧
          WithinValueType h.vpubOld r0.1.value r1.1.value get ∧ OldSemantics 1 h.hSig h.anchor r1.1 get ∧
          OldSemantics 0 h.hSig h.anchor r0.1 get ∧ HeaderValid h get) :
        AmountValid h.vpubOld r0.1.value r1.1.value get ∧ AmountValid h.vpubNew r2.1.value r3.1.value get := by
      rcases hg with ⟨n1, n0, _, o1, o0, hHead⟩
      exact ⟨⟨hHead.vpubOld, o0.valid.value, o1.valid.value⟩, ⟨hHead.vpubNew, n0.value, n1.value⟩⟩
    refine (fb.inContext s3 c3 validBoth ?_).bind ?_
    · intro get hg ⟨n1, n0, o1, o0, hSrc, ok⟩
      exact ⟨validBoth get hg, conservationInput hSrc o0 o1 n0 n1 ok⟩
    have mkSound (get : Lookup) (hg : valueSum get h.vpubOld r0.1.value r1.1.value =
        valueSum get h.vpubNew r2.1.value r3.1.value ∧
        NewMeaning 1 h.phi h.hSig r3.1 get ∧ NewMeaning 0 h.phi h.hSig r2.1 get ∧
        WithinValueType h.vpubOld r0.1.value r1.1.value get ∧ OldSemantics 1 h.hSig h.anchor r1.1 get ∧
        OldSemantics 0 h.hSig h.anchor r0.1 get ∧ HeaderValid h get) :
        LayoutMeaning ⟨h.vpubOld, h.vpubNew, h.anchor, h.hSig, h.phi, #v[r0.1, r1.1], rt.1, #v[r2.1, r3.1]⟩ get := by
      rcases hg with ⟨eq, n1, n0, bd, o1, o0, hHead⟩
      refine ⟨hHead, ?_, ?_, bd, eq⟩
      · exact bothSlots (spec := fun i => OldSemantics i h.hSig h.anchor (#v[r0.1, r1.1].get i) get) o0 o1
      · exact bothSlots (spec := fun i => NewMeaning i h.phi h.hSig (#v[r2.1, r3.1].get i) get) n0 n1
    refine Program.Flow.pure mkSound ?_
    intro get ⟨hg, _, n1, n0, o1, o0, hSrc, _⟩
    refine ⟨mkSound get hg, hSrc, ?_, ?_⟩
    · exact bothSlots (spec := fun i => OldRealizes source i (#v[r0.1, r1.1].get i) get) o0 o1
    · exact bothSlots (spec := fun i => NewRealizes source i (#v[r2.1, r3.1].get i) get) n0 n1
  · let t := ((ops.balance h.vpubOld r0.1.value r1.1.value h.vpubNew r2.1.value r3.1.value).run r3.2).2
    unfold coreVia
    simp only [Program.run_bind, Program.run_pure]
    refine ⟨bh3.mono fb.extends, ?_, ?_⟩
    · exact bothSlots (spec := fun i => OldBounds t (#v[r0.1, r1.1].get i))
        (b03.mono fb.extends) (b13.mono fb.extends)
    · exact bothSlots (spec := fun i => NewBounds t (#v[r2.1, r3.1].get i))
        (b23.mono fb.extends) (b3.mono fb.extends)

private def selectedOps : CoreOps :=
  ⟨headerProgram, oldProgram, balanceBoundProgram, newProgram, balanceProgram⟩

private theorem core_eq_staged (source : Source) : core source = coreVia selectedOps source := rfl

/-- Compose both checked slot certificates around the two historical balance
    rows. Only the producer needs an independently valid source witness. -/
theorem core_flow_fromSlots (oldStep : OldStageCorrect) (newStep : NewStageCorrect)
    (s : Build) (hw : s.system.WellFormed) (source : Source) :
    Program.Flow s (core source) (fun _ => True) (fun _ => SourceHolds source)
      LayoutMeaning (LayoutProduced source) ∧
    LayoutBounds ((core source).run s).2 ((core source).run s).1 := by
  rw [core_eq_staged]
  exact staged_flow selectedOps ⟨headerProgram_flow, oldStep, newStep, balanceBound_flow, balance_flow⟩ s hw source

end Zcash.Pools.Sprout.Circuit.JoinSplit
