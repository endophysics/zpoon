module

public import Zcash.Pools.Sprout.Circuit.Sha256Checks
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips
open MultiEq (exec)

namespace Working

abbrev Valid (g : Lookup) (w : Working) : Prop :=
  w.a.Valid g ∧ w.b.Valid g ∧ w.c.Valid g ∧ w.d.Valid g ∧
  w.e.Valid g ∧ w.f.Valid g ∧ w.g.Valid g ∧ w.h.Valid g

abbrev InBounds (s : Build) (w : Working) : Prop :=
  w.a.InBounds s ∧ w.b.InBounds s ∧ w.c.InBounds s ∧ w.d.InBounds s ∧
  w.e.InBounds s ∧ w.f.InBounds s ∧ w.g.InBounds s ∧ w.h.InBounds s

def BothDeferred (w : Working) : Prop := w.a.IsDeferred ∧ w.e.IsDeferred

def read (g : Lookup) (w : Working) : Vector Spec.Word 8 :=
  #v[w.a.read g, w.b.read g, w.c.read g, w.d.read g,
    w.e.read g, w.f.read g, w.g.read g, w.h.read g]

theorem inBounds_mono {s t : Build} {w : Working} (hw : w.InBounds s) (h : s.Extends t) :
    w.InBounds t := by
  obtain ⟨a, b, c, d, e, f, g, j⟩ := hw
  exact ⟨listInBounds_mono a h, word_inBounds_mono b h, word_inBounds_mono c h,
    word_inBounds_mono d h, listInBounds_mono e h, word_inBounds_mono f h,
    word_inBounds_mono g h, word_inBounds_mono j h⟩

theorem valid_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h) {w : Working}
    (bounds : w.InBounds s) (hv : w.Valid g) : w.Valid h := by
  obtain ⟨a, b, c, d, e, f, j, k⟩ := bounds
  obtain ⟨ha, hb, hc, hd, he, hf, hj, hk⟩ := hv
  exact ⟨listValid_agrees agree a ha, word_valid_agrees agree b hb, word_valid_agrees agree c hc,
    word_valid_agrees agree d hd, listValid_agrees agree e he, word_valid_agrees agree f hf,
    word_valid_agrees agree j hj, word_valid_agrees agree k hk⟩

theorem read_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h) {w : Working}
    (bounds : w.InBounds s) : w.read g = w.read h := by
  obtain ⟨a, b, c, d, e, f, j, k⟩ := bounds
  simp only [read, Pending.read_agrees agree a, Pending.read_agrees agree e, word_read_agrees agree b,
    word_read_agrees agree c, word_read_agrees agree d, word_read_agrees agree f,
    word_read_agrees agree j, word_read_agrees agree k]

@[simp] theorem init_bounds (s : Build) (v : State) (h : WordsInBounds s v) :
    (init v).InBounds s := by
  refine ⟨?_, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩, ?_,
    h ⟨5, by decide⟩, h ⟨6, by decide⟩, h ⟨7, by decide⟩⟩
  · intro w hw; simp [init, Pending.operands] at hw; subst w; exact h ⟨0, by decide⟩
  · intro w hw; simp [init, Pending.operands] at hw; subst w; exact h ⟨4, by decide⟩

@[simp] theorem init_valid (g : Lookup) (v : State) (h : WordsValid g v) :
    (init v).Valid g := by
  refine ⟨?_, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩, ?_,
    h ⟨5, by decide⟩, h ⟨6, by decide⟩, h ⟨7, by decide⟩⟩
  · intro w hw; simp [init, Pending.operands] at hw; subst w; exact h ⟨0, by decide⟩
  · intro w hw; simp [init, Pending.operands] at hw; subst w; exact h ⟨4, by decide⟩

@[simp] theorem init_read (g : Lookup) (v : State) : (init v).read g = wordsRead g v := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [read, init, Pending.read, Pending.operands, wordSum, wordsRead]

end Working

private theorem six_toList (a b c d e f : UInt32) :
    (#v[a, b, c, d, e, f] : Vector UInt32 6).toList = [a, b, c, d, e, f] := rfl

private theorem seven_toList (a b c d e f g : UInt32) :
    (#v[a, b, c, d, e, f, g] : Vector UInt32 7).toList = [a, b, c, d, e, f, g] := rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] MultiEq.exec UInt32.addmany xor3 Pending.compute roundPart Array.toList

private abbrev Part := UInt32 × UInt32 × UInt32

private def partBounds (s : Build) (p : Part) : Prop :=
  p.1.InBounds s ∧ p.2.1.InBounds s ∧ p.2.2.InBounds s

private def partValid (p : Part) (g : Lookup) : Prop := p.1.Valid g ∧ p.2.1.Valid g ∧ p.2.2.Valid g

private def partSem (model : Spec.Word → Spec.Word → Spec.Word → Spec.Word)
    (x : Pending n) (y z : UInt32) (r₁ r₂ r₃ : Nat) (p : Part) (g : Lookup) : Prop :=
  p.1.read g = x.read g ∧
  p.2.1.read g = (x.read g).rotateRight r₁ ^^^ (x.read g).rotateRight r₂ ^^^ (x.read g).rotateRight r₃ ∧
  p.2.2.read g = model (x.read g) (y.read g) (z.read g)

private theorem partBounds_mono {s t : Build} {p : Part} (h : partBounds s p) (e : s.Extends t) :
    partBounds t p := ⟨word_inBounds_mono h.1 e, word_inBounds_mono h.2.1 e, word_inBounds_mono h.2.2 e⟩

private theorem partValid_agrees {s : Build} {g h : Lookup} {p : Part} (ag : s.Agrees g h)
    (hb : partBounds s p) (hv : partValid p g) : partValid p h :=
  ⟨word_valid_agrees ag hb.1 hv.1, word_valid_agrees ag hb.2.1 hv.2.1, word_valid_agrees ag hb.2.2 hv.2.2⟩

private theorem partSem_frame {s : Build} {g h : Lookup} {p : Part} {x : Pending n} {y z : UInt32}
    (ag : s.Agrees g h) (bp : partBounds s p) (bx : x.InBounds s) (by' : y.InBounds s) (bz : z.InBounds s)
    (e : partSem model x y z r₁ r₂ r₃ p g) : partSem model x y z r₁ r₂ r₃ p h := by
  unfold partSem at e ⊢
  rw [←word_read_agrees ag bp.1, ←word_read_agrees ag bp.2.1, ←word_read_agrees ag bp.2.2,
    ←Pending.read_agrees ag bx, ←word_read_agrees ag by', ←word_read_agrees ag bz]
  exact e

private def GateSpec (gate : UInt32 → UInt32 → UInt32 → Program UInt32)
    (model : Spec.Word → Spec.Word → Spec.Word → Spec.Word) : Prop :=
  ∀ s q a y z, a.InBounds s → y.InBounds s → z.InBounds s →
    Checked s q (MultiEq.lift (gate a y z)) UInt32.InBounds (fun g => a.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun r g => r.Valid g) (fun r g => r.read g = model (a.read g) (y.read g) (z.read g))

private theorem gateCh : GateSpec UInt32.shaCh Spec.Ch :=
  fun s _ a y z ha hy hz => liftWord (UInt32.shaCh_verified s a y z ha hy hz)
    (UInt32.shaCh_inBounds s a y z ha hy hz)

private theorem gateMaj : GateSpec UInt32.shaMaj Spec.Maj :=
  fun s _ a y z ha hy hz => liftWord (UInt32.shaMaj_verified s a y z ha hy hz)
    (UInt32.shaMaj_inBounds s a y z ha hy hz)

private theorem roundPart_checked (s : Build) (q : MultiEq) (x : Pending n) (lo : 2 ≤ n)
    (hi : n ≤ 10) (r₁ r₂ r₃ : Nat) (gate : UInt32 → UInt32 → UInt32 → Program UInt32)
    (hg : GateSpec gate model) (y z : UInt32) (bx : x.InBounds s) (by' : y.InBounds s) (bz : z.InBounds s) :
    Checked s q (roundPart x lo hi r₁ r₂ r₃ gate y z) partBounds
      (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g) partValid (partSem model x y z r₁ r₂ r₃) := by
  let X := x.compute [] lo (by simpa using hi)
  let first0 := (Pending.compute_checked s q x [] lo (by simpa using hi) bx (by simp [ListInBounds])).frame
    (ctx := fun g => y.Valid g ∧ z.Valid g)
    (fun _ _ ag hv => ⟨word_valid_agrees ag by' hv.1, word_valid_agrees ag bz hv.2⟩)
  have first : Checked s q X UInt32.InBounds (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ y.Valid g ∧ z.Valid g) (fun a g => a.read g = x.read g) :=
    first0.adjust (fun _ _ h => h) (fun _ h => ⟨⟨h.1, by simp [ListValid]⟩, h.2⟩)
      (fun _ _ h => h) (fun _ g _ h => h.trans (Pending.computed_nil g x))
  generalize runX : exec X s q = resultX
  rcases resultX with ⟨⟨a, r⟩, t⟩
  obtain ⟨ba, et⟩ := first.transition runX
  have byt := word_inBounds_mono by' et
  have bzt := word_inBounds_mono bz et
  let Y := xor3 (a.rotr r₁) (a.rotr r₂) (a.rotr r₃)
  let second0 := (xor3_checked t r (a.rotr r₁) (a.rotr r₂) (a.rotr r₃)
    (UInt32.inBounds_rotr _ _ _ ba) (UInt32.inBounds_rotr _ _ _ ba) (UInt32.inBounds_rotr _ _ _ ba)).frame
    (ctx := fun g => a.Valid g ∧ y.Valid g ∧ z.Valid g)
    (fun _ _ ag hv => ⟨word_valid_agrees ag ba hv.1, word_valid_agrees ag byt hv.2.1,
      word_valid_agrees ag bzt hv.2.2⟩)
  have second : Checked t r Y UInt32.InBounds (fun g => a.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun sigma g => sigma.Valid g ∧ a.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun sigma g => sigma.read g = (a.read g).rotateRight r₁ ^^^ (a.read g).rotateRight r₂ ^^^
        (a.read g).rotateRight r₃) := by
    refine second0.adjust (fun _ _ h => h) ?_ (fun _ _ h => h) (fun _ _ _ h => by simpa using h)
    exact fun g h => ⟨⟨⟨UInt32.valid_rotr _ _ _ h.1, UInt32.valid_rotr _ _ _ h.1⟩,
      UInt32.valid_rotr _ _ _ h.1⟩, h⟩
  generalize runY : exec Y t r = resultY
  rcases resultY with ⟨⟨sigma, ro⟩, u⟩
  obtain ⟨bs, eu⟩ := second.transition runY
  have ba' := word_inBounds_mono ba eu
  have byu := word_inBounds_mono byt eu
  have bzu := word_inBounds_mono bzt eu
  let Z := MultiEq.lift (gate a y z)
  let third0 := (hg u ro a y z ba' byu bzu).frame (ctx := fun g => a.Valid g ∧ sigma.Valid g)
    (fun _ _ ag hv => ⟨word_valid_agrees ag ba' hv.1, word_valid_agrees ag bs hv.2⟩)
  have third : Checked u ro Z UInt32.InBounds
      (fun g => sigma.Valid g ∧ a.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun b g => b.Valid g ∧ a.Valid g ∧ sigma.Valid g)
      (fun b g => b.read g = model (a.read g) (y.read g) (z.read g)) :=
    third0.adjust (fun _ _ h => h) (fun _ h => ⟨h.2, h.2.1, h.1⟩)
      (fun _ _ h => h) (fun _ _ _ h => h)
  generalize runZ : exec Z u ro = resultZ
  rcases resultZ with ⟨⟨b, rr⟩, v⟩
  obtain ⟨bb, ev⟩ := third.transition runZ
  unfold roundPart
  refine first.bind_exec runX (second.bind_exec runY (third.bind_exec runZ ?_ ?_) ?_) ?_
  · apply Checked.pure (show partBounds v (a, sigma, b) from
      ⟨word_inBounds_mono ba' ev, word_inBounds_mono bs ev, bb⟩)
    intro g hb
    refine ⟨⟨hb.2.1, hb.2.2, hb.1⟩, ?_⟩
    intro gateEq sigmaEq xEq
    exact ⟨xEq, by simpa only [xEq] using sigmaEq, by simpa only [xEq] using gateEq⟩
  · exact wordSem_frame bb fun g h ag => by
      rw [word_read_agrees ag (word_inBounds_mono ba' ev),
        word_read_agrees ag (word_inBounds_mono byu ev),
        word_read_agrees ag (word_inBounds_mono bzu ev)]
  · exact wordSem_frame bs fun g h ag => by rw [word_read_agrees ag ba']
  · exact wordSem_frame ba fun g h ag => Pending.read_agrees ag
      (listInBounds_mono bx et)

private theorem round_deferred (s : Build) (q : MultiEq) (w : Schedule) (i : Nat) (hi : i < 64)
    (work : Working) : (exec (round w i hi work) s q).1.1.BothDeferred := by
  simp only [round, MultiEq.exec_bind, MultiEq.exec_pure, Working.BothDeferred, Pending.IsDeferred, and_self]

theorem rounds_deferred (s : Build) (q : MultiEq) (w : Schedule) (start : State) :
    (exec (rounds w start) s q).1.1.BothDeferred := by
  unfold rounds
  rw [Nat.fold_succ, MultiEq.exec_bind]
  exact round_deferred _ _ _ _ _ _

private theorem round_checked (s : Build) (q : MultiEq) (w : Schedule) (i : Nat) (hi : i < 64)
    (work : Working) (bw : WordsInBounds s w) (bp : work.InBounds s) :
    Checked s q (round w i hi work) Working.InBounds
      (fun g => work.Valid g ∧ WordsValid g w) (fun out g => out.Valid g)
      (fun out g => out.read g = Spec.round (wordsRead g w) i hi (work.read g)) := by
  let E := roundPart work.e (by decide) (by decide) 6 11 25 UInt32.shaCh work.f work.g
  let proofE := roundPart_checked s q work.e (by decide) (by decide) 6 11 25 UInt32.shaCh
    gateCh work.f work.g bp.2.2.2.2.1 bp.2.2.2.2.2.1 bp.2.2.2.2.2.2.1
  let first0 := proofE.frame (ctx := fun g => work.Valid g ∧ WordsValid g w)
    (fun _ _ ag h => ⟨Working.valid_agrees ag bp h.1, wordsValid_agrees ag bw h.2⟩)
  have first : Checked s q E partBounds (fun g => work.Valid g ∧ WordsValid g w)
      (fun p g => partValid p g ∧ work.Valid g ∧ WordsValid g w)
      (partSem Spec.Ch work.e work.f work.g 6 11 25) :=
    first0.adjust (fun _ _ h => h) (fun _ h =>
      ⟨⟨h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1⟩, h⟩)
      (fun _ _ h => h) (fun _ _ _ h => h)
  generalize runE : exec E s q = resultE
  rcases resultE with ⟨⟨er, eq⟩, t⟩
  obtain ⟨be, et⟩ := first.transition runE
  have wt := words_inBounds_mono bw et
  have pt := Working.inBounds_mono bp et
  let A := roundPart work.a (by decide) (by decide) 2 13 22 UInt32.shaMaj work.b work.c
  let proofA := roundPart_checked t eq work.a (by decide) (by decide) 2 13 22 UInt32.shaMaj
    gateMaj work.b work.c pt.1 pt.2.1 pt.2.2.1
  let second0 := proofA.frame (ctx := fun g => partValid er g ∧ work.Valid g ∧ WordsValid g w)
    (fun _ _ ag h => ⟨partValid_agrees ag be h.1, Working.valid_agrees ag pt h.2.1,
      wordsValid_agrees ag wt h.2.2⟩)
  have second : Checked t eq A partBounds
      (fun p => partValid er p ∧ work.Valid p ∧ WordsValid p w)
      (fun a g => partValid a g ∧ partValid er g ∧ work.Valid g ∧ WordsValid g w)
      (partSem Spec.Maj work.a work.b work.c 2 13 22) :=
    second0.adjust (fun _ _ h => h) (fun _ h => ⟨⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1⟩, h⟩)
      (fun _ _ h => h) (fun _ _ _ h => h)
  generalize runA : exec A t eq = resultA
  rcases resultA with ⟨⟨ar, aq⟩, u⟩
  obtain ⟨bu, eu⟩ := second.transition runA
  have wb := words_inBounds_mono wt eu
  have pw := Working.inBounds_mono pt eu
  have eb := partBounds_mono be eu
  unfold round
  refine first.bind_exec runE (second.bind_exec runA (Checked.pure ?_ ?_) ?_) ?_
  · refine ⟨?_, bu.1, pw.2.1, pw.2.2.1, ?_, eb.1, pw.2.2.2.2.2.1, pw.2.2.2.2.2.2.1⟩
    · intro a ha
      simp only [Pending.operands, seven_toList,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pw.2.2.2.2.2.2.2, eb.2.1, eb.2.2, UInt32.inBounds_constant _ _, wb ⟨i, hi⟩, bu.2.1, bu.2.2]
    · intro a ha
      simp only [Pending.operands, six_toList,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pw.2.2.2.2.2.2.2, eb.2.1, eb.2.2, UInt32.inBounds_constant _ _, wb ⟨i, hi⟩, pw.2.2.2.1]
  · intro g hv
    obtain ⟨va, ve, p, wv⟩ := hv
    refine ⟨⟨?_, va.1, p.2.1, p.2.2.1, ?_, ve.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1⟩, ?_⟩
    · intro a ha
      simp only [Pending.operands, seven_toList,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [p.2.2.2.2.2.2.2, ve.2.1, ve.2.2, UInt32.valid_constant _ _, wv ⟨i, hi⟩, va.2.1, va.2.2]
    · intro a ha
      simp only [Pending.operands, six_toList,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [p.2.2.2.2.2.2.2, ve.2.1, ve.2.2, UInt32.valid_constant _ _, wv ⟨i, hi⟩, p.2.2.2.1]
    · intro am em
      obtain ⟨aEq, aRot, aMaj⟩ := am
      obtain ⟨eEq, eRot, eCh⟩ := em
      apply Vector.ext
      intro j hj
      interval_cases j <;> simp [Spec.round, Working.read, Pending.read, Pending.operands,
        wordsRead, wordSum, six_toList, seven_toList, Spec.«Σ0», Spec.«Σ1»,
        aEq, eEq, aRot, eRot, aMaj, eCh] <;> ac_rfl
  · intro g h ag hm
    exact partSem_frame ag bu pw.1 pw.2.1 pw.2.2.1 hm
  · intro g h ag hm
    exact partSem_frame ag be pt.2.2.2.2.1 pt.2.2.2.2.2.1 pt.2.2.2.2.2.2.1 hm

private def roundsAt (n : Nat) (sched : Vector Spec.Word 64) (init : Vector Spec.Word 8) :
    Vector Spec.Word 8 :=
  Nat.fold n (fun i _ w => if hi : i < 64 then Spec.round sched i hi w else w) init

private theorem roundsAt_full (sched : Vector Spec.Word 64) (init : Vector Spec.Word 8) :
    roundsAt 64 sched init = Nat.fold 64 (Spec.round sched) init := by
  unfold roundsAt
  congr 1
  funext i h w
  simp [h]

theorem rounds_checked (s : Build) (q : MultiEq) (sched : Schedule) (init : State)
    (bs : WordsInBounds s sched) (bi : WordsInBounds s init) :
    Checked s q (rounds sched init) Working.InBounds (fun g => WordsValid g sched ∧ WordsValid g init)
      (fun out g => out.Valid g)
      (fun out g => out.read g = Nat.fold 64 (Spec.round (wordsRead g sched)) (wordsRead g init)) := by
  have f : Checked s q (rounds sched init) Working.InBounds
      (fun g => (Working.init init).Valid g ∧ WordsValid g sched)
      (fun out g => out.Valid g ∧ WordsValid g sched)
      (fun out g => out.read g = roundsAt 64 (wordsRead g sched) (wordsRead g init)) := by
    unfold rounds
    refine Checked.fold (s := s) (q := q) (n := 64) (init := Working.init init)
      (step := round sched) (bounds := Working.InBounds)
      (good := fun _ out g => out.Valid g ∧ WordsValid g sched)
      (sem := fun n out g => out.read g = roundsAt n (wordsRead g sched) (wordsRead g init))
      (Working.init_bounds s init bi) ?_ ?_ ?_
    · intro g _
      rw [roundsAt, Nat.fold_zero]
      exact Working.init_read g init
    · intro i hi t r a he ha
      have ws := words_inBounds_mono bs he
      refine ((round_checked t r sched i hi a ws ha).frame
        (fun _ _ ag => wordsValid_agrees ag ws)).adjust (fun _ _ h => h)
        (fun _ h => ⟨h, h.2⟩) (fun _ _ h => ⟨h.1, h.2⟩) ?_
      intro out g _ hs ha'
      rw [roundsAt, Nat.fold_succ, dite_eq_left hi]
      simpa [roundsAt, ha'] using hs
    · intro _ t a he ha g h ag hm
      have old : s.Agrees g h := fun v hv => ag v (he.inBounds hv)
      rwa [←Working.read_agrees ag ha, ←words_read_agree old bs, ←words_read_agree old bi]
  exact f.adjust (fun _ _ h => h) (fun g h => ⟨Working.init_valid g init h.2, h.1⟩)
    (fun _ _ h => h.1) (fun _ _ _ h => h.trans (roundsAt_full _ _))

end Zcash.Pools.Sprout.Circuit.Sha256
