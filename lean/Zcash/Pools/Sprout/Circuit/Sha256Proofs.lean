module

public import Zcash.Pools.Sprout.Circuit.Sha256Schedule
public import Zcash.Pools.Sprout.Circuit.Sha256Rounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips
open MultiEq (exec)

private theorem run_apply (m : MultiEq.Program α) (s : Build) :
    (MultiEq.run m).run s =
      ((exec m s MultiEq.empty).1.1,
        ((MultiEq.flush (exec m s MultiEq.empty).1.2).run (exec m s MultiEq.empty).2).2) := rfl

private theorem workingRead_get (get : Lookup) (w : Working) (i : Nat) (hi : i < 8) :
    (w.read get)[i] =
      match i with
      | 0 => w.a.read get
      | 1 => w.b.read get
      | 2 => w.c.read get
      | 3 => w.d.read get
      | 4 => w.e.read get
      | 5 => w.f.read get
      | 6 => w.g.read get
      | _ => w.h.read get := by
  interval_cases i <;> rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] MultiEq.exec UInt32.addmany Array.toList

private theorem finishDeferred_checked (s : Build) (q : MultiEq) (p : Pending n) (x : UInt32)
    (lo : 2 ≤ n) (hi : n + 1 ≤ 10) (bp : p.InBounds s) (bx : x.InBounds s)
    (pd : p.IsDeferred) :
    Checked s q (p.compute [x] lo hi) UInt32.InBounds (fun g => p.Valid g ∧ x.Valid g)
      (fun z g => z.Valid g) (fun z g => z.read g = x.read g + p.read g) := by
  refine (Pending.compute_checked s q p [x] lo hi bp (by simpa [ListInBounds] using bx)).adjust
    (fun _ _ h => h) (fun _ h => ⟨h.1, by simpa [ListValid] using h.2⟩) (fun _ _ h => h) ?_
  intro z g _ h
  cases p with
  | concrete w => exact pd.elim
  | deferred ops =>
    rw [Pending.computed_deferred, show wordSum g [x] = x.read g by simp [wordSum]] at h
    exact h.trans (BitVec.add_comm _ _)

private theorem finishPlus_checked (s : Build) (q : MultiEq) (x y : UInt32)
    (bx : x.InBounds s) (by' : y.InBounds s) :
    Checked s q (UInt32.addmany [x, y] (by simp) (by simp)) UInt32.InBounds
      (fun g => x.Valid g ∧ y.Valid g) (fun z g => z.Valid g)
      (fun z g => z.read g = x.read g + y.read g) :=
  (add_checked s q [x, y] (by simp) (by simp) (by simpa [ListInBounds] using And.intro bx by')).adjust
    (fun _ _ h => h) (fun _ h => by simpa [ListValid] using h) (fun _ _ h => h)
    (fun _ _ _ h => by simpa [wordSum] using h)

private theorem finishWord_checked (s : Build) (q : MultiEq) (iv : State) (w : Working)
    (i : Fin 8) (biv : WordsInBounds s iv) (bw : w.InBounds s) (d : w.BothDeferred) :
    Checked s q (finishWord iv w i) UInt32.InBounds (fun g => WordsValid g iv ∧ w.Valid g)
      (fun z g => z.Valid g) (fun z g => z.read g = iv[i].read g + (w.read g)[i]) := by
  obtain ⟨a, b, c, dd, e, f, gg, hh⟩ := bw
  fin_cases i
  · exact (finishDeferred_checked s q w.a iv[0] (by decide) (by decide) a (biv 0) d.1).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.2.1, h.1 0⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[1] w.b (biv 1) b).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 1, h.2.2.1⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[2] w.c (biv 2) c).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 2, h.2.2.2.1⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[3] w.d (biv 3) dd).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 3, h.2.2.2.2.1⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishDeferred_checked s q w.e iv[4] (by decide) (by decide) e (biv 4) d.2).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.2.2.2.2.2.1, h.1 4⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[5] w.f (biv 5) f).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 5, h.2.2.2.2.2.2.1⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[6] w.g (biv 6) gg).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 6, h.2.2.2.2.2.2.2.1⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)
  · exact (finishPlus_checked s q iv[7] w.h (biv 7) hh).adjust
      (fun _ _ h => h) (fun _ h => ⟨h.1 7, h.2.2.2.2.2.2.2.2⟩) (fun _ _ h => h)
      (fun _ _ _ h => by simpa [Fin.getElem_fin, workingRead_get] using h)

private def feed (iv round : Vector Spec.Word 8) : Vector Spec.Word 8 :=
  Vec.ofFn fun i : Fin 8 => iv[i] + round[i]

private theorem finish_checked (s : Build) (q : MultiEq) (iv : State) (w : Working)
    (biv : WordsInBounds s iv) (bw : w.InBounds s) (d : w.BothDeferred) :
    Checked s q (finish iv w) WordsInBounds (fun g => WordsValid g iv ∧ w.Valid g)
      (fun z g => WordsValid g z) (fun z g => wordsRead g z = feed (wordsRead g iv) (w.read g)) := by
  let good := fun (_ : Nat) (out : State) (g : Lookup) => WordsValid g out ∧ WordsValid g iv ∧ w.Valid g
  let sem := fun (i : Nat) (out : State) (g : Lookup) =>
    ∀ j : Fin 8, j.val < i → out[j].read g = iv[j].read g + (w.read g)[j]
  have all : Checked s q (finish iv w) WordsInBounds (good 0 iv) (good 8) (sem 8) := by
    unfold finish
    refine Checked.fold (s := s) (q := q) (n := 8) (init := iv)
      (step := fun i hi out => finishWord iv w ⟨i, hi⟩ >>= fun z => pure (out.set i z hi))
      (good := good) (sem := sem) (bounds := WordsInBounds) biv ?_ ?_ ?_
    · intro g _ j hj
      omega
    · intro i hi t r out he ho
      let j : Fin 8 := ⟨i, hi⟩
      have vi := words_inBounds_mono biv he
      have vw := Working.inBounds_mono bw he
      let first0 := (finishWord_checked t r iv w j vi vw d).frame (ctx := good i out) (fun _ _ ag h =>
        ⟨wordsValid_agrees ag ho h.1, wordsValid_agrees ag vi h.2.1, Working.valid_agrees ag vw h.2.2⟩)
      have first : Checked t r (finishWord iv w j) UInt32.InBounds (good i out)
          (fun z g => z.Valid g ∧ good i out g)
          (fun z g => z.read g = iv[j].read g + (w.read g)[j]) :=
        first0.adjust (fun _ _ h => h) (fun _ h => ⟨h.2, h⟩)
          (fun _ _ h => h) (fun _ _ _ h => h)
      generalize runZ : exec (finishWord iv w j) t r = resultZ
      rcases resultZ with ⟨⟨z, q'⟩, u⟩
      obtain ⟨bz, et⟩ := first.transition runZ
      refine first.bind_exec runZ (Checked.pure (wordsInBounds_set (words_inBounds_mono ho et) bz) ?_) ?_
      · intro g ha
        refine ⟨⟨wordsValid_set ha.2.1 ha.1, ha.2.2⟩, ?_⟩
        intro hz old k hk
        by_cases e : k.val = i
        · have eid : k = j := Fin.ext e
          subst k
          simpa [Vector.getElem_set, j] using hz
        · have before : k.val < i := by omega
          simpa [Vector.getElem_set, e, Ne.symm e] using old k before
      · exact wordSem_frame bz fun g h ag => by
          rw [word_read_agrees ag (word_inBounds_mono (vi j) et),
            Working.read_agrees ag (Working.inBounds_mono vw et)]
    · intro i t out he ho g h ag eq j hj
      have old : s.Agrees g h := fun v hv => ag v (he.inBounds hv)
      rw [←word_read_agrees ag (ho j), ←word_read_agrees old (biv j), ←Working.read_agrees old bw]
      exact eq j hj
  refine all.adjust (fun _ _ h => h) (fun _ h => ⟨h.1, h⟩) (fun _ _ h => h.1) ?_
  intro z g _ eq
  apply Vector.ext
  intro i hi
  simpa [feed, wordsRead] using eq ⟨i, hi⟩ hi

set_option maxHeartbeats 600000 in
private theorem compression_checked (s : Build) (q : MultiEq) (iv : State) (input : Vector UInt32 16)
    (biv : WordsInBounds s iv) (bin : WordsInBounds s input) :
    Checked s q (network iv input) WordsInBounds (fun g => WordsValid g iv ∧ WordsValid g input)
      (fun out g => WordsValid g out)
      (fun out g => wordsRead g out = Spec.compress (wordsRead g iv) (wordsRead g input)) := by
  let first0 := (schedule_checked s q input bin).frame (fun _ _ ag => wordsValid_agrees ag biv)
  have first : Checked s q (schedule input) WordsInBounds (fun g => WordsValid g iv ∧ WordsValid g input)
      (fun sched g => WordsValid g sched ∧ WordsValid g iv)
      (fun sched g => wordsRead g sched = Spec.schedule (wordsRead g input)) :=
    first0.adjust (fun _ _ h => h) (fun _ h => And.symm h) (fun _ _ h => h) (fun _ _ _ h => h)
  generalize runW : exec (schedule input) s q = resultW
  rcases resultW with ⟨⟨sched, r⟩, t⟩
  obtain ⟨tw, et⟩ := first.transition runW
  have tiv := words_inBounds_mono biv et
  let second0 := (rounds_checked t r sched iv tw tiv).frame (fun _ _ ag => wordsValid_agrees ag tiv)
  have second : Checked t r (rounds sched iv) Working.InBounds
      (fun g => WordsValid g sched ∧ WordsValid g iv) (fun w g => w.Valid g ∧ WordsValid g iv)
      (fun w g => w.read g = Nat.fold 64 (Spec.round (wordsRead g sched)) (wordsRead g iv)) :=
    second0.adjust (fun _ _ h => h) (fun _ h => ⟨h, h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h)
  generalize runS : exec (rounds sched iv) t r = resultS
  rcases resultS with ⟨⟨w, ro⟩, u⟩
  obtain ⟨uw, eu⟩ := second.transition runS
  have uiv := words_inBounds_mono tiv eu
  have deferred := rounds_deferred t r sched iv
  rw [runS] at deferred
  let third := finish_checked u ro iv w uiv uw deferred
  unfold network
  refine first.bind_exec runW (second.bind_exec runS
    (third.adjust (fun _ _ h => h) ?_ (fun _ _ h => h) ?_) ?_) ?_
  · exact fun _ h => ⟨h.2, h.1⟩
  · intro out g _ hf hr hs
    rw [hf, hr, hs]
    rfl
  · intro g h ag hm
    rw [←Working.read_agrees ag uw, ←words_read_agree ag uiv,
      ←words_read_agree ag (words_inBounds_mono tw eu)]
    exact hm
  · intro g h ag hm
    rw [←words_read_agree ag tw, ←words_read_agree ag (words_inBounds_mono bin et)]
    exact hm

private theorem flush_extends (s : Build) (q : MultiEq) : s.Extends ((MultiEq.flush q).run s).2 := by
  unfold MultiEq.flush
  split
  · exact Build.extends_pushRow _ _
  · exact Build.Extends.refl _

private theorem compression_extends (s : Build) (iv : State) (input : Vector UInt32 16)
    (biv : WordsInBounds s iv) (bin : WordsInBounds s input) :
    s.Extends ((compressWords iv input).run s).2 := by
  let m := network iv input
  let h := (compression_checked s MultiEq.empty iv input biv bin).verified
  let f := flush_extends (exec m s MultiEq.empty).2 (exec m s MultiEq.empty).1.2
  rw [compressWords, run_apply]
  exact ⟨h.extends.primary.trans f.primary, h.extends.aux.trans f.aux, h.extends.rows.trans f.rows,
    fun hs v hv => (h.extends.agrees hs v hv).trans (f.agrees (h.fits hs) v (h.extends.inBounds hv))⟩

theorem compress_extends (s : Build) (iv : State) (input : Vector Bit 512)
    (hiv : WordsInBounds s iv) (hin : ∀ i : Fin 512, input[i].InBounds s) :
    s.Extends ((compress iv input).run s).2 :=
  compression_extends s iv (inputWords input) hiv (inputWords_inBounds s input hin)

theorem compress_inBounds (s : Build) (iv : State) (input : Vector Bit 512)
    (hiv : WordsInBounds s iv) (hin : ∀ i : Fin 512, input[i].InBounds s) :
    WordsInBounds ((compress iv input).run s).2 ((compress iv input).run s).1 := by
  let m := network iv (inputWords input)
  rw [compress, compressWords, run_apply]
  exact words_inBounds_mono
    (compression_checked s MultiEq.empty iv (inputWords input) hiv (inputWords_inBounds s input hin)).resultBounds
    (flush_extends (exec m s MultiEq.empty).2 (exec m s MultiEq.empty).1.2)

/-- The selected compression interprets every satisfying valuation and constructs
    the satisfying extension from arbitrary valid input bits. Its postcondition
    is the existing FIPS compression, not the result of a hash oracle. -/
theorem compress_verified (s : Build) (hw : s.system.WellFormed) (iv : State) (input : Vector Bit 512)
    (hiv : WordsInBounds s iv) (hin : ∀ i : Fin 512, input[i].InBounds s) :
    Program.Verified s (compress iv input)
      (fun g => WordsValid g iv ∧ ∀ i : Fin 512, input[i].Valid g)
      (fun out g => WordsValid g out ∧ wordsRead g out =
        Spec.compress (wordsRead g iv) (Spec.blockOfBits (input.toList.map (Bit.read g)))) :=
  (MultiEq.run_verified hw
    (compression_checked s MultiEq.empty iv (inputWords input) hiv (inputWords_inBounds s input hin)).verified).mono
      (fun g h => ⟨h.1, inputWords_valid g input h.2⟩)
      (fun _ g h => ⟨h.1, h.2.trans (congrArg (Spec.compress (wordsRead g iv)) (inputWords_read g input))⟩)

end Zcash.Pools.Sprout.Circuit.Sha256
