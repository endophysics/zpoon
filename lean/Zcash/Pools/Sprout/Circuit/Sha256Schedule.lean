module

public import Zcash.Pools.Sprout.Circuit.Sha256Checks

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips
open MultiEq (exec)

set_option allowUnsafeReducibility true in
attribute [local irreducible] MultiEq.exec UInt32.addmany xor3 Array.toList

private theorem scheduleStep_checked (s : Build) (q : MultiEq) (i : Nat) (hi : i < 48)
    (w : Schedule) (hw : WordsInBounds s w) :
    Checked s q (scheduleStep i hi w) WordsInBounds
      (fun g => WordsValid g w) (fun out g => WordsValid g out)
      (fun out g => wordsRead g out = Spec.scheduleStep i hi (wordsRead g w)) := by
  let j := i + 16
  let x := w[j - 15]'(by dsimp [j]; omega)
  let y := w[j - 2]'(by dsimp [j]; omega)
  let u := w[j - 16]'(by dsimp [j]; omega)
  let v := w[j - 7]'(by dsimp [j]; omega)
  have bx : x.InBounds s := hw ⟨j - 15, by dsimp [j]; omega⟩
  have by' : y.InBounds s := hw ⟨j - 2, by dsimp [j]; omega⟩
  let X := xor3 (x.rotr 7) (x.rotr 18) (x.shr 3)
  let first0 := (xor3_checked s q (x.rotr 7) (x.rotr 18) (x.shr 3)
    (UInt32.inBounds_rotr _ _ _ bx) (UInt32.inBounds_rotr _ _ _ bx)
    (UInt32.inBounds_shr _ _ _ bx)).frame (fun _ _ h => wordsValid_agrees h hw)
  have first : Checked s q X UInt32.InBounds (fun g => WordsValid g w)
      (fun a g => a.Valid g ∧ WordsValid g w) (fun a g => a.read g = Spec.σ0 (x.read g)) := by
    refine first0.adjust (fun _ _ h => h) ?_ (fun _ _ h => h) ?_
    · intro g h
      have hx := h ⟨j - 15, by dsimp [j]; omega⟩
      exact ⟨⟨⟨UInt32.valid_rotr _ _ _ hx, UInt32.valid_rotr _ _ _ hx⟩,
        UInt32.valid_shr _ _ _ hx⟩, h⟩
    · intro a g _ h
      simpa [Spec.σ0] using h
  generalize runX : exec X s q = resultX
  rcases resultX with ⟨⟨a, r⟩, t⟩
  obtain ⟨ba, et⟩ := first.transition runX
  have wt : WordsInBounds t w := words_inBounds_mono hw et
  have yt : y.InBounds t := word_inBounds_mono by' et
  let Y := xor3 (y.rotr 17) (y.rotr 19) (y.shr 10)
  let second0 := (xor3_checked t r (y.rotr 17) (y.rotr 19) (y.shr 10)
    (UInt32.inBounds_rotr _ _ _ yt) (UInt32.inBounds_rotr _ _ _ yt)
    (UInt32.inBounds_shr _ _ _ yt)).frame (ctx := fun g => a.Valid g ∧ WordsValid g w)
      (fun _ _ h hv => ⟨word_valid_agrees h ba hv.1, wordsValid_agrees h wt hv.2⟩)
  have second : Checked t r Y UInt32.InBounds (fun g => a.Valid g ∧ WordsValid g w)
      (fun b g => b.Valid g ∧ a.Valid g ∧ WordsValid g w)
      (fun b g => b.read g = Spec.σ1 (y.read g)) := by
    refine second0.adjust (fun _ _ h => h) ?_ (fun _ _ h => h) ?_
    · intro g h
      have hy := h.2 ⟨j - 2, by dsimp [j]; omega⟩
      exact ⟨⟨⟨UInt32.valid_rotr _ _ _ hy, UInt32.valid_rotr _ _ _ hy⟩,
        UInt32.valid_shr _ _ _ hy⟩, h⟩
    · intro b g _ h
      simpa [Spec.σ1] using h
  generalize runY : exec Y t r = resultY
  rcases resultY with ⟨⟨b, r'⟩, t'⟩
  obtain ⟨bb, et'⟩ := second.transition runY
  have ba' : a.InBounds t' := word_inBounds_mono ba et'
  have wt' : WordsInBounds t' w := words_inBounds_mono wt et'
  have sumBounds : ListInBounds t' [u, a, v, b] := by
    intro word hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact wt' ⟨j - 16, by dsimp [j]; omega⟩
    · exact ba'
    · exact wt' ⟨j - 7, by dsimp [j]; omega⟩
    · exact bb
  let sum0 := (add_checked t' r' [u, a, v, b] (by simp) (by simp) sumBounds).frame
    (fun _ _ h => wordsValid_agrees h wt')
  have sum : Checked t' r' (UInt32.addmany [u, a, v, b] (by simp) (by simp)) UInt32.InBounds
      (fun g => b.Valid g ∧ a.Valid g ∧ WordsValid g w) (fun z g => z.Valid g ∧ WordsValid g w)
      (fun z g => z.read g = wordSum g [u, a, v, b]) := by
    refine sum0.adjust (fun _ _ h => h) ?_ (fun _ _ h => h) (fun _ _ _ h => h)
    intro g hv
    refine ⟨?_, hv.2.2⟩
    intro word hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hv.2.2 ⟨j - 16, by dsimp [j]; omega⟩
    · exact hv.2.1
    · exact hv.2.2 ⟨j - 7, by dsimp [j]; omega⟩
    · exact hv.1
  generalize runSum : exec (UInt32.addmany [u, a, v, b] (by simp) (by simp)) t' r' = resultSum
  rcases resultSum with ⟨⟨z, r''⟩, t''⟩
  obtain ⟨bz, et''⟩ := sum.transition runSum
  unfold scheduleStep
  refine first.bind_exec runX (second.bind_exec runY (sum.bind_exec runSum ?_ ?_) ?_) ?_
  · apply Checked.pure (wordsInBounds_set (words_inBounds_mono wt' et'') bz)
    intro g hz
    refine ⟨wordsValid_set hz.2 hz.1, ?_⟩
    intro eqSum eqB eqA
    rw [wordsRead_set, Spec.scheduleStep]
    congr 1
    simp only [wordsRead, Vector.getElem_map, eqSum, wordSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eqA, eqB]
    dsimp [x, y, u, v, j]
    ac_rfl
  · exact wordSem_frame bz fun g h ag =>
      wordSum_agrees ag (listInBounds_mono sumBounds et'')
  · exact wordSem_frame bb fun g h ag => by
      rw [word_read_agrees ag (word_inBounds_mono yt et')]
  · exact wordSem_frame ba fun g h ag => by
      rw [word_read_agrees ag (word_inBounds_mono bx et)]

private def scheduleAt (n : Nat) (input : Vector Spec.Word 16) : Vector Spec.Word 64 :=
  Nat.fold n (fun i _ w => if hi : i < 48 then Spec.scheduleStep i hi w else w)
    (Spec.scheduleInit input)

private theorem scheduleAt_full (x : Vector Spec.Word 16) : scheduleAt 48 x = Spec.schedule x := by
  unfold scheduleAt Spec.schedule
  congr 1
  funext i h w
  simp [h]

theorem schedule_checked (s : Build) (q : MultiEq) (input : Vector UInt32 16)
    (hb : WordsInBounds s input) :
    Checked s q (schedule input) WordsInBounds (fun g => WordsValid g input)
      (fun out g => WordsValid g out)
      (fun out g => wordsRead g out = Spec.schedule (wordsRead g input)) := by
  have fold : Checked s q (schedule input) WordsInBounds
      (fun g => WordsValid g (scheduleInit input)) (fun out g => WordsValid g out)
      (fun out g => wordsRead g out = scheduleAt 48 (wordsRead g input)) := by
    unfold schedule
    refine Checked.fold (s := s) (q := q) (n := 48) (init := scheduleInit input)
      (step := scheduleStep) (bounds := WordsInBounds)
      (sem := fun i out g => wordsRead g out = scheduleAt i (wordsRead g input))
      (good := fun _ out g => WordsValid g out) (scheduleInit_inBounds s input hb) ?_ ?_ ?_
    · intro g _
      rw [scheduleAt, Nat.fold_zero]
      exact scheduleInit_read _ _
    · intro i hi t r a _ ha
      refine (scheduleStep_checked t r i hi a ha).adjust (fun _ _ h => h)
        (fun _ h => h) (fun _ _ h => h) ?_
      intro b g _ hs ha'
      rw [scheduleAt, Nat.fold_succ, dite_eq_left hi]
      simpa [scheduleAt, ha'] using hs
    · intro i t a he ha g h ag hm
      have ag' : s.Agrees g h := fun v hv => ag v (he.inBounds hv)
      rw [← words_read_agree ag ha, ← words_read_agree ag' hb]
      exact hm
  exact fold.adjust (fun _ _ h => h) (fun g h => scheduleInit_valid g input h)
    (fun _ _ h => h) (fun _ _ _ h => h.trans (scheduleAt_full _))

end Zcash.Pools.Sprout.Circuit.Sha256
