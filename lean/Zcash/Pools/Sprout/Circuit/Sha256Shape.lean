module

public import Zcash.Pools.Sprout.Circuit.Hash
import Zcash.Pools.Sprout.Circuit.AddShape

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

namespace Sha256

private def Stable (p : MultiEq.Program α) : Prop :=
  MultiEq.ShapeEq p p ∧ ∀ s q, (MultiEq.exec p s q).2.primaryCount = s.primaryCount

namespace Stable

private theorem pure (a : α) : Stable (Pure.pure a) :=
  ⟨MultiEq.ShapeEq.pure a, fun _ _ => rfl⟩

private theorem bind {p : MultiEq.Program α} {k : α → MultiEq.Program β}
    (h : Stable p) (hk : ∀ a, Stable (k a)) : Stable (p >>= k) := by
  refine ⟨h.1.bind (fun a => (hk a).1), ?_⟩
  intro s q
  simp only [MultiEq.exec_bind]
  exact ((hk _).2 _ _).trans (h.2 s q)

private theorem lift {p : Program α} (shape : Program.ShapeEq p p)
    (count : ∀ s, (p.run s).2.primaryCount = s.primaryCount) : Stable (MultiEq.lift p) :=
  ⟨MultiEq.ShapeEq.lift shape, fun s _ => count s⟩

private theorem addmany (xs : List UInt32) (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) :
    Stable (UInt32.addmany xs hmin hmax) :=
  ⟨UInt32.addmany_shape xs hmin hmax, fun s q => UInt32.addmany_primaryCount s q xs hmin hmax⟩

private theorem run {p : MultiEq.Program α} (h : Stable p) :
    Program.ShapeEq (MultiEq.run p) (MultiEq.run p) ∧
      ∀ s, ((MultiEq.run p).run s).2.primaryCount = s.primaryCount :=
  ⟨MultiEq.ShapeEq.run h.1, MultiEq.run_primaryCount h.2⟩

end Stable

private theorem fold_stable {α : Type} (n : Nat)
    (step : (i : Nat) → i < n → α → MultiEq.Program α) (start : MultiEq.Program α)
    (hstart : Stable start) (hstep : ∀ i hi a, Stable (step i hi a)) :
    Stable (Nat.fold n (fun i hi p => p >>= step i hi) start) := by
  induction n with
  | zero => simpa only [Nat.fold_zero] using hstart
  | succ n ih =>
    simp only [Nat.fold_succ]
    apply Stable.bind
    · exact ih (fun i hi => step i (by omega)) (fun i hi a => hstep i (by omega) a)
    · exact hstep n (Nat.lt_succ_self n)

private theorem xor3_stable (x y z : UInt32) : Stable (xor3 x y z) := by
  unfold xor3
  exact (Stable.lift (UInt32.xor_shape x y) (fun s => UInt32.xor_primaryCount s x y)).bind
    fun r => Stable.lift (UInt32.xor_shape r z) (fun s => UInt32.xor_primaryCount s r z)

private theorem scheduleStep_stable (t : Nat) (ht : t < 48) (w : Schedule) :
    Stable (scheduleStep t ht w) := by
  unfold scheduleStep
  apply Stable.bind (xor3_stable _ _ _)
  intro s0
  apply Stable.bind (xor3_stable _ _ _)
  intro s1
  apply Stable.bind (Stable.addmany _ _ _)
  intro v
  exact Stable.pure _

private theorem schedule_stable (block : Vector UInt32 16) : Stable (schedule block) := by
  unfold schedule
  exact fold_stable 48 scheduleStep _ (Stable.pure _) scheduleStep_stable

private theorem pending_compute_stable (pending : Pending n) (extra : List UInt32)
    (hn : 2 ≤ n) (cap : n + extra.length ≤ 10) : Stable (pending.compute extra hn cap) := by
  cases pending with
  | concrete w => exact Stable.pure w
  | deferred xs =>
    exact Stable.addmany (xs.toList ++ extra) (by simp; omega) (by simpa using cap)

private theorem roundPart_stable (x : Pending n) (hn : 2 ≤ n) (hn' : n ≤ 10)
    (r₁ r₂ r₃ : Nat) (gate : UInt32 → UInt32 → UInt32 → Program UInt32)
    (y z : UInt32) (hgate : ∀ a, Program.ShapeEq (gate a y z) (gate a y z) ∧
      ∀ s, ((gate a y z).run s).2.primaryCount = s.primaryCount) :
    Stable (roundPart x hn hn' r₁ r₂ r₃ gate y z) := by
  unfold roundPart
  apply Stable.bind (pending_compute_stable _ _ _ _)
  intro a
  apply Stable.bind (xor3_stable _ _ _)
  intro sigma
  apply Stable.bind (Stable.lift (hgate a).1 (hgate a).2)
  intro b
  exact Stable.pure _

private theorem round_stable (w : Schedule) (i : Nat) (hi : i < 64) (s : Working) :
    Stable (round w i hi s) := by
  unfold round
  apply Stable.bind
  · exact roundPart_stable _ _ _ _ _ _ _ _ _ fun a =>
      ⟨UInt32.shaCh_shape a _ _, fun build => UInt32.shaCh_primaryCount build a _ _⟩
  · rintro ⟨e, s1, ch⟩
    apply Stable.bind
    · exact roundPart_stable _ _ _ _ _ _ _ _ _ fun a =>
        ⟨UInt32.shaMaj_shape a _ _, fun build => UInt32.shaMaj_primaryCount build a _ _⟩
    · rintro ⟨a, s0, maj⟩
      exact Stable.pure _

private theorem rounds_stable (w : Schedule) (iv : State) : Stable (rounds w iv) := by
  unfold rounds
  exact fold_stable 64 (round w) _ (Stable.pure _) (round_stable w)

private theorem finishWord_stable (iv : State) (s : Working) (i : Fin 8) :
    Stable (finishWord iv s i) := by
  simp only [finishWord]
  split
  · exact pending_compute_stable _ _ _ _
  · exact Stable.addmany _ _ _
  · exact Stable.addmany _ _ _
  · exact Stable.addmany _ _ _
  · exact pending_compute_stable _ _ _ _
  · exact Stable.addmany _ _ _
  · exact Stable.addmany _ _ _
  · exact Stable.addmany _ _ _

private theorem finish_stable (iv : State) (s : Working) : Stable (finish iv s) := by
  unfold finish
  apply fold_stable
  · exact Stable.pure _
  · intro i hi out
    exact (finishWord_stable iv s ⟨i, hi⟩).bind fun word => Stable.pure _

private theorem compressWords_stable (iv : State) (input : Vector UInt32 16) :
    Program.ShapeEq (compressWords iv input) (compressWords iv input) ∧
      ∀ s, ((compressWords iv input).run s).2.primaryCount = s.primaryCount := by
  unfold compressWords network
  exact Stable.run <| (schedule_stable input).bind fun w =>
    (rounds_stable w iv).bind fun s => finish_stable iv s

/-- With fixed circuit word expressions, compression returns identical output
    expressions and preserves exact row and wire-count equality across builds,
    irrespective of the recorded assignment callbacks. This includes the
    final flush of the common pending equality lanes. -/
theorem compressWords_shape (iv : State) (input : Vector UInt32 16) :
    Program.ShapeEq (compressWords iv input) (compressWords iv input) :=
  (compressWords_stable iv input).1

/-- Input word formation only rearranges the given circuit bit expressions. -/
theorem compress_shape (iv : State) (input : Vector Bit 512) :
    Program.ShapeEq (compress iv input) (compress iv input) :=
  compressWords_shape iv (inputWords input)

private theorem compress_primaryCount (s : Build) (iv : State) (input : Vector Bit 512) :
    ((compress iv input).run s).2.primaryCount = s.primaryCount :=
  (compressWords_stable iv (inputWords input)).2 s

end Sha256

/-- One-block SHA synthesis is independent of the recorded assignments. -/
theorem sha256Block_shape (input : Vector Bit 512) :
    Program.ShapeEq (sha256Block input) (sha256Block input) := by
  unfold sha256Block
  exact (Sha256.compress_shape _ _).bind fun s => Program.ShapeEq.pure _

/-- The note's two SHA compressions use the same intermediate circuit word
    expressions and finish with the same ordered rows in both builds. -/
theorem sha256Note_shape (input : Vector Bit 840) :
    Program.ShapeEq (sha256Note input) (sha256Note input) := by
  unfold sha256Note
  exact (Sha256.compress_shape _ _).bind fun iv =>
    (Sha256.compress_shape iv _).bind fun s => Program.ShapeEq.pure _

/-- Single-block hashing allocates only auxiliary wires. -/
theorem sha256Block_primaryCount (s : Build) (input : Vector Bit 512) :
    ((sha256Block input).run s).2.primaryCount = s.primaryCount := by
  simp only [sha256Block, Program.run_bind, Program.run_pure, Sha256.compress_primaryCount]

/-- Neither compression in a note commitment allocates primary wires. -/
theorem sha256Note_primaryCount (s : Build) (input : Vector Bit 840) :
    ((sha256Note input).run s).2.primaryCount = s.primaryCount := by
  simp only [sha256Note, Program.run_bind, Program.run_pure, Sha256.compress_primaryCount]

end Zcash.Pools.Sprout.Circuit
