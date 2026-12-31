module

public import Zcash.Pools.Sprout.Circuit.Hash
public import Zcash.Pools.Sprout.Circuit.Sha256Proofs
public import Zcash.Pools.Sprout.Circuit.Sha256Shape

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Primitives.Sha256.Fips

open Sha256

private theorem bits_read_agree {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {bits : Vector Bit n} (hb : ∀ i : Fin n, bits[i].InBounds s) :
    bits.toList.map (Bit.read get) = bits.toList.map (Bit.read other) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa only [List.getElem_map, Vector.getElem_toList, Fin.getElem_fin, Fin.val_mk] using
      Bit.read_agrees h (hb ⟨i, by simpa using hi⟩)

private theorem noteBlock1_inBounds {s : Build} {input : Vector Bit 840}
    (hin : ∀ i : Fin 840, input[i].InBounds s) : ∀ i : Fin 512, (noteBlock1 input)[i].InBounds s := by
  have hl (b : Bool) : Bit.InBounds s (.literal b) := by simp
  with_reducible exact noteBlock1_preserves input (P := Bit.InBounds s) hin hl

/-- The PRF/Merkle entry point is exactly one unpadded compression from the SHA IV. -/
theorem sha256Block_verified (s : Build) (hw : s.system.WellFormed) (input : Vector Bit 512)
    (hin : ∀ i : Fin 512, input[i].InBounds s) :
    Program.Verified s (sha256Block input) (fun get => ∀ i : Fin 512, input[i].Valid get)
      (fun out get => (∀ i : Fin 256, out[i].Valid get) ∧
        out.toList.map (Bit.read get) =
          Spec.bitsOfWords (Spec.compress Spec.H0 (Spec.blockOfBits (input.toList.map (Bit.read get))))) := by
  unfold sha256Block
  refine ((compress_verified s hw iv input (iv_inBounds s) hin).bind
    (q := fun w => pure (outputBits w)) (Program.Verified.pure ?_)).mono
    (fun get hv => ⟨iv_valid get, hv⟩) (fun _ _ h => h)
  intro get ⟨hv, he⟩
  exact ⟨outputBits_valid get _ hv, by rw [outputBits_read, he, iv_read]⟩

theorem sha256Block_inBounds (s : Build) (input : Vector Bit 512)
    (hin : ∀ i : Fin 512, input[i].InBounds s) :
    ∀ i : Fin 256, Bit.InBounds ((sha256Block input).run s).2 ((sha256Block input).run s).1[i] := by
  intro i
  simp only [sha256Block, Program.run_bind, Program.run_pure]
  let r : State × Build := (compress iv input).run s
  have hb : WordsInBounds r.2 r.1 := compress_inBounds s iv input (iv_inBounds s) hin
  with_reducible exact outputBits_inBounds r.2 r.1 hb i

/-- The note entry point implements FIPS SHA-256 on its exact 840-bit message. -/
theorem sha256Note_verified (s : Build) (hw : s.system.WellFormed) (input : Vector Bit 840)
    (hin : ∀ i : Fin 840, input[i].InBounds s) :
    Program.Verified s (sha256Note input) (fun get => ∀ i : Fin 840, input[i].Valid get)
      (fun out get => (∀ i : Fin 256, out[i].Valid get) ∧
        out.toList.map (Bit.read get) = Spec.sha256 (input.toList.map (Bit.read get))) := by
  let p := compress iv (noteBlock0 input)
  let t := (p.run s).2
  let state := (p.run s).1
  have h0 := noteBlock0_preserves input (P := Bit.InBounds s) hin
  have h1 : ∀ i : Fin 512, Bit.InBounds s (noteBlock1 input)[i] := by
    with_reducible exact noteBlock1_inBounds (s := s) (input := input) hin
  have first := compress_verified s hw iv (noteBlock0 input) (iv_inBounds s) h0
  have hb : WordsInBounds t state := by
    with_reducible exact compress_inBounds s iv (noteBlock0 input) (iv_inBounds s) h0
  have h0' : ∀ i : Fin 512, (noteBlock0 input)[i].InBounds t :=
    fun i => (h0 i).mono first.extends
  have h1' (i : Fin 512) : Bit.InBounds t (noteBlock1 input)[i] := by
    with_reducible exact Bit.InBounds.mono (h1 i) first.extends
  have first' := first.frame (q := fun get => ∀ i : Fin 512, (noteBlock1 input)[i].Valid get)
    (fun _ _ ha hx i => by
      with_reducible exact (Bit.valid_agrees (b := (noteBlock1 input)[i]) ha (h1 i)).mp (hx i))
  unfold sha256Note
  refine (first'.bind (q := fun w => do
    let out ← compress w (noteBlock1 input)
    pure (outputBits out)) ?_).mono (fun get hv =>
    ⟨⟨iv_valid get, noteBlock0_preserves input (P := Bit.Valid get) hv⟩,
      noteBlock1_preserves input (P := Bit.Valid get) hv (Bit.literal_valid get)⟩)
    (fun _ _ h => h)
  with_reducible have second := compress_verified t (first.scoped hw) state (noteBlock1 input) hb h1'
  have second' := second.frame (q := fun get => wordsRead get state =
    Spec.compress (wordsRead get iv) (Spec.blockOfBits ((noteBlock0 input).toList.map (Bit.read get))))
    (fun _ _ ha hx => by
      rw [← words_read_agree ha hb, ← words_read_agree ha (iv_inBounds t), ← bits_read_agree ha h0']
      exact hx)
  refine (second'.bind (q := fun w => pure (outputBits w)) (Program.Verified.pure ?_)).mono
    (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ _ h => h)
  intro get ⟨⟨hv, hsecond⟩, hfirst⟩
  refine ⟨outputBits_valid get _ hv, ?_⟩
  rw [outputBits_read, hsecond, hfirst, iv_read, noteBlock0_read, noteBlock1_read]
  exact (noteShaTwoBlocks (input.toList.map (Bit.read get)) (by simp)).symm

theorem sha256Note_inBounds (s : Build) (input : Vector Bit 840)
    (hin : ∀ i : Fin 840, input[i].InBounds s) :
    ∀ i : Fin 256, Bit.InBounds ((sha256Note input).run s).2 ((sha256Note input).run s).1[i] := by
  let p := compress iv (noteBlock0 input)
  let t := (p.run s).2
  let state := (p.run s).1
  have h0 := noteBlock0_preserves input (P := Bit.InBounds s) hin
  have h1 : ∀ i : Fin 512, Bit.InBounds s (noteBlock1 input)[i] := by
    with_reducible exact noteBlock1_inBounds (s := s) (input := input) hin
  have hb : WordsInBounds t state := by
    with_reducible exact compress_inBounds s iv (noteBlock0 input) (iv_inBounds s) h0
  have he := compress_extends s iv (noteBlock0 input) (iv_inBounds s) h0
  have h1' (i : Fin 512) : Bit.InBounds t (noteBlock1 input)[i] := by
    with_reducible exact Bit.InBounds.mono (h1 i) he
  intro i
  simp only [sha256Note, Program.run_bind, Program.run_pure]
  let r : State × Build := (compress state (noteBlock1 input)).run t
  have hr : WordsInBounds r.2 r.1 := by
    with_reducible exact compress_inBounds t state (noteBlock1 input) hb h1'
  with_reducible exact outputBits_inBounds r.2 r.1 hr i

end Zcash.Pools.Sprout.Circuit
