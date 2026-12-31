module

public import Zcash.Pools.Sprout.Circuit.HashModel
public import Zcash.Pools.Sprout.Circuit.Sha256

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

/-- The first block contains only message bits. -/
def noteBlock0 (input : Vector Bit 840) : Vector Bit 512 :=
  ⟨(input.toArray.extract 0 512), by simp⟩

/-- The second block contains the remaining message bits and fixed padding. -/
def noteBlock1 (input : Vector Bit 840) : Vector Bit 512 :=
  ⟨(input.toArray.extract 512 840) ++ (noteShaSuffix.map Bit.literal).toArray, by simp⟩

theorem noteBlock0_preserves (input : Vector Bit 840) {P : Bit → Prop}
    (h : ∀ i : Fin 840, P input[i]) : ∀ i : Fin 512, P (noteBlock0 input)[i] := by
  intro i
  simpa [noteBlock0] using h ⟨i.val, by omega⟩

theorem noteBlock1_preserves (input : Vector Bit 840) {P : Bit → Prop}
    (h : ∀ i : Fin 840, P input[i]) (hl : ∀ b, P (.literal b)) :
    ∀ i : Fin 512, P (noteBlock1 input)[i] := by
  intro i
  have hsize : (input.toArray.extract 512 840).size = 328 := by simp
  simp only [noteBlock1, Fin.getElem_fin, Vector.getElem_mk]
  by_cases hi : i.val < 328
  · have hi' : i.val < (input.toArray.extract 512 840).size := by simpa only [hsize] using hi
    rw [Array.getElem_append_left hi', Array.getElem_extract, Vector.getElem_toArray]
    exact h ⟨512 + i.val, by omega⟩
  · have hi' : (input.toArray.extract 512 840).size ≤ i.val := by omega
    rw [Array.getElem_append_right hi', List.getElem_toArray, List.getElem_map]
    exact hl _

theorem noteBlock0_read (get : Lookup) (input : Vector Bit 840) :
    (noteBlock0 input).toList.map (Bit.read get) = (input.toList.map (Bit.read get)).take 512 := by
  simp [noteBlock0, List.extract_eq_take_drop, Vector.toList_toArray]

theorem noteBlock1_read (get : Lookup) (input : Vector Bit 840) :
    (noteBlock1 input).toList.map (Bit.read get) =
      (input.toList.map (Bit.read get)).drop 512 ++ noteShaSuffix := by
  simp only [noteBlock1, Vector.toList_mk, Array.toList_append, Array.toList_extract,
    Vector.toList_toArray, List.extract_eq_take_drop, List.map_append,
    List.map_map]
  have hlen : (input.toList.drop 512).length ≤ 840 - 512 := by simp
  rw [List.take_of_length_le hlen]
  simp [Function.comp_def, Bit.read]

/-- The historical one-block entry point for PRFs and Merkle nodes. It does
    not append a pad bit or length field, and always starts at the SHA IV. -/
def sha256Block (input : Vector Bit 512) : Program (Vector Bit 256) := do
  let state ← Sha256.compress Sha256.iv input
  pure (Sha256.outputBits state)

/-- The historical full SHA entry point at the note's 840-bit message width.
    The second block consumes the first compression's feed-forward state but
    starts a fresh MultiEq scope. -/
def sha256Note (input : Vector Bit 840) : Program (Vector Bit 256) := do
  let state ← Sha256.compress Sha256.iv (noteBlock0 input)
  let state ← Sha256.compress state (noteBlock1 input)
  pure (Sha256.outputBits state)

end Zcash.Pools.Sprout.Circuit
