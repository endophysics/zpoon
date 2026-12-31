module

public import Zcash.Pools.Sprout.Circuit.WordCore
public import Zcash.Primitives.Sha256.Fips.Spec

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips

abbrev Schedule := Vector UInt32 64
abbrev State := Vector UInt32 8

/-- Read words in the archived `input.chunks(32).map(from_bits_be)` order. -/
def inputWords (input : Vector Bit 512) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => UInt32.fromBitsBE
    (Vector.ofFn fun j : Fin 32 => input[32 * i.val + j.val]'(by omega))

def scheduleInit (block : Vector UInt32 16) : Schedule :=
  Vector.ofFn fun i => if h : i.val < 16 then block[i.val] else UInt32.constant 0

def iv : State := Spec.H0.map UInt32.constant

def outputBits (s : State) : Vector Bit 256 :=
  Vector.ofFn fun i : Fin 256 =>
    let x := s[i.val / 32]'(by omega)
    (x.toBitsBE)[i.val % 32]'(Nat.mod_lt _ (by decide))

abbrev WordsValid (get : Lookup) (ws : Vector UInt32 n) : Prop :=
  ∀ i : Fin n, ws[i].Valid get

abbrev WordsInBounds (s : Build) (ws : Vector UInt32 n) : Prop :=
  ∀ i : Fin n, ws[i].InBounds s

def wordsRead (get : Lookup) (ws : Vector UInt32 n) : Vector Spec.Word n :=
  ws.map (UInt32.read get)

@[simp] theorem wordsRead_get (get : Lookup) (ws : Vector UInt32 n) (i : Fin n) :
    (wordsRead get ws)[i] = ws[i].read get := by simp [wordsRead]

theorem word_inBounds_mono {s t : Build} {w : UInt32} (hw : w.InBounds s)
    (hst : s.Extends t) : w.InBounds t := UInt32.inBounds_mono hw hst

theorem words_inBounds_mono {s t : Build} {ws : Vector UInt32 n}
    (hw : WordsInBounds s ws) (hst : s.Extends t) : WordsInBounds t ws :=
  fun i => word_inBounds_mono (hw i) hst

theorem word_read_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {w : UInt32} (bounds : w.InBounds s) : w.read g = w.read h :=
  UInt32.read_agrees agree bounds

theorem words_read_agree {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {ws : Vector UInt32 n} (bounds : WordsInBounds s ws) : wordsRead g ws = wordsRead h ws := by
  apply Vector.ext
  intro i hi
  simpa only [wordsRead, Vector.getElem_map, Fin.getElem_fin, Fin.val_mk]
    using word_read_agrees agree (bounds ⟨i, hi⟩)

theorem get_bitsOfNat (n k j : Nat) (hj : j < k) :
    (Spec.bitsOfNat k n)[j]'(by simpa using hj) = n.testBit (k - 1 - j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [Spec.bitsOfNat]
    | succ j =>
      simpa only [Spec.bitsOfNat, List.getElem_cons_succ,
        show k + 1 - 1 - (j + 1) = k - 1 - j by omega] using ih j (by omega)

@[simp] theorem iv_valid (get : Lookup) : WordsValid get iv := by
  intro i
  simp [iv]

@[simp] theorem iv_inBounds (s : Build) : WordsInBounds s iv := by
  intro i
  simp [iv]

@[simp] theorem iv_read (get : Lookup) : wordsRead get iv = Spec.H0 := by
  apply Vector.ext
  intro i hi
  simp [wordsRead, iv]

private def wordBits (w : Spec.Word) : Vector Bool 32 :=
  ⟨(Spec.bitsOfWord w).toArray, by simp⟩

private theorem wordBits_get (w : Spec.Word) (i : Nat) (hi : i < 32) :
    (wordBits w)[i] = w.getLsbD (31 - i) := by
  simp only [wordBits, Vector.getElem_mk, List.getElem_toArray]
  simpa only [Spec.bitsOfWord, BitVec.testBit_toNat] using get_bitsOfNat w.toNat 32 i hi

private theorem bitsOfWords_eq (ws : Vector Spec.Word 8) :
    (ws.flatMap wordBits).toList = Spec.bitsOfWords ws := by
  have hw : ws.toList = (List.finRange 8).map (fun i => ws[i]) := by
    apply List.ext_getElem <;> simp
  change (ws.flatMap wordBits).toArray.toList = _
  rw [← Vector.flatMap_toArray, Array.toList_flatMap, Vector.toList_toArray,
    hw, List.flatMap_map]
  rfl

/-- The allocated feed-forward state is read in word order, MSB first within each word. -/
theorem outputBits_read (get : Lookup) (ws : State) :
    (outputBits ws).toList.map (Bit.read get) = Spec.bitsOfWords (wordsRead get ws) := by
  rw [← bitsOfWords_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < 256 := by simpa using hi
    have hd : i / 32 < 8 := by omega
    simpa only [List.getElem_map, Vector.getElem_toList, outputBits, Vector.getElem_ofFn,
      Vector.getElem_flatMap, wordBits_get, wordsRead, Vector.getElem_map, Fin.val_mk, Fin.getElem_fin]
      using UInt32.read_toBitsBE get ws[i / 32] ⟨i % 32, Nat.mod_lt _ (by decide)⟩

theorem outputBits_valid (get : Lookup) (ws : State) (hw : WordsValid get ws) :
    ∀ i : Fin 256, (outputBits ws)[i].Valid get := by
  intro i
  have hi : i.val / 32 < 8 := by omega
  simpa only [outputBits, Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_mk]
    using UInt32.valid_toBitsBE get ws[i.val / 32] (hw ⟨_, hi⟩)
      ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩

theorem outputBits_inBounds (s : Build) (ws : State) (hw : WordsInBounds s ws) :
    ∀ i : Fin 256, (outputBits ws)[i].InBounds s := by
  intro i
  have hi : i.val / 32 < 8 := by omega
  simpa only [outputBits, Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_mk]
    using UInt32.inBounds_toBitsBE s ws[i.val / 32] (hw ⟨_, hi⟩)
      ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩

private theorem read_wordOfBits (get : Lookup) (bits : Vector Bit 32) :
    (UInt32.fromBitsBE bits).read get = Spec.wordOfBits (bits.toList.map (Bit.read get)) := by
  let bs := bits.toList.map (Bit.read get)
  have len : bs.length = 32 := by simp [bs]
  have repr : Spec.bitsOfWord (Spec.wordOfBits bs) = bs := by
    rw [Spec.wordOfBits, Spec.bitsOfWord_ofNat, ← len, Spec.bitsOfNat_natOfBits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have j : 31 - i < 32 := by omega
  have hb : (Spec.bitsOfWord (Spec.wordOfBits bs))[31 - i]'(by simpa using j) =
      (Spec.wordOfBits bs).getLsbD i := by
    simpa only [Spec.bitsOfWord, show 32 - 1 - (31 - i) = i by omega, BitVec.testBit_toNat]
      using get_bitsOfNat (Spec.wordOfBits bs).toNat 32 (31 - i) j
  have he := List.getElem_of_eq repr (i := 31 - i) (by simpa using j)
  rw [UInt32.read_fromBitsBE get bits ⟨i, hi⟩]
  simpa only [bs, List.getElem_map, Vector.getElem_toList] using he.symm.trans hb

theorem inputWords_valid (get : Lookup) (input : Vector Bit 512)
    (h : ∀ i : Fin 512, input[i].Valid get) : WordsValid get (inputWords input) := by
  intro i
  simp only [inputWords, Fin.getElem_fin, Vector.getElem_ofFn]
  apply UInt32.valid_fromBitsBE
  intro j
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_mk]
    using h ⟨32 * i.val + j.val, by omega⟩

theorem inputWords_inBounds (s : Build) (input : Vector Bit 512)
    (h : ∀ i : Fin 512, input[i].InBounds s) : WordsInBounds s (inputWords input) := by
  intro i j
  simpa only [inputWords, UInt32.fromBitsBE, Fin.getElem_fin, Vector.getElem_ofFn,
    Vector.getElem_reverse, Fin.val_mk] using h ⟨32 * i.val + (31 - j.val), by omega⟩

theorem inputWords_read (get : Lookup) (input : Vector Bit 512) :
    wordsRead get (inputWords input) = Spec.blockOfBits (input.toList.map (Bit.read get)) := by
  apply Vector.ext
  intro i hi
  simp only [wordsRead, Vector.getElem_map, inputWords, Vector.getElem_ofFn,
    read_wordOfBits, Spec.blockOfBits, Vec.getElem_ofFn]
  apply congrArg Spec.wordOfBits
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show 32 ≤ 512 - 32 * i by omega)]
  · intro j hj hk
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn,
      List.getElem_take, List.getElem_drop]

theorem scheduleInit_valid (get : Lookup) (input : Vector UInt32 16)
    (h : WordsValid get input) : WordsValid get (scheduleInit input) := by
  intro i
  simp only [scheduleInit, Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact h ⟨_, ‹_›⟩
  · exact UInt32.valid_constant _ _

theorem scheduleInit_inBounds (s : Build) (input : Vector UInt32 16)
    (h : WordsInBounds s input) : WordsInBounds s (scheduleInit input) := by
  intro i
  simp only [scheduleInit, Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact h ⟨_, ‹_›⟩
  · intro j
    simp [UInt32.constant]

theorem scheduleInit_read (get : Lookup) (input : Vector UInt32 16) :
    wordsRead get (scheduleInit input) = Spec.scheduleInit (wordsRead get input) := by
  apply Vector.ext
  intro i hi
  simp only [wordsRead, Vector.getElem_map, scheduleInit, Vector.getElem_ofFn,
    Spec.scheduleInit, Vec.getElem_ofFn]
  split <;> simp [*]

@[simp] theorem wordsRead_set (get : Lookup) (ws : Vector UInt32 n) (i : Nat)
    (w : UInt32) (hi : i < n) :
    wordsRead get (ws.set i w hi) = (wordsRead get ws).set i (w.read get) hi := by
  simp [wordsRead, Vector.map_set]

theorem wordsValid_set {get : Lookup} {ws : Vector UInt32 n} {i : Nat} {w : UInt32}
    {hi : i < n} (hs : WordsValid get ws) (hw : w.Valid get) : WordsValid get (ws.set i w hi) := by
  intro j
  by_cases h : j.val = i
  · simpa [Vector.getElem_set, h] using hw
  · simpa [Vector.getElem_set, h, Ne.symm h] using hs j

theorem wordsInBounds_set {s : Build} {ws : Vector UInt32 n} {i : Nat} {w : UInt32}
    {hi : i < n} (hs : WordsInBounds s ws) (hw : w.InBounds s) : WordsInBounds s (ws.set i w hi) := by
  intro j
  by_cases h : j.val = i
  · simpa [Vector.getElem_set, h] using hw
  · simpa [Vector.getElem_set, h, Ne.symm h] using hs j

end Zcash.Pools.Sprout.Circuit.Sha256
