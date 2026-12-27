module

public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Core
public import Zcash.Primitives.ChaCha20Poly1305.EthLib.FoundationProofs

/- Derived from ethereum/EthLib at f021f6b15d5730de7215e78652f6000f2efa8d66 (CC0-1.0).
   Source slices: Cryptography/Proofs/ChaCha20Poly1305{,/Rfc8439}.lean.
   See LICENSE-CC0 in this directory. -/

public section

open Zcash.Primitives.ChaCha20Poly1305.EthLib.Base (ceilDiv)

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib

/-- Encryption and decryption preserve the input length whenever the counter admits it. -/
theorem crypt_size (key : Key) (counter : UInt32) (nonce : Nonce) (input output : ByteArray)
    (h : crypt key counter nonce input = .ok output) : output.size = input.size := by
  unfold crypt at h
  split at h
  · contradiction
  · cases h
    exact Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray_size _ _

/-- Encryption returns a ciphertext of the plaintext's length. -/
theorem encrypt_size (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) (h : encrypt key nonce aad plaintext = .ok (ciphertext, tag)) :
    ciphertext.size = plaintext.size := by
  unfold encrypt at h
  cases hl : checkLengths aad.size plaintext.size with
  | error e => simp [hl, bind, Except.bind] at h
  | ok u =>
    cases hc : crypt key 1 nonce plaintext with
    | error e => simp [hl, hc, bind, Except.bind] at h
    | ok c =>
      simp only [hl, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      rw [← h.1]
      exact crypt_size _ _ _ _ _ hc

/-- A stream that would wrap the counter is refused. -/
theorem crypt_eq_error_of_counter_exhausted (key : Key) (counter : UInt32) (nonce : Nonce)
    (input : ByteArray) (h : counter.toNat + (ceilDiv input.size 64) > 2 ^ 32) :
    crypt key counter nonce input = .error (.counterExhausted counter.toNat input.size) := by
  simp only [crypt, h, ↓reduceIte]

/-- A wrong tag is refused before the cipher is run. -/
theorem decrypt_eq_error_of_tag_ne (key : Key) (nonce : Nonce)
    (aad ciphertext : ByteArray) (tag : Tag)
    (hlengths : checkLengths aad.size ciphertext.size = .ok ())
    (htag : poly1305 (poly1305Key key nonce) (macData aad ciphertext) ≠ tag) :
    decrypt key nonce aad ciphertext tag = .error .authenticationFailed := by
  simp only [decrypt, hlengths, ite_eq_right htag]
  rfl

/-- Running the cipher on its own output gives back the input, RFC 8439 §2.4.

The output has the length of the input, so it passes the same counter check. -/
theorem crypt_crypt (key : Key) (counter : UInt32) (nonce : Nonce) (input output : ByteArray)
    (h : crypt key counter nonce input = .ok output) :
    crypt key counter nonce output = .ok input := by
  unfold crypt at h ⊢
  split at h
  · contradiction
  · rename_i hc
    cases h
    rw [Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray_size, ite_eq_right hc,
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray_xorByteArray_cancel_right]

/-- Decryption of an honest ciphertext and tag returns the plaintext, RFC 8439 §2.8. -/
theorem decrypt_encrypt (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) (h : encrypt key nonce aad plaintext = .ok (ciphertext, tag)) :
    decrypt key nonce aad ciphertext tag = .ok plaintext := by
  unfold encrypt at h
  cases hl : checkLengths aad.size plaintext.size with
  | error e => simp [hl, bind, Except.bind] at h
  | ok u =>
    cases hc : crypt key 1 nonce plaintext with
    | error e => simp [hl, hc, bind, Except.bind] at h
    | ok c =>
      simp only [hl, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      -- The ciphertext has the length of the plaintext, so it passes the same length checks.
      have hs := crypt_size key 1 nonce plaintext c hc
      unfold decrypt
      rw [hs, hl]
      simp only [bind, Except.bind, ite_true]
      exact crypt_crypt key 1 nonce plaintext c hc

/-- An honest ciphertext decrypts under no tag other than the honest one, RFC 8439 §2.8. -/
theorem tag_eq_of_decrypt_eq_ok (key : Key) (nonce : Nonce)
    (aad plaintext ciphertext out : ByteArray) (tag tag' : Tag)
    (h : encrypt key nonce aad plaintext = .ok (ciphertext, tag))
    (h' : decrypt key nonce aad ciphertext tag' = .ok out) : tag' = tag := by
  unfold encrypt at h
  cases hl : checkLengths aad.size plaintext.size with
  | error e => simp [hl, bind, Except.bind] at h
  | ok u =>
    cases hc : crypt key 1 nonce plaintext with
    | error e => simp [hl, hc, bind, Except.bind] at h
    | ok c =>
      simp only [hl, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := crypt_size key 1 nonce plaintext c hc
      -- Decryption returns a plaintext only after its tag comparison succeeds.
      by_cases same : poly1305 (poly1305Key key nonce) (macData aad c) = tag'
      · exact same.symm
      · have hfail := decrypt_eq_error_of_tag_ne key nonce aad c tag' (by rw [hs, hl]) same
        rw [hfail] at h'
        exact absurd h' (by simp)

/-- Byte `i` of the serialized state is byte `i % 4` of word `i / 4`, RFC 8439 §2.3.

So the least significant byte of each word comes first, and a big-endian serialization fails it. -/
theorem getElem_serializeState (words : State) (i : Nat) (h : i < 64) :
    (serializeState words)[i]
      = UInt8.ofNat ((words[i / 4]'(by omega)).toNat / 256 ^ (i % 4)) := by
  simp only [serializeState, Vector.getElem_ofFn, Base.uint32Byte]
  apply UInt8.toNat.inj
  have h8 : (8 * (i % 4)) % 32 = 8 * (i % 4) := Nat.mod_eq_of_lt (by omega)
  simp [UInt32.toNat_shiftRight, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    UInt32.toNat_ofNat', h8, Nat.pow_mul]

/-- One more block appends the block whose counter is the initial counter plus their number. -/
private theorem keyStream_succ (key : Key) (counter : UInt32) (nonce : Nonce) (blocks : Nat) :
    keyStream key counter nonce (blocks + 1)
      = keyStream key counter nonce blocks
        ++ Base.bytesOfVector (block key (counter + UInt32.ofNat blocks) nonce) := by
  simp only [keyStream, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The keystream has 64 bytes for each block. -/
theorem size_keyStream (key : Key) (counter : UInt32) (nonce : Nonce) (blocks : Nat) :
    (keyStream key counter nonce blocks).size = 64 * blocks := by
  induction blocks with
  | zero => rfl
  | succ n ih =>
    rw [keyStream_succ, ByteArray.size_append, ih, Base.size_bytesOfVector]
    omega

/-- Byte `j` of the keystream is byte `j % 64` of the block at counter plus `j / 64`. -/
theorem byteAtOrZero_keyStream (key : Key) (counter : UInt32) (nonce : Nonce) (blocks j : Nat) :
    -- Byte `j` of the keystream of `blocks` blocks, read as zero past its end, is as follows.
    Base.byteAtOrZero (keyStream key counter nonce blocks) j
      -- Within the requested blocks, each block of 64 input bytes has its own counter.
      = if j < 64 * blocks then
          -- RFC 8439 §2.4 encrypts byte `j` with byte `j % 64` of the block at counter + `j / 64`.
          (block key (counter + UInt32.ofNat (j / 64)) nonce)[j % 64]'(Nat.mod_lt _ (by decide))
        -- Every byte past the requested blocks reads as zero.
        else 0 := by
  induction blocks with
  | zero => simp [keyStream, Base.byteAtOrZero_of_size_le]
  | succ n ih =>
    rw [keyStream_succ, Base.byteAtOrZero_append, size_keyStream, ih]
    by_cases hj : j < 64 * n
    · simp [hj, show j < 64 * (n + 1) by omega]
    · rcases (by omega : j / 64 = n ∨ 64 * (n + 1) ≤ j) with hq | hq
      · -- Byte `j` falls in the appended block, at offset `j % 64`.
        have hlt : j < 64 * (n + 1) := by omega
        have hm : j - 64 * n = j % 64 := by omega
        simp [hj, hlt, hq, Base.byteAtOrZero, hm, Base.bytesOfVector,
            ByteArray.getElem_eq_getElem_data]
        exact dite_eq_left (by omega)
      · simp [hj, show ¬j < 64 * (n + 1) by omega]
        exact Base.byteAtOrZero_of_size_le (by simp; omega)

/-- The cipher accepts exactly when the counter does not wrap, and then XORs in the keystream. -/
theorem crypt_eq_ok_iff (key : Key) (counter : UInt32) (nonce : Nonce)
    (input output : ByteArray) :
    -- The cipher returns `output` on `input`.
    crypt key counter nonce input = .ok output ↔
      -- The counter does not wrap: RFC 8439 §2.3 makes it 32 bits; §2.4 adds `j / 64` at byte `j`.
      counter.toNat + (ceilDiv input.size 64) ≤ 2 ^ 32 ∧
        -- The output has the length of the input.
        output.size = input.size ∧
        -- Every input byte is covered, so a keystream shorter than the input fails this claim.
        ∀ j < input.size,
        -- Byte `j` of the output is byte `j` of the input XOR a byte of the keystream.
        Base.byteAtOrZero output j = Base.byteAtOrZero input j ^^^
        -- That byte is byte `j % 64` of block `counter + j / 64`, so a reused counter fails this.
        (block key (counter + UInt32.ofNat (j / 64)) nonce)[j % 64]'(Nat.mod_lt _ (by decide)) := by
  -- The keystream covers every byte of the input.
  have hks : ∀ j < input.size,
      Base.byteAtOrZero (keyStream key counter nonce ((ceilDiv input.size 64))) j
        = (block key (counter + UInt32.ofNat (j / 64)) nonce)[j % 64]'(Nat.mod_lt _ (by decide)) :=
    fun j hj => by rw [byteAtOrZero_keyStream, ite_eq_left (by unfold ceilDiv; omega)]
  unfold crypt
  constructor
  · intro h
    split at h
    · contradiction
    · cases h
      refine ⟨by omega, Base.xorByteArray_size _ _, fun j hj => ?_⟩
      rw [Base.byteAtOrZero_xorByteArray, ite_eq_left hj, hks j hj]
  · rintro ⟨hc, hs, hb⟩
    rw [ite_eq_right (by omega)]
    congr 1
    apply Base.eq_of_byteAtOrZero (by rw [Base.xorByteArray_size, hs])
    intro j
    rw [Base.byteAtOrZero_xorByteArray]
    by_cases hj : j < input.size
    · rw [ite_eq_left hj, hb j hj, hks j hj]
    · rw [ite_eq_right hj, Base.byteAtOrZero_of_size_le (by omega)]

end Zcash.Primitives.ChaCha20Poly1305.EthLib

open Zcash.Primitives.ChaCha20Poly1305.EthLib.Models

/-- Entry `i` of pieces of `k` values each, joined, is entry `i % k` of piece `i / k`. -/
private theorem getElem?_flatMap_div_mod {α β : Type} {f : β → List α} {k : Nat} (pos : 0 < k)
    {l : List β} (lengths : ∀ b ∈ l, (f b).length = k) (i : Nat) :
    (l.flatMap f)[i]? = l[i / k]?.bind fun b => (f b)[i % k]? := by
  have h := Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.getElem?_flatMap_mul_add (Nat.mod_lt i pos) lengths (i / k)
  rwa [Nat.div_add_mod] at h

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib

/-! ## Words and the quarter round -/

/-- The quarter round of the code is the quarter round of the model, RFC 8439 §2.1. -/
theorem quarterRound_eq_spec (a b c d : UInt32) :
    ((quarterRound a b c d).1.toNat, (quarterRound a b c d).2.1.toNat,
        (quarterRound a b c d).2.2.1.toNat, (quarterRound a b c d).2.2.2.toNat) =
      Rfc8439.quarterRound a.toNat b.toNat c.toNat d.toNat := by
  simp only [quarterRound, Rfc8439.quarterRound, Models.add, Rfc8439.roll, UInt32.toNat_add,
    UInt32.toNat_xor, Base.toNat_rotl32 _ 16 (by decide),
    Base.toNat_rotl32 _ 12 (by decide), Base.toNat_rotl32 _ 8 (by decide),
    Base.toNat_rotl32 _ 7 (by decide)]
  rfl

/-! ## The state and the block -/

/-- The state of the code as a state of the model, word by word. -/
def toSpec (s : State) : Rfc8439.State :=
  fun i => s[i].toNat

/-- A quarter round on the state of the code is the model's `QUARTERROUND`, RFC 8439 §2.2. -/
theorem toSpec_quarterRoundState (s : State) (a b c d : Fin 16) :
    toSpec (quarterRoundState s a b c d) = Rfc8439.qround (toSpec s) a b c d := by
  have h := quarterRound_eq_spec s[a] s[b] s[c] s[d]
  funext i
  simp only [quarterRoundState, toSpec, Rfc8439.qround, Fin.getElem_fin, Vector.getElem_set,
    Fin.val_inj, eq_comm (a := i)] at h ⊢
  rw [← h]
  repeat' split
  all_goals rfl

/-- A double round of the code is the model's `inner_block`, RFC 8439 §2.3.1. -/
theorem toSpec_doubleRound (s : State) :
    toSpec (doubleRound s) = Rfc8439.innerBlock (toSpec s) := by
  simp only [doubleRound, Rfc8439.innerBlock, toSpec_quarterRoundState]

/-- `n` double rounds of the code are `n` inner blocks of the model. -/
theorem toSpec_foldl_doubleRound (s : State) (n : Nat) :
    toSpec ((List.range n).foldl (fun s _ => doubleRound s) s) =
      Nat.repeat Rfc8439.innerBlock n (toSpec s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toSpec_doubleRound,
      ih]
    rfl

/-! ## Bytes and numbers -/

/-- Four bytes from position `n` of a list are its entries `n` to `n + 3`. -/
private theorem take_four_drop {α : Type} (l : List α) (n : Nat) (h : n + 4 ≤ l.length) :
    (l.drop n).take 4 = [l[n], l[n + 1], l[n + 2], l[n + 3]] := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk
  · simp [List.getElem?_eq_getElem (show n < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 1 < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 2 < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 3 < l.length by omega)]
  · simp [show ¬k < 4 by omega]

/-- Four bytes of a vector from position `m`, read by the model, are the code's word of them. -/
private theorem leNum_take_four {n : Nat} (v : Vector UInt8 n) (m : Nat) (h : m + 4 ≤ n) :
    leNum ((v.toList.drop m).take 4) =
      (Base.uint32OfBytes (v[m]'(by omega)) (v[m + 1]'(by omega)) (v[m + 2]'(by omega))
        (v[m + 3]'(by omega))).toNat := by
  rw [take_four_drop _ _ (by simp; omega), Base.toNat_uint32OfBytes]
  simp [leNum]
  omega

/-- Word `i` of the code's initial state, RFC 8439 §2.3. -/
private theorem getElem_initialState
    -- A key, a block counter, a nonce and a word index `i`.
    (key : Key) (counter : UInt32) (nonce : Nonce) (i : Nat)
    -- The index is below 16.
    (hi : i < 16) :
    -- Word `i` of the initial state of the code is given by its position.
    (initialState key counter nonce)[i] =
      -- Words 0 to 3 are the four constants.
      if h4 : i < 4 then [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574][i]
      -- Words 4 to 11 are the key, four bytes per word, least significant first.
      else if h12 : i < 12 then
        Base.uint32OfBytes (key[4 * (i - 4)]'(by omega)) (key[4 * (i - 4) + 1]'(by omega))
          (key[4 * (i - 4) + 2]'(by omega)) (key[4 * (i - 4) + 3]'(by omega))
      -- Word 12 is the block counter.
      else if i = 12 then counter
      -- Words 13 to 15 are the nonce, four bytes per word, least significant first.
      else Base.uint32OfBytes (nonce[4 * (i - 13)]'(by omega)) (nonce[4 * (i - 13) + 1]'(by omega))
          (nonce[4 * (i - 13) + 2]'(by omega)) (nonce[4 * (i - 13) + 3]'(by omega)) := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first | rfl | omega

/-- The code's initial state is the model's, RFC 8439 §2.3. -/
theorem toSpec_initialState (key : Key) (counter : UInt32) (nonce : Nonce) :
    toSpec (initialState key counter nonce) =
      Rfc8439.initialState key.toList counter.toNat nonce.toList := by
  funext ⟨i, hi⟩
  simp only [toSpec, Rfc8439.initialState, Fin.getElem_fin, getElem_initialState _ _ _ _ hi]
  by_cases h4 : i < 4
  · simp only [h4, dite_true, ite_true]
    rcases i with _|_|_|_|i
    all_goals first | rfl | omega
  by_cases h12 : i < 12
  · simp only [h4, h12, dite_false, dite_true, ite_false, ite_true]
    rw [leNum_take_four _ _ (by omega)]
  by_cases h13 : i = 12
  · simp [h13]
  · simp only [h4, h12, h13, dite_false, ite_false]
    rw [leNum_take_four _ _ (by omega)]

/-- The serialized state is the model's serialization, each word little-endian, RFC 8439 §2.3. -/
theorem toList_serializeState (w : State) :
    (serializeState w).toList =
      (List.finRange 16).flatMap fun j => leBytes 4 w[j].toNat := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_flatMap_div_mod (k := 4) (by decide) (fun _ _ => length_leBytes _ _)]
  by_cases hi : i < 64
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, getElem_serializeState,
      List.getElem?_eq_getElem (by simp; omega)]
    simp [getElem?_leBytes, show i % 4 < 4 by omega]
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-- The block of the code is the model's block, for every key, counter and nonce, RFC 8439 §2.3. -/
theorem block_eq_spec (key : Key) (counter : UInt32) (nonce : Nonce) :
    (block key counter nonce).toList = Rfc8439.block key.toList counter.toNat nonce.toList := by
  -- Ten double rounds of the code are ten inner blocks of the model.
  have rounds := toSpec_foldl_doubleRound (initialState key counter nonce) 10
  rw [toSpec_initialState] at rounds
  unfold block Rfc8439.block
  rw [toList_serializeState]
  refine congrArg (fun g => List.flatMap g (List.finRange 16)) (funext fun j => ?_)
  refine congrArg (leBytes 4) ?_
  have r := congrFun rounds j
  simp only [toSpec, Fin.getElem_fin] at r
  rw [Fin.getElem_fin, Vector.getElem_zipWith, UInt32.toNat_add, r, ← toSpec_initialState]
  simp only [toSpec, Fin.getElem_fin, Models.add, Nat.add_comm]

/-! ## The cipher -/

end Zcash.Primitives.ChaCha20Poly1305.EthLib

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Models.Rfc8439

/-- The model's block has 64 bytes. -/
theorem length_block (key : List UInt8) (counter : Nat) (nonce : List UInt8) :
    (block key counter nonce).length = 64 := by
  unfold block
  rw [Base.length_flatMap_eq_mul (k := 4) (fun _ _ => length_leBytes _ _)]
  simp

/-- Byte `j` of the model's ciphertext is byte `j` of the text XOR byte `j % 64` of a block.

That block is block `j / 64` of the stream, with the counter `counter + j / 64`. -/
theorem getElem?_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8)
    (j : Nat) :
    (encrypt key counter nonce plaintext)[j]? =
      plaintext[j]?.bind fun p =>
        (block key (counter + j / 64) nonce)[j % 64]?.map (p ^^^ ·) := by
  unfold encrypt
  rw [List.getElem?_zipWith, getElem?_flatMap_div_mod (k := 64) (by decide)
    (fun _ _ => length_block _ _ _)]
  by_cases hj : j < plaintext.length
  · rw [List.getElem?_eq_getElem hj, List.getElem?_range (by omega)]
    simp only [Option.bind_some]
    cases (block key (counter + j / 64) nonce)[j % 64]? <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The model's ciphertext has the length of the text. -/
theorem length_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8) :
    (encrypt key counter nonce plaintext).length = plaintext.length := by
  unfold encrypt
  rw [List.length_zipWith,
    Base.length_flatMap_eq_mul (k := 64) (fun _ _ => length_block _ _ _)]
  simp
  omega

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Models.Rfc8439

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib

/-- The cipher accepts exactly within the counter bound, and then gives the model's ciphertext.

The bound is `counter + ⌈len / 64⌉ ≤ 2^32`, so no counter wraps, RFC 8439 §§2.3 and 2.4. -/
theorem crypt_eq_ok_iff_spec (key : Key) (counter : UInt32) (nonce : Nonce)
    (input output : ByteArray) :
    crypt key counter nonce input = .ok output ↔
      counter.toNat + (ceilDiv input.size 64) ≤ 2 ^ 32 ∧
        output.data.toList =
          Rfc8439.encrypt key.toList counter.toNat nonce.toList input.data.toList := by
  rw [crypt_eq_ok_iff]
  apply and_congr_right
  intro bound
  -- Within the bound the counter of each block does not wrap.
  have counterOf : ∀ j < input.size,
      (counter + UInt32.ofNat (j / 64)).toNat = counter.toNat + j / 64 := by
    intro j hj
    have : counter.toNat + j / 64 < 2 ^ 32 := by
      have : j / 64 < (ceilDiv input.size 64) := by unfold ceilDiv; omega
      omega
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := j / 64) (by omega),
      Nat.mod_eq_of_lt this]
  constructor
  · rintro ⟨size, bytes⟩
    apply List.ext_getElem?
    intro j
    rw [Rfc8439.getElem?_encrypt]
    by_cases hj : j < input.size
    · have hb := bytes j hj
      rw [Base.byteAtOrZero_of_lt (by omega), Base.byteAtOrZero_of_lt hj] at hb
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show j < output.size by omega),
        Array.getElem?_toList,
        Array.getElem?_eq_getElem hj, Option.bind_some,
        ← counterOf j hj, ← block_eq_spec, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (Nat.mod_lt _ (by decide)), Option.map_some]
      exact congrArg some hb
    · rw [Array.getElem?_toList, Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega),
        Array.getElem?_toList, Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega)]
      rfl
  · intro listed
    have size : output.size = input.size := by
      have := congrArg List.length listed
      rw [Rfc8439.length_encrypt] at this
      simpa using this
    refine ⟨size, fun j hj => ?_⟩
    have hb := congrArg (·[j]?) listed
    simp only [Rfc8439.getElem?_encrypt] at hb
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show j < output.size by omega),
        Array.getElem?_toList,
        Array.getElem?_eq_getElem hj, Option.bind_some,
        ← counterOf j hj, ← block_eq_spec, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (Nat.mod_lt _ (by decide)), Option.map_some] at hb
    rw [Base.byteAtOrZero_of_lt (by omega), Base.byteAtOrZero_of_lt hj]
    exact Option.some.inj hb

/-! ## Poly1305 -/

/-- Sixteen bytes of a key from position `m` are the model's slice of the key. -/
private theorem toList_ofFn_offset (key : Key) (m : Nat) (h : m + 16 ≤ 32) :
    (Vector.ofFn fun i : Fin 16 => key[m + i.val]'(by omega)).toList =
      (key.toList.drop m).take 16 := by
  apply List.ext_getElem?
  intro k
  rw [Vector.getElem?_toList, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < 16
  · simp [hk, show m + k < 32 by omega]
  · simp [hk]

/-- The clamped `r` of the code is the model's `clamp(r)`, RFC 8439 §2.5.1. -/
theorem clampR_eq_spec (key : Key) :
    clampR key = (Rfc8439.clamp <| leNum (key.toList.take 16)) := by
  have := toList_ofFn_offset key 0 (by decide)
  simp only [Nat.zero_add, List.drop_zero] at this
  rw [clampR, Rfc8439.clamp, ofLE_eq_leNum, this]

/-- The accumulator of the code is the model's `a` before `s` is added, RFC 8439 §2.5.1. -/
theorem poly1305Accumulator_eq_spec (key : Key) (message : ByteArray) :
    poly1305Accumulator (clampR key) message =
      (List.range ((message.data.toList.length + 15) / 16)).foldl (fun a i =>
        (Rfc8439.clamp (leNum (key.toList.take 16)) *
          (a + leNum ((message.data.toList.drop (16 * i)).take 16 ++ [0x01]))) %
            (2 ^ 130 - 5)) 0 := by
  unfold poly1305Accumulator
  rw [clampR_eq_spec]
  simp only [Array.length_toList, ByteArray.size_data]
  congr 1
  funext a i
  rw [leNum_append_singleton, ofLE_eq_leNum]
  -- Chunk `i` of the code is the model's slice `msg[16 i .. 16 i + 15]`.
  simp only [Vector.toList_mk, Base.extract_toList_eq_take_drop, Nat.add_sub_cancel_left]
  have hsize : (message.extract (16 * i) (16 * i + 16)).size =
      ((message.data.toList.drop (16 * i)).take 16).length := by
    simp
    omega
  rw [hsize]
  simp [Nat.mul_comm]

/-- Poly1305 of the code is `poly1305_mac` of RFC 8439 §2.5.1, for every key and message. -/
theorem poly1305_eq_spec (key : Key) (message : ByteArray) :
    (poly1305 key message).toList = Rfc8439.poly1305Mac message.data.toList key.toList := by
  unfold poly1305 Rfc8439.poly1305Mac
  rw [toList_toLE_eq_leBytes, poly1305Accumulator_eq_spec, ofLE_eq_leNum,
    toList_ofFn_offset key 16 (by decide)]

/-! ## The AEAD -/

/-- The one-time key of the code is the model's `poly1305_key_gen`, RFC 8439 §2.6.1. -/
theorem poly1305Key_eq_spec (key : Key) (nonce : Nonce) :
    (poly1305Key key nonce).toList = Rfc8439.poly1305KeyGen key.toList nonce.toList := by
  unfold poly1305Key Rfc8439.poly1305KeyGen
  rw [← show (0 : UInt32).toNat = 0 from rfl, ← block_eq_spec]
  apply List.ext_getElem?
  intro k
  rw [Vector.getElem?_toList, List.getElem?_take, Vector.getElem?_toList]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk]

/-- The padding of the code is the model's `pad16`, RFC 8439 §2.8.1. -/
theorem pad16_eq_spec (bytes : ByteArray) :
    (pad16 bytes).data.toList = Rfc8439.pad16 bytes.data.toList := by
  unfold pad16 Rfc8439.pad16
  simp only [Array.toList_replicate, Array.length_toList, ByteArray.size_data]
  split
  · rename_i h
    rw [h]
    rfl
  · congr 1
    omega

/-- The MAC data of the code is the model's, RFC 8439 §2.8.1. -/
theorem macData_eq_spec (aad ciphertext : ByteArray) :
    (macData aad ciphertext).data.toList =
      Rfc8439.macData aad.data.toList ciphertext.data.toList := by
  simp only [macData, Rfc8439.macData, ByteArray.data_append, Array.toList_append, pad16_eq_spec,
    Base.bytesOfVector, Vector.toList_toArray, toList_toLE_eq_leBytes, Array.length_toList,
    ByteArray.size_data]

/-- The AEAD accepts exactly within the limits of RFC 8439 §2.8, and then gives the model's output.

The limits are `2^64 - 1` bytes of AAD and `(2^32 - 1) * 64` bytes of plaintext. -/
theorem encrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) :
    encrypt key nonce aad plaintext = .ok (ciphertext, tag) ↔
      aad.size < 2 ^ 64 ∧ plaintext.size ≤ (2 ^ 32 - 1) * 64 ∧
        (ciphertext.data.toList, tag.toList) =
          Rfc8439.aeadEncrypt aad.data.toList key.toList nonce.toList plaintext.data.toList := by
  unfold encrypt checkLengths
  by_cases ha : aad.size ≥ 2 ^ 64
  · simp only [ha, ite_true, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  by_cases hp : plaintext.size > (2 ^ 32 - 1) * 64
  · simp only [ha, hp, ite_true, ite_false, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  simp only [ha, hp, ite_false, bind, Except.bind]
  cases hc : crypt key 1 nonce plaintext with
  | error e =>
    simp only [crypt] at hc
    rw [ite_eq_right (by simp [ceilDiv]; omega)] at hc
    contradiction
  | ok c =>
    have listed : c.data.toList = Rfc8439.encrypt key.toList 1 nonce.toList plaintext.data.toList :=
      ((crypt_eq_ok_iff_spec key 1 nonce plaintext c).mp hc).2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Rfc8439.aeadEncrypt]
    rw [← listed, ← macData_eq_spec, ← poly1305Key_eq_spec, ← poly1305_eq_spec]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, rfl, rfl⟩
    · rintro ⟨-, -, hc', ht⟩
      have := Base.byteArray_eq_of_toList hc'
      subst this
      exact ⟨rfl, (Vector.toList_inj.mp ht).symm⟩

/-- Decryption returns a plaintext exactly when the model returns it, within the limits of §2.8.

The model returns it only when the tag matches. -/
theorem decrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray)
    (tag : Tag) (plaintext : ByteArray) :
    decrypt key nonce aad ciphertext tag = .ok plaintext ↔
      aad.size < 2 ^ 64 ∧ ciphertext.size ≤ (2 ^ 32 - 1) * 64 ∧
        Rfc8439.aeadDecrypt aad.data.toList key.toList nonce.toList ciphertext.data.toList
          tag.toList = some plaintext.data.toList := by
  unfold decrypt checkLengths
  by_cases ha : aad.size ≥ 2 ^ 64
  · simp only [ha, ite_true, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  by_cases hp : ciphertext.size > (2 ^ 32 - 1) * 64
  · simp only [ha, hp, ite_true, ite_false, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  simp only [ha, hp, ite_false, bind, Except.bind, Rfc8439.aeadDecrypt]
  rw [← macData_eq_spec, ← poly1305Key_eq_spec, ← poly1305_eq_spec]
  by_cases ht : poly1305 (poly1305Key key nonce) (macData aad ciphertext) = tag
  · simp only [ht, ite_true, Option.some.injEq]
    rw [crypt_eq_ok_iff_spec]
    have one : (1 : UInt32).toNat = 1 := rfl
    constructor
    · rintro ⟨-, h⟩
      exact ⟨by omega, by omega, h.symm⟩
    · rintro ⟨-, -, h⟩
      exact ⟨by unfold ceilDiv; omega, h.symm⟩
  · have htl : (poly1305 (poly1305Key key nonce) (macData aad ciphertext)).toList ≠ tag.toList :=
      fun h => ht (Vector.toList_inj.mp h)
    simp only [ht, htl, ite_false, throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff]
    exact fun h => h.2.2

end Zcash.Primitives.ChaCha20Poly1305.EthLib
