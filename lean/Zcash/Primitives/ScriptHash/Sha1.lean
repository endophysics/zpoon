module

public import Zcash.Primitives.ScriptHash.Padding

/-! RFC 3174 §§4–6 (method 1), specialized to whole bytes. The specification
runs directly; there is no separate SHA-1 executable or native provider here. -/

@[expose] public section

namespace Zcash.Primitives.ScriptHash.Sha1

abbrev Word := BitVec 32

/-- The RFC's `l < 2^64` condition for whole-byte messages. -/
def StandardLength (size : Nat) : Prop := size * 8 < 2 ^ 64

def lengthBytes (size : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 8 => UInt8.ofNat ((size * 8) >>> (8 * (7 - i.val)))⟩

/-- Set the next bit, zero-fill to 448 mod 512, then append the big-endian bit length.
For sizes outside `StandardLength`, the field keeps the low 64 bits. -/
def pad (message : ByteArray) : ByteArray := Padding.pad 64 8 lengthBytes message

/-- The 16 words `W[0..15]` of a whole block, most significant byte first. -/
def inputWords (bytes : ByteArray) (start : Nat) (whole : start + 64 ≤ bytes.size) :
    Vector Word 16 :=
  Vector.ofFn fun i =>
    bytes[start + 4 * i.val].toBitVec ++ bytes[start + 4 * i.val + 1].toBitVec ++
      bytes[start + 4 * i.val + 2].toBitVec ++ bytes[start + 4 * i.val + 3].toBitVec

/-- The first `16 + extra` schedule words. Only already-constructed words are read. -/
def schedulePrefix (first : Vector Word 16) : (extra : Nat) → Vector Word (16 + extra)
  | 0 => first
  | extra + 1 =>
    let t := 16 + extra
    let w := schedulePrefix first extra
    w.push ((w[t - 3] ^^^ w[t - 8] ^^^ w[t - 14] ^^^ w[t - 16]).rotateLeft 1)

def schedule (first : Vector Word 16) : Vector Word 80 := schedulePrefix first 64

structure State where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word

def initial : State := ⟨0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0⟩

def roundFn (t : Fin 80) (b c d : Word) : Word :=
  if t.val < 20 then (b &&& c) ||| (~~~b &&& d)
  else if t.val < 40 then b ^^^ c ^^^ d
  else if t.val < 60 then (b &&& c) ||| (b &&& d) ||| (c &&& d)
  else b ^^^ c ^^^ d

def constant (t : Fin 80) : Word :=
  if t.val < 20 then 0x5A827999
  else if t.val < 40 then 0x6ED9EBA1
  else if t.val < 60 then 0x8F1BBCDC
  else 0xCA62C1D6

def step (s : State) (t : Fin 80) (word : Word) : State :=
  ⟨s.a.rotateLeft 5 + roundFn t s.b s.c s.d + s.e + word + constant t,
    s.a, s.b.rotateLeft 30, s.c, s.d⟩

def compress (state : State) (first : Vector Word 16) : State :=
  let w := schedule first
  let r := Fin.foldl 80 (fun s t => step s t w[t]) state
  ⟨state.a + r.a, state.b + r.b, state.c + r.c, state.d + r.d, state.e + r.e⟩

def digest (s : State) : Vector UInt8 20 :=
  let words : Vector Word 5 := #v[s.a, s.b, s.c, s.d, s.e]
  Vector.ofFn fun i : Fin 20 =>
    UInt8.ofNat ((words[i.val / 4]'(by omega)).toNat >>> (8 * (3 - i.val % 4)))

/-- RFC 3174 on whole-byte messages of `StandardLength`; total with a modular
length field outside that domain. -/
def hash (message : ByteArray) : Vector UInt8 20 :=
  let padded := pad message
  digest (Fin.foldl (padded.size / 64)
    (fun s i => compress s (inputWords padded (64 * i.val) (by omega))) initial)

end Zcash.Primitives.ScriptHash.Sha1
