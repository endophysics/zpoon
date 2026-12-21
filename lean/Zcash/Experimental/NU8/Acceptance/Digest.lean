module

public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Block.BatchCommon
public import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Digest
open Zcash.Primitives

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def initial : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Read the FIPS padding directly, without allocating a padded copy. -/
@[inline] def paddedByte (msg : ByteArray) (total i : Nat) : UInt32 :=
  if i < msg.size then msg[i]!.toUInt32
  else if i == msg.size then 0x80
  else if i ≥ total - 8 then
    ((UInt64.ofNat msg.size * 8) >>> UInt64.ofNat (8 * (total - 1 - i))).toUInt32 &&& 0xff
  else 0

def word (msg : ByteArray) (total offset : Nat) : UInt32 :=
  Nat.fold 4 (fun i _ acc => (acc <<< 8) ||| paddedByte msg total (offset + i)) 0

def compress (msg : ByteArray) (total block : Nat) (h : Vector UInt32 8) : Vector UInt32 8 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [0:64] do
    if i < 16 then
      w := w.push (word msg total (block * 64 + i * 4))
    else
      let x := w[i - 15]!
      let y := w[i - 2]!
      let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
      let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
      w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]; let mut b := h[1]; let mut c := h[2]; let mut d := h[3]
  let mut e := h[4]; let mut f := h[5]; let mut g := h[6]; let mut hh := h[7]
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := hh + s1 + ch + constants[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    hh := g; g := f; f := e; e := d + t1
    d := c; c := b; b := a; a := t1 + t2
  return #v[h[0] + a, h[1] + b, h[2] + c, h[3] + d,
    h[4] + e, h[5] + f, h[6] + g, h[7] + hh]

/-- Pure SHA-256, with FIPS big-endian digest byte order. -/
def sha (msg : ByteArray) : Sha256.Digest :=
  let blocks := (msg.size + 9 + 63) / 64
  let h := Nat.fold blocks (fun i _ h => compress msg (blocks * 64) i h) initial
  let bytes := Vector.ofFn fun i : Fin 32 =>
    (h[i.val / 4] >>> UInt32.ofNat (8 * (3 - i.val % 4))).toUInt8
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

/-- Replies preserve request order and echo the complete request. -/
def send (sha : Sha256.Interpretation) : Block.Staged.ShaExchange := Sha256.Batch.ideal sha

 theorem truth (sha : Sha256.Interpretation) (job : Nat) :
    Block.Batch.ShaSuccess sha (Block.Staged.shaChannel job (send sha)) := by
  intro requests digests checked
  by_cases allowed : requests.all (·.job == job)
  · have eq := Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful sha requests)
    simp only [Block.Staged.shaChannel, allowed, ↓reduceIte, send] at checked
    rw [eq] at checked
    exact Except.ok.inj checked.symm
  · simp only [Block.Staged.shaChannel, allowed, Bool.false_eq_true, ↓reduceIte] at checked
    cases requests with
    | nil => simp at allowed
    | cons request requests => simp [Sha256.Batch.check, Sha256.Batch.checkLoop] at checked

end Zcash.Experimental.NU8.Acceptance.Digest
