module

public import Zcash.Primitives.Blake2b512.Exec

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open Blake2b

namespace KernelBlake

/-- The sixteen BLAKE2b work words in row-major order. -/
structure Work where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  w8 : Nat
  w9 : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat

def Work.pack (v : Work) : Vector Nat 16 :=
  #v[v.w0, v.w1, v.w2, v.w3, v.w4, v.w5, v.w6, v.w7,
     v.w8, v.w9, v.w10, v.w11, v.w12, v.w13, v.w14, v.w15]

def Work.unpack (v : Vector UInt64 16) : Work :=
  ⟨v[0].toNat, v[1].toNat, v[2].toNat, v[3].toNat,
   v[4].toNat, v[5].toNat, v[6].toNat, v[7].toNat,
   v[8].toNat, v[9].toNat, v[10].toNat, v[11].toNat,
   v[12].toNat, v[13].toNat, v[14].toNat, v[15].toNat⟩

/-- Evaluate a natural before substituting it into the continuation. This keeps closed
kernel reductions from passing large unevaluated word expressions between rounds. -/
def forceNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

def rotrNat (x n : Nat) : Nat :=
  Nat.xor (Nat.shiftRight x n) ((Nat.shiftLeft x (64 - n)) % 2^64)

def mixWords (a b c d x y : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  forceNat ((a + b + x) % 2^64) fun a =>
  forceNat (rotrNat (Nat.xor d a) 32) fun d =>
  forceNat ((c + d) % 2^64) fun c =>
  forceNat (rotrNat (Nat.xor b c) 24) fun b =>
  forceNat ((a + b + y) % 2^64) fun a =>
  forceNat (rotrNat (Nat.xor d a) 16) fun d =>
  forceNat ((c + d) % 2^64) fun c =>
  forceNat (rotrNat (Nat.xor b c) 63) fun b =>
  k a b c d

/-- Direct dispatch avoids repeated indexing into the schedule and block vectors. -/
def schedule (m : Work) : Nat → Work
  | 1 => ⟨m.w14, m.w10, m.w4, m.w8, m.w9, m.w15, m.w13, m.w6,
          m.w1, m.w12, m.w0, m.w2, m.w11, m.w7, m.w5, m.w3⟩
  | 2 => ⟨m.w11, m.w8, m.w12, m.w0, m.w5, m.w2, m.w15, m.w13,
          m.w10, m.w14, m.w3, m.w6, m.w7, m.w1, m.w9, m.w4⟩
  | 3 => ⟨m.w7, m.w9, m.w3, m.w1, m.w13, m.w12, m.w11, m.w14,
          m.w2, m.w6, m.w5, m.w10, m.w4, m.w0, m.w15, m.w8⟩
  | 4 => ⟨m.w9, m.w0, m.w5, m.w7, m.w2, m.w4, m.w10, m.w15,
          m.w14, m.w1, m.w11, m.w12, m.w6, m.w8, m.w3, m.w13⟩
  | 5 => ⟨m.w2, m.w12, m.w6, m.w10, m.w0, m.w11, m.w8, m.w3,
          m.w4, m.w13, m.w7, m.w5, m.w15, m.w14, m.w1, m.w9⟩
  | 6 => ⟨m.w12, m.w5, m.w1, m.w15, m.w14, m.w13, m.w4, m.w10,
          m.w0, m.w7, m.w6, m.w3, m.w9, m.w2, m.w8, m.w11⟩
  | 7 => ⟨m.w13, m.w11, m.w7, m.w14, m.w12, m.w1, m.w3, m.w9,
          m.w5, m.w0, m.w15, m.w4, m.w8, m.w6, m.w2, m.w10⟩
  | 8 => ⟨m.w6, m.w15, m.w14, m.w9, m.w11, m.w3, m.w0, m.w8,
          m.w12, m.w2, m.w13, m.w7, m.w1, m.w4, m.w10, m.w5⟩
  | 9 => ⟨m.w10, m.w2, m.w8, m.w4, m.w7, m.w6, m.w1, m.w5,
          m.w15, m.w11, m.w9, m.w14, m.w3, m.w12, m.w13, m.w0⟩
  | _ => m

def columns (s v : Work) : Work :=
  mixWords v.w0 v.w4 v.w8  v.w12 s.w0 s.w1 fun a0 b0 c0 d0 =>
  mixWords v.w1 v.w5 v.w9  v.w13 s.w2 s.w3 fun a1 b1 c1 d1 =>
  mixWords v.w2 v.w6 v.w10 v.w14 s.w4 s.w5 fun a2 b2 c2 d2 =>
  mixWords v.w3 v.w7 v.w11 v.w15 s.w6 s.w7 fun a3 b3 c3 d3 =>
  ⟨a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3⟩

def diagonals (s v : Work) : Work :=
  mixWords v.w0 v.w5 v.w10 v.w15 s.w8  s.w9  fun a0 b0 c0 d0 =>
  mixWords v.w1 v.w6 v.w11 v.w12 s.w10 s.w11 fun a1 b1 c1 d1 =>
  mixWords v.w2 v.w7 v.w8  v.w13 s.w12 s.w13 fun a2 b2 c2 d2 =>
  mixWords v.w3 v.w4 v.w9  v.w14 s.w14 s.w15 fun a3 b3 c3 d3 =>
  ⟨a0, a1, a2, a3, b3, b0, b1, b2, c2, c3, c0, c1, d1, d2, d3, d0⟩

def roundWords (m : Work) (i : Nat) (v : Work) : Work :=
  let s := schedule m (i % 10)
  diagonals s (columns s v)

def roundsWords (m : Work) (start : Nat) : Nat → Work → Work
  | 0, v => v
  | n + 1, v => roundsWords m (start + 1) n (roundWords m start v)

def listByte (bs : List UInt8) (i : Nat) : UInt8 := bs[i]?.getD 0

def wordNat (bs : List UInt8) : Nat :=
  let b := fun i : Nat => Nat.shiftLeft (listByte bs i).toNat (8 * i) % 2^64
  ((((((b 0 ||| b 1) ||| b 2) ||| b 3) ||| b 4) ||| b 5) ||| b 6) ||| b 7

def loadBlock (bs : List UInt8) : Work :=
  let w0 := wordNat bs
  let bs := bs.drop 8
  let w1 := wordNat bs
  let bs := bs.drop 8
  let w2 := wordNat bs
  let bs := bs.drop 8
  let w3 := wordNat bs
  let bs := bs.drop 8
  let w4 := wordNat bs
  let bs := bs.drop 8
  let w5 := wordNat bs
  let bs := bs.drop 8
  let w6 := wordNat bs
  let bs := bs.drop 8
  let w7 := wordNat bs
  let bs := bs.drop 8
  let w8 := wordNat bs
  let bs := bs.drop 8
  let w9 := wordNat bs
  let bs := bs.drop 8
  let w10 := wordNat bs
  let bs := bs.drop 8
  let w11 := wordNat bs
  let bs := bs.drop 8
  let w12 := wordNat bs
  let bs := bs.drop 8
  let w13 := wordNat bs
  let bs := bs.drop 8
  let w14 := wordNat bs
  let bs := bs.drop 8
  let w15 := wordNat bs
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

def compressWords (h : Vector UInt64 8) (m : Work) (t0 t1 : UInt64) (f : Bool) : Vector UInt64 8 :=
  let v : Vector UInt64 16 := h ++ IV
  let v := v.set 12 (v[12] ^^^ t0)
  let v := v.set 13 (v[13] ^^^ t1)
  let v := if f then v.set 14 (v[14] ^^^ 0xFFFFFFFFFFFFFFFF) else v
  let w := (roundsWords m 0 12 (Work.unpack v)).pack
  Vector.ofFn fun i => UInt64.ofNat (Nat.xor (Nat.xor h[i].toNat w[i]) w[i.val + 8])

def prefixWords : Nat → Nat → List UInt8 → Vector UInt64 8 → Vector UInt64 8 × List UInt8
  | _, 0, bs, h => (h, bs)
  | start, n + 1, bs, h =>
    let t := (start + 1) * 128
    let next := compressWords h (loadBlock bs) (UInt64.ofNat t) (UInt64.ofNat (t / 2^64)) false
    prefixWords (start + 1) n (bs.drop 128) next

end KernelBlake

/-- Full, unpersonalized BLAKE2b-512 with a kernel-friendly compression loop. -/
def kernelHash (msg : ByteArray) : Blake2b512.Digest :=
  let count := (msg.size - 1) / 128
  let (h, bs) := KernelBlake.prefixWords 0 count msg.data.toList
    (initialState 64 (toVector Blake2b512.zeroPersonalization))
  let h := KernelBlake.compressWords h (KernelBlake.loadBlock bs)
    (UInt64.ofNat msg.size) (UInt64.ofNat (msg.size / 2^64)) true
  ofVector (serialize 64 (by decide) h)

end Zcash.Primitives.Pallas.GroupHash
