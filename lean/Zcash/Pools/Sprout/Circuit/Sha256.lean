module

public import Zcash.Pools.Sprout.Circuit.Add
public import Zcash.Pools.Sprout.Circuit.Sha256Boolean
public import Zcash.Pools.Sprout.Circuit.Sha256Semantics

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips

/-- Archived `w extension`: the allocation order is σ₀, σ₁, then the sum
    `w[i−16] + σ₀ + w[i−7] + σ₁`. FIPS presents the terms in reverse order. -/
def scheduleStep (t : Nat) (ht : t < 48) (w : Schedule) : MultiEq.Program Schedule :=
  let i := t + 16
  let x := w[i - 15]'(by dsimp [i]; omega)
  let y := w[i - 2]'(by dsimp [i]; omega)
  xor3 (x.rotr 7) (x.rotr 18) (x.shr 3) >>= fun s0 =>
  xor3 (y.rotr 17) (y.rotr 19) (y.shr 10) >>= fun s1 =>
  UInt32.addmany [w[i - 16]'(by dsimp [i]; omega), s0,
    w[i - 7]'(by dsimp [i]; omega), s1] (by simp) (by simp) >>= fun v =>
  pure (w.set i v (by dsimp [i]; omega))

def schedule (block : Vector UInt32 16) : MultiEq.Program Schedule :=
  Nat.fold 48 (fun i hi p => p >>= scheduleStep i hi) (pure (scheduleInit block))

/-- `Maybe::Deferred` stores a list of operands, not an already-constrained
    low word. In particular neither T1 nor T2 gets a separate addition row. -/
inductive Pending (n : Nat) where
  | concrete (word : UInt32)
  | deferred (operands : Vector UInt32 n)

def Pending.compute (pending : Pending n) (extra : List UInt32)
    (hn : 2 ≤ n) (cap : n + extra.length ≤ 10) : MultiEq.Program UInt32 :=
  match pending with
  | .concrete w => pure w
  | .deferred xs => UInt32.addmany (xs.toList ++ extra) (by simp; omega) (by simpa using cap)

structure Working where
  a : Pending 7
  b : UInt32
  c : UInt32
  d : UInt32
  e : Pending 6
  f : UInt32
  g : UInt32
  h : UInt32

def Working.init (s : State) : Working :=
  ⟨.concrete s[0], s[1], s[2], s[3], .concrete s[4], s[5], s[6], s[7]⟩

def roundPart (x : Pending n) (hn : 2 ≤ n) (hn' : n ≤ 10)
    (r₁ r₂ r₃ : Nat) (gate : UInt32 → UInt32 → UInt32 → Program UInt32)
    (y z : UInt32) : MultiEq.Program (UInt32 × UInt32 × UInt32) :=
  x.compute [] hn (by simpa using hn') >>= fun a =>
  xor3 (a.rotr r₁) (a.rotr r₂) (a.rotr r₃) >>= fun sigma =>
  MultiEq.lift (gate a y z) >>= fun b =>
  pure (a, sigma, b)

/-- The order matters: materialize E, then Σ₁ and Ch, before materializing A
    and enforcing Σ₀ and Maj. Keep both new sums deferred through the round. -/
def round (w : Schedule) (i : Nat) (hi : i < 64) (s : Working) : MultiEq.Program Working :=
  roundPart s.e (by decide) (by decide) 6 11 25 UInt32.shaCh s.f s.g >>= fun e =>
  roundPart s.a (by decide) (by decide) 2 13 22 UInt32.shaMaj s.b s.c >>= fun a =>
  let k := UInt32.constant Spec.K[i]
  pure ⟨.deferred #v[s.h, e.2.1, e.2.2, k, w[i], a.2.1, a.2.2], a.1, s.b, s.c,
    .deferred #v[s.h, e.2.1, e.2.2, k, w[i], s.d], e.1, s.f, s.g⟩

def rounds (w : Schedule) (s : State) : MultiEq.Program Working :=
  Nat.fold 64 (fun i hi p => p >>= round w i hi) (pure (Working.init s))

/-- The final A and E sums absorb their feed-forward in the same lane.
    Materializing either followed by a separate add would change the matrix. -/
def finishWord (iv : State) (s : Working) (i : Fin 8) : MultiEq.Program UInt32 :=
  let plus := fun w => UInt32.addmany [iv[i], w] (by simp) (by simp)
  match i.val with
  | 0 => s.a.compute [iv[0]] (by decide) (by simp)
  | 1 => plus s.b
  | 2 => plus s.c
  | 3 => plus s.d
  | 4 => s.e.compute [iv[4]] (by decide) (by simp)
  | 5 => plus s.f
  | 6 => plus s.g
  | _ => plus s.h

def finish (iv : State) (s : Working) : MultiEq.Program State :=
  Nat.fold 8 (fun i hi p => p >>= fun out =>
    finishWord iv s ⟨i, hi⟩ >>= fun word =>
    pure (out.set i word hi)) (pure iv)

def network (iv : State) (input : Vector UInt32 16) : MultiEq.Program State := do
  let w ← schedule input
  let s ← rounds w iv
  finish iv s

/-- A fresh MultiEq for the entire compression, from the first extension
    through all eight feed-forward words; its drop flush is last. -/
def compressWords (iv : State) (input : Vector UInt32 16) : Program State :=
  MultiEq.run (network iv input)

def compress (iv : State) (input : Vector Bit 512) : Program State :=
  compressWords iv (inputWords input)

end Zcash.Pools.Sprout.Circuit.Sha256
