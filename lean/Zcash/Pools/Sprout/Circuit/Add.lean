module

public import Zcash.Pools.Sprout.Circuit.WordCore
public import Zcash.Pools.Sprout.Circuit.MultiEq

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.UInt32

open Sapling.Circuit.Blake (Lane)

/-- The number of iterations of Bellman's `while max_value != 0` loop. -/
def addWidth (count : Nat) : Nat := Nat.log2 (count * (2 ^ 32 - 1)) + 1

theorem addWidth_ge {count : Nat} (hmin : 2 ≤ count) (_hmax : count ≤ 10) :
    32 ≤ addWidth count := by
  let m := count * (2 ^ 32 - 1)
  have hn : m ≠ 0 := by dsimp [m]; omega
  have lower : 2 ^ 31 ≤ m := by dsimp [m]; omega
  have h : ¬ m.log2 < 31 := fun hm => (Nat.not_lt_of_ge lower) ((Nat.log2_lt hn).mp hm)
  change 32 ≤ m.log2 + 1
  omega

theorem addWidth_le {count : Nat} (hmin : 2 ≤ count) (hmax : count ≤ 10) :
    addWidth count ≤ 36 := by
  let m := count * (2 ^ 32 - 1)
  have hn : m ≠ 0 := by dsimp [m]; omega
  have upper : m < 2 ^ 36 := by dsimp [m]; omega
  have h : m.log2 < 36 := (Nat.log2_lt hn).mpr upper
  change m.log2 + 1 ≤ 36
  omega

private theorem max_sum_lt {count : Nat} :
    count * (2 ^ 32 - 1) < 2 ^ addWidth count := Nat.lt_log2_self

def sumNat (xs : List UInt32) (get : Lookup) : Nat :=
  (xs.map fun x => (x.read get).toNat).sum

private theorem sumNat_le (xs : List UInt32) (get : Lookup) :
    sumNat xs get ≤ xs.length * (2 ^ 32 - 1) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    have hb := (x.read get).isLt
    simp only [sumNat, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

theorem sumNat_lt (xs : List UInt32) (get : Lookup) (_hmin : 2 ≤ xs.length) (_hmax : xs.length ≤ 10) :
    sumNat xs get < 2 ^ addWidth xs.length := (sumNat_le xs get).trans_lt max_sum_lt

theorem sum_read (xs : List UInt32) (get : Lookup) :
    BitVec.ofNat 32 (sumNat xs get) = (xs.map (read get)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sumNat, List.sum_cons, BitVec.ofNat_add, BitVec.ofNat_toNat, ← ih]

def literalBit : Bit → Bool
  | .literal _ => true
  | _ => false

def allConstants (xs : List UInt32) : Bool := xs.all fun x => x.bits.all literalBit

def carries (xs : List UInt32) (n : Nat) : Program (Vector Bit n) :=
  Vector.ofFnM fun i => Bit.alloc fun get => (sumNat xs get).testBit i.val

def sumLane (xs : List UInt32) (out : Vector Bit n) : Lane :=
  ⟨n, xs.flatMap fun x => Bit.vectorLC x.bits, Bit.vectorLC out⟩

def lowWord (out : Vector Bit n) (h : 32 ≤ n) : UInt32 :=
  ⟨Vector.ofFn fun i : Fin 32 => out[i.val]'(i.isLt.trans_le h)⟩

/-- Each carry is allocated in low-to-high order and participates in the
    deferred equality before the returned view truncates to 32 bits. -/
def addBits (xs : List UInt32) (n : Nat) (h : 32 ≤ n) : MultiEq.Program UInt32 := do
  let out ← MultiEq.lift (carries xs n)
  MultiEq.admit (sumLane xs out)
  return lowWord out h

/-- Bellman's all-literal branch has no allocation or equality. -/
def addmany (xs : List UInt32) (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) : MultiEq.Program UInt32 :=
  if allConstants xs then
    pure (constant (BitVec.ofNat 32 (sumNat xs fun _ => 0)))
  else
    addBits xs (addWidth xs.length) (addWidth_ge hmin hmax)

end Zcash.Pools.Sprout.Circuit.UInt32
