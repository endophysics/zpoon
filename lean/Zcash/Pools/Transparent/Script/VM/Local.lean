module

public import Zcash.Pools.Transparent.Script.VM.Values

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

abbrev Stack := List ByteArray

structure State where
  pc : Nat := 0
  ordinal : Nat := 0
  ops : Nat := 0
  stack : Stack := []
  alt : Stack := []
  branches : List Bool := []

private def unary (op : Nat) (a : Int) : Int :=
  match op with
  | 139 => a + 1 | 140 => a - 1 | 143 => -a | 144 => if a < 0 then -a else a
  | 145 => if a = 0 then 1 else 0 | 146 => if a = 0 then 0 else 1
  | _ => a

private def binary (op : Nat) (a b : Int) : Int :=
  match op with
  | 147 => b + a | 148 => b - a
  | 154 => if a != 0 && b != 0 then 1 else 0
  | 155 => if a != 0 || b != 0 then 1 else 0
  | 156 | 157 => if b = a then 1 else 0
  | 158 => if b != a then 1 else 0
  | 159 => if b < a then 1 else 0
  | 160 => if b > a then 1 else 0
  | 161 => if b ≤ a then 1 else 0
  | 162 => if b ≥ a then 1 else 0
  | 163 => min a b | 164 => max a b
  | _ => 0

private def numeric1 (op : Nat) (a : ByteArray) (rest alt : Stack) : Except Failure (Stack × Stack) :=
  if a.size > 4 then .error .numeric else .ok (encodeNumber (unary op (number a)) :: rest, alt)

private def numeric2 (op : Nat) (a b : ByteArray) (rest alt : Stack) : Except Failure (Stack × Stack) :=
  if a.size > 4 || b.size > 4 then .error .numeric else
  let n := binary op (number a) (number b)
  if op = 157 then if n = 0 then .error .verify else .ok (rest, alt)
  else .ok (encodeNumber n :: rest, alt)

/-- Deterministic local operations, with the head of each stack at the top. -/
@[no_expose]
def localOp (op : Nat) (stack alt : Stack) : Except Failure (Stack × Stack) :=
  match op, stack, alt with
  | 107, a :: s, t => .ok (s, a :: t)
  | 108, s, a :: t => .ok (a :: s, t)
  | 109, _ :: _ :: s, t => .ok (s, t)
  | 110, a :: b :: s, t => .ok (a :: b :: a :: b :: s, t)
  | 111, a :: b :: c :: s, t => .ok (a :: b :: c :: a :: b :: c :: s, t)
  | 112, a :: b :: c :: d :: s, t => .ok (c :: d :: a :: b :: c :: d :: s, t)
  | 113, a :: b :: c :: d :: e :: f :: s, t => .ok (e :: f :: a :: b :: c :: d :: s, t)
  | 114, a :: b :: c :: d :: s, t => .ok (c :: d :: a :: b :: s, t)
  | 115, a :: s, t => .ok ((if truth a then a :: a :: s else a :: s), t)
  | 116, s, t => .ok (encodeNumber (Int.ofNat s.length) :: s, t)
  | 117, _ :: s, t => .ok (s, t)
  | 118, a :: s, t => .ok (a :: a :: s, t)
  | 119, a :: _ :: s, t => .ok (a :: s, t)
  | 120, a :: b :: s, t => .ok (b :: a :: b :: s, t)
  | 121, n :: s@(_ :: _), t | 122, n :: s@(_ :: _), t =>
      if n.size > 4 then .error .numeric else
      let i := number n
      if i < 0 || i.toNat ≥ s.length then .error .underflow else
      let a := s[i.toNat]!
      if op = 121 then .ok (a :: s, t)
      else .ok (a :: (s.take i.toNat ++ s.drop (i.toNat + 1)), t)
  | 123, a :: b :: c :: s, t => .ok (c :: a :: b :: s, t)
  | 124, a :: b :: s, t => .ok (b :: a :: s, t)
  | 125, a :: b :: s, t => .ok (a :: b :: a :: s, t)
  | 130, a :: s, t => .ok (encodeNumber (Int.ofNat a.size) :: a :: s, t)
  | 135, a :: b :: s, t => .ok (boolean (a == b) :: s, t)
  | 136, a :: b :: s, t => if a == b then .ok (s, t) else .error .verify
  | 139, a :: s, t | 140, a :: s, t | 143, a :: s, t | 144, a :: s, t
  | 145, a :: s, t | 146, a :: s, t => numeric1 op a s t
  | 147, a :: b :: s, t | 148, a :: b :: s, t | 154, a :: b :: s, t
  | 155, a :: b :: s, t | 156, a :: b :: s, t | 157, a :: b :: s, t
  | 158, a :: b :: s, t | 159, a :: b :: s, t | 160, a :: b :: s, t
  | 161, a :: b :: s, t | 162, a :: b :: s, t | 163, a :: b :: s, t
  | 164, a :: b :: s, t => numeric2 op a b s t
  | 165, high :: low :: x :: s, t =>
      if high.size > 4 || low.size > 4 || x.size > 4 then .error .numeric
      else .ok (boolean (number low ≤ number x && number x < number high) :: s, t)
  | 105, a :: s, t => if truth a then .ok (s, t) else .error .verify
  | 106, _, _ => .error .returned
  | _, _, _ => .error .underflow

end Zcash.Pools.Transparent.Script.VM
