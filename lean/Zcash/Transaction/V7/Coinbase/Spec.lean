module

public import Zcash.Encoding.Fields.CompositionSpec

@[expose] public section

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields

structure View where
  height : Nat
  subsidy : Int
  deposits : List (Nat × Int)
  minerData : Span
  signals : List (Nat × Nat)
  pollDigest : Option Span

def DepositSpec (c : Cursor) (v : Nat × Int) (n : Cursor) : Prop :=
  ∃ a amount, CompactSize64Spec c v.1 a ∧ LESpec 8 a amount n ∧ v.2 = Int.ofNat amount

def SignalSpec (c : Cursor) (v : Nat × Nat) (n : Cursor) : Prop :=
  ∃ a, LESpec 1 c v.1 a ∧ LESpec 1 a v.2 n

def ordered (xs : List Nat) : Prop := xs.Pairwise (· < ·)

def Shape (maxMoney : Int) (v : View) : Prop :=
  0 < v.height ∧ 0 ≤ v.subsidy ∧ v.subsidy ≤ maxMoney ∧
  ordered (v.deposits.map Prod.fst) ∧
  (∀ d ∈ v.deposits, d.1 ≤ 1 ∧ 0 < d.2 ∧ d.2 ≤ maxMoney) ∧
  (v.deposits.map Prod.snd).sum ≤ v.subsidy ∧
  v.minerData.length ≤ 94 ∧ ordered (v.signals.map Prod.fst) ∧
  v.deposits.length ≤ 2 ∧ v.signals.length ≤ 256

instance (maxMoney : Int) (v : View) : Decidable (Shape maxMoney v) := by
  unfold Shape ordered
  infer_instance

def TailSpec (c : Cursor) (signals : List (Nat × Nat)) (digest : Option Span) (n : Cursor) : Prop :=
  if signals.isEmpty then digest = none ∧ n = c
  else ∃ s, digest = some s ∧ BytesSpec 16 c s n

def Source (maxMoney : Int) (c : Cursor) (v : View) : Prop :=
  (∃ a b d e f subsidy,
    LESpec 4 c v.height a ∧ LESpec 8 a subsidy b ∧ v.subsidy = Int.ofNat subsidy ∧
    CountedSpec DepositSpec b v.deposits d ∧ VarBytesSpec d v.minerData e ∧
    CountedSpec SignalSpec e v.signals f ∧
    TailSpec f v.signals v.pollDigest {c with position := c.limit}) ∧ Shape maxMoney v

end Zcash.Transaction.V7.Coinbase
