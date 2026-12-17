module

public import Zcash.Pools.Sapling.Statement.Balance
public import Tests.SaplingStatement

@[expose] public section

namespace Tests.SaplingBalance
open Zcash.Pools.Sapling.Statement
open Tests.SaplingStatement

def s1 : SpendWitness := { spendWitness with value := 9, valueRandomness := 2 }
def s2 : SpendWitness := { spendWitness with value := 4, valueRandomness := 7 }
def o1 : OutputWitness := { outputWitness with value := 6, valueRandomness := 12 }
def o2 : OutputWitness := { outputWitness with value := 3, valueRandomness := 1 }

example : totalNet [s1, s2] [o1, o2] = 4 := by decide
example : totalRandomness [s1, s2] [o1, o2] = -4 := by decide
example : residual [s1, s2] [o1, o2] 4 = 0 := by decide
example : residual [s1, s2] [o1, o2] 5 = -1 := by decide
example : totalNet [s1, s1] [o1] = 12 := by decide
example : totalNet [] [o1] = -6 := by decide
example : totalRandomness [] [o1] = -12 := by decide
example : residual [] [] 0 = 0 := by decide
example : residual [] [] (-(2^63)) = 2^63 := by decide
example : residual [] [] (2^63 - 1) = -(2^63) + 1 := by decide
example : SignedBalance (-(2^63)) ∧ SignedBalance (2^63 - 1) := by
  unfold SignedBalance
  decide
example : (jubjubR : Int) % jubjubR = 0 ∧ (jubjubR : Int) ≠ 0 := by decide
example : jubjubR < 2^252 := by decide
example : totalRandomness [{ spendWitness with valueRandomness := ⟨jubjubR + 1, by decide⟩ }] [] =
    (jubjubR : Int) + 1 := by decide
example (g : GroupOps) (laws : GroupLaws g) :
    g.bindingKey [g.valueCommit s1.value s1.valueRandomness, g.valueCommit s2.value s2.valueRandomness]
      [g.valueCommit o1.value o1.valueRandomness, g.valueCommit o2.value o2.valueRandomness] 4 =
      g.commitInt 0 (-4) := by
  have h := bindingKey_residual laws [s1, s2] [o1, o2] 4
  change g.bindingKey [g.valueCommit s1.value s1.valueRandomness, g.valueCommit s2.value s2.valueRandomness]
    [g.valueCommit o1.value o1.valueRandomness, g.valueCommit o2.value o2.valueRandomness] 4 =
      g.commitInt 0 (-4) at h
  exact h
example : totalNet [{ spendWitness with value := UInt64.ofNat (2^64 - 1) }] [] = 2^64 - 1 := by decide

end Tests.SaplingBalance
