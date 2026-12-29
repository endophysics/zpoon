module

public import Zcash.Pools.Sapling.Circuit.BlakeWitness
public import Zcash.Pools.Sapling.Circuit.BlakeSpend
public import Zcash.Pools.Sapling.Circuit.WitnessPatch

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS
open Zcash.Primitives.Blake2s256

/-- Appending one action's exact Boolean words to a contiguous patch. -/
def appendAction (get : Lookup) (start : Nat) (acc : Array Fr) (a : Action) : Array Fr :=
  let val := (a.digits (WitnessPatch.overlay get start acc)).toNat
  acc ++ Array.ofFn (fun i : Fin a.size => bit (val.testBit i.val))

/-- Construct the contiguous auxiliary patch directly from ambient bit ports.
    Each addition or XOR evaluates its operands once against the prefix already written. -/
def compileValues (p : Personalization) (start : Nat) (input : Vector Wire 512) (get : Lookup) : Array Fr :=
  (actions p start input).foldl (appendAction get start) #[]

end Zcash.Pools.Sapling.Circuit.Blake

namespace Zcash.Pools.Sapling.Circuit.System

open R1CS Zcash.Primitives

/-- The selected CRH IVK allocation begins immediately after the packed `nk` ports. -/
def ivkValues (σ : Var → Fr) : Array Fr :=
  Blake.compileValues SaplingPRF.ivkPersonalization 3579 Blake.Spend.ivkInput σ

/-- The selected PRF NF allocation begins immediately after the packed `rho` ports. -/
def nfValues (σ : Var → Fr) : Array Fr :=
  Blake.compileValues SaplingPRF.nfPersonalization 77678 Blake.Spend.nfInput σ

end Zcash.Pools.Sapling.Circuit.System
