module

public import Zcash.Pools.Transparent.Spec

@[expose] public section

namespace Zcash.Upgrades.Seeded

open Zcash.Pools.Transparent

/-- A configured NU5 execution policy, not a public-network upgrade. -/
inductive Revision where
  | configuredNu5
  | testMaturity101
  deriving DecidableEq, BEq

def activationHeight : Nat := 200

/-- Only the two declared configured policies have wire codes. -/
def fromWire (code : UInt8) : Option Revision :=
  if code.toNat = 0 then some .configuredNu5
  else if code.toNat = 1 then some .testMaturity101
  else none

@[simp] theorem wireSupported (code : UInt8) :
    (fromWire code).isSome = true ↔ code.toNat = 0 ∨ code.toNat = 1 := by
  by_cases baseline : code.toNat = 0
  · simp [fromWire, baseline]
  · by_cases revision : code.toNat = 1 <;> simp [fromWire, baseline, revision]

/-- The configured seeded deployment's transparent maturity rule. -/
def configuredNu5Maturity : MaturityPolicy :=
  { coinbaseMaturity := fun _ => 100 }

/-- A test-only domain-policy revision with a candidate-height boundary. -/
def testMaturity101 : MaturityPolicy :=
  { coinbaseMaturity := fun candidateHeight =>
      if activationHeight ≤ candidateHeight.toNat then 101 else 100 }

/-- Named domain-policy revisions are selected here, above transparent validation. -/
def maturityPolicy : Revision → MaturityPolicy
  | .configuredNu5 => configuredNu5Maturity
  | .testMaturity101 => testMaturity101

/-- Resolve the wire package to the transparent domain policy it selects. -/
def selectMaturityPolicy (code : UInt8) : Option MaturityPolicy :=
  (fromWire code).map maturityPolicy

end Zcash.Upgrades.Seeded
