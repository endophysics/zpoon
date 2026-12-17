module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Accounting.PoolEffects.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

/-- Readback only. In particular, a missing *physical* value is not a missing
bundle. Transparent inputs of an opaque V7 bundle are not decoded here. -/
structure Facts where
  version : Nat
  branch : Nat
  present : Bool
  physical : Option Int
  spends : Nat
  outputs : Nat
  coinbase : Bool
  legacyInputs : Option Nat
  deriving DecidableEq

def Facts.balance (f : Facts) : Int := f.physical.getD 0

def Facts.flow (f : Facts) : Zcash.Accounting.PoolEffects.Flow :=
  Zcash.Accounting.PoolEffects.Flow.ofBalance f.balance

inductive SourceError where
  | malformed
  | unsupportedFormat
  | unsupportedSapling
  | resource
  deriving DecidableEq, Repr

end Zcash.Experimental.NU8.Zip219
