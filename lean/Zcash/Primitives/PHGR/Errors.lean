module

@[expose] public section

namespace Zcash.Primitives.PHGR

inductive DecodeError where
  | length
  | tag
  | coordinate
  | curve
  | subgroup
  deriving DecidableEq, Repr

inductive CheckError where
  | keyIdentity
  | keyLength
  | keyLayout
  | keyPoint
  | proof (error : DecodeError)
  | arity
  | scalar
  | commitmentA
  | commitmentB
  | commitmentC
  | divisibility
  | consistency
  deriving DecidableEq, Repr

end Zcash.Primitives.PHGR
