module

@[expose] public section

namespace Zcash.Primitives.Groth16

inductive DecodeError where
  | proofLength | keyLength | icLength
  | invalidG1 | invalidG2 | infinity | subgroup
  deriving Repr, DecidableEq

inductive CheckError where
  | key : DecodeError → CheckError
  | proof : DecodeError → CheckError
  | equation
  deriving Repr, DecidableEq

end Zcash.Primitives.Groth16
