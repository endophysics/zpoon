module

public import Zcash.Validation.Historical.ActionAuthorizationSpec

@[expose] public section

namespace Zcash.Validation.Historical.Pallas

open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

/-- The arithmetic interface at the existing Action boundary. Neither verifier
    results nor a binding key are inputs to an implementation. -/
structure Realization where
  group : GroupOps
  decoder : PointDecoder
  faithful : FaithfulPointDecoder decoder
  laws : GroupLaws group

end Zcash.Validation.Historical.Pallas
