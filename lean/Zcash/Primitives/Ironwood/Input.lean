module

public import Zcash.Pools.Orchard.Statement.Spec

@[expose] public section

namespace Zcash.Primitives.Ironwood

open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (CircuitRevision SourceProofLength)

/-- The mathematical arguments of one verification. The enclosing source
certificate owns the occurrence and the signatures, not the proof system. -/
structure Input where
  revision : CircuitRevision
  actions : List PublicInputs
  proof : ByteArray

/-- Interface of the deployed post-NU6.3 verifier, before parsing a proof.
In particular this does not assert a verifier verdict or an extraction. -/
structure Supported (b : Input) : Prop where
  revision : b.revision = .postNu63
  count : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16
  length : SourceProofLength b.actions.length b.proof.size
  domain : ∀ i ∈ b.actions, i.CircuitDomain .postNu63

end Zcash.Primitives.Ironwood
