module

public import Zcash.Pools.Sapling.Statement.Concrete
public import Zcash.Validation.Historical.SaplingPlanSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling.Statement
open SaplingAuthorization (outputKey)

/-- The format-independent proof consequence of a source-selected Output.
The caller's occurrence certificate retains the owning history, indexed call
and actual extractor return. Neither the binding secret nor a signature
message is needed to interpret this opening. -/
structure SaplingOutputOpening (verify : String → List BaseField → ByteArray → Prop)
    (raw : ByteArray) (index : Nat) (leaf : BaseField) (inputs : OutputInputs) (proof : Span)
    (assignment : List OutputWitness) (w : OutputWitness) : Prop where
  commitment : inputs.cmu = leaf
  admitted : inputs.Admitted Coordinates.group
  verifiedProof : verify outputKey inputs.instanceValues (proof.extract raw)
  atWitness : assignment[index]? = some w
  meaning : OutputMeaning Coordinates.group Concrete.primitives inputs w

end Zcash.Validation.Historical.UtxoProvenance
