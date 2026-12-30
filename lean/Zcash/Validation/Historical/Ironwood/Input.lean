module

public import Zcash.Primitives.Ironwood.Input
public import Zcash.Validation.Historical.ActionAuthorizationSpec

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood Zcash.Validation.Historical.ActionAuthorization
open Zcash.Pools.Orchard.Statement

/-- The selected plan already owns the ordered canonical application inputs;
only the aggregate proof span is materialized. Neither signature is a circuit input. -/
def resolvedInput (source : BundleSource) (plan : Plan) : Input :=
  ⟨source.revision, plan.actions.map ActionUse.inputs, source.proofBytes⟩

def input (source : Occurrence) (plan : Plan) : Input :=
  ⟨source.revision, plan.actions.map ActionUse.inputs, source.proofBytes⟩

@[simp] theorem input_instances (source : Occurrence) (plan : Plan) :
    (input source plan).actions.map PublicInputs.instanceValues = plan.instances :=
  List.map_map ..

end Zcash.Validation.Historical.Ironwood
