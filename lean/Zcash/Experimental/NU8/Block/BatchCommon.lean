module

public import Zcash.Primitives.Blake2b256.Batch.Exec
public import Zcash.Primitives.Sha256.Batch.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Batch

/-- Only successfully checked replies are required to be correct. -/
def BlakeSuccess (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply) : Prop :=
  ∀ requests digests, Zcash.Primitives.Blake2b256.Batch.check requests (exchange requests) = .ok digests →
    digests = requests.map (fun request => hash request.personalization request.input)

def ShaSuccess (sha : Zcash.Primitives.Sha256.Interpretation)
    (exchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply) : Prop :=
  ∀ requests digests, Zcash.Primitives.Sha256.Batch.check requests (exchange requests) = .ok digests →
    digests = requests.map (fun request => sha request.input)

end Zcash.Experimental.NU8.Block.Batch
