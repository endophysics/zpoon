module

public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Block.BatchCommon
public import Zcash.Primitives.Sha256.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Digest
open Zcash.Primitives

/-- The shared pure SHA-256 implementation, in raw FIPS digest byte order. -/
def sha : Sha256.Interpretation := Sha256.hash

/-- Replies preserve request order and echo the complete request. -/
def send (sha : Sha256.Interpretation) : Block.Staged.ShaExchange := Sha256.Batch.ideal sha

end Zcash.Experimental.NU8.Acceptance.Digest
