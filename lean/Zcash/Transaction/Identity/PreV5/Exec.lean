import Zcash.Transaction.Identity.PreV5.Spec
import Zcash.Transaction.Supported.Exec

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Digest Interpretation)
open Zcash.Types (Hash32)

/-- Neither a reversal nor a text encoding sits between the two hash calls. -/
def doubleDigest (sha : Interpretation) (bytes : ByteArray) : Digest :=
  sha (sha bytes).val

def identify (sha : Interpretation) (bytes : ByteArray) : Hash32 :=
  (doubleDigest sha bytes).toHash32

/-- Refuse representations outside the supported union. Framing establishes
which complete interval to hash without using any reconstructed encoding. -/
def decodeExact (sha : Interpretation) (cursor : Cursor) :
    Except Supported.Error (Hash32 × Supported.View) := do
  let view ← Supported.decodeExact cursor
  pure (identify sha (originalBytes cursor), view)

end Zcash.Transaction.Identity.PreV5
