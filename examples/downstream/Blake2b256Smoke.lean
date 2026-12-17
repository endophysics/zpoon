module

import Tests.Blake2b256Vectors
meta import Tests.Blake2b256Vectors

open Tests.Blake2b256
open Zcash.Primitives
open Zcash.Primitives.Blake2b256.Batch (planPrimitive ideal check)
open Zcash.Runtime.LegacyIdentity (encodeHex)

-- The runner supplies the exact original bytes of Zebra ZIP-244 vector 0.
-- No provider path or digest is accepted from the caller.
public def main (args : List String) : IO UInt32 := do
  let [source] := args | throw (IO.userError "expected ZIP-244 vector 0 binary")
  let shielded ← IO.FS.readBinFile source
  let requests := planPrimitive 7 3 [(personal, ByteArray.empty), (personal, offsetWitness)]
  let .ok [first, second] := check requests (ideal Blake2b256.hash requests)
    | throw (IO.userError "in-process batch failed")
  let txid ← IO.ofExcept (stagedIdentity Blake2b256.hash transparent)
  let shieldedId ← IO.ofExcept (stagedIdentity Blake2b256.hash shielded)
  let rows := hashCases Blake2b256.hash ++ publishedCases ++ counterCases ++
    [⟨"pattern-65537", "bfffc465bd1359367df1e7e8f813c2cf5d92eee870454565ec8aa10f5a91c3de",
       encodeHex (Blake2b256.hash personal (pattern 65537)).val⟩,
     ⟨"batch-empty", emptyDigest, encodeHex first.val⟩,
     ⟨"batch-offset", offsetDigest, encodeHex second.val⟩,
     ⟨"v5-2", transparentDigest, txid⟩,
     ⟨"v5-0", "552c96bd33834ba1a8a3ecd80a2c9cb41187553a3dcfe7928316bb70704b85d0", shieldedId⟩]
  IO.println (Lean.toJson rows).compress
  return if rows.all Observation.passed then 0 else 1
