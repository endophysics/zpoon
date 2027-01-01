import Ironwood.Snark.Verifier.KeyDigest

namespace Zcash.Primitives.Ironwood

open Zcash.Common.Blake2b
open Zcash.Snark

/-- The suffix length is carried through the original 128-byte block loop.
The erased equality prevents a caller from supplying an inconsistent counter. -/
private def hashBlocksSized (h : Vector UInt64 8) (counter : Nat) (rest : List UInt8)
    (size : Nat) (length : rest.length = size) : Vector UInt64 8 :=
  if size ≤ 128 then
    compress h (loadBlock rest) (counter + size) true
  else
    hashBlocksSized (compress h (loadBlock (rest.take 128)) (counter + 128) false)
      (counter + 128) (rest.drop 128) (size - 128) (by rw [List.length_drop, length])
termination_by size
decreasing_by omega

private theorem hashBlocksSized_eq (h : Vector UInt64 8) (counter : Nat) (rest : List UInt8)
    (size : Nat) (length : rest.length = size) :
    hashBlocksSized h counter rest size length = hashBlocks h counter rest := by
  rw [hashBlocksSized, hashBlocks, length]
  split
  · rfl
  · rw [hashBlocksSized_eq]
termination_by size
decreasing_by omega

/-- Same RFC 7693 blocks, last flag and 128-bit counter, with one length traversal. -/
def digest64Linear (personal : Vector UInt8 16) (msg : List UInt8) : Vector UInt8 64 :=
  finalBytes (hashBlocksSized (initialState 64 personal) 0 msg msg.length rfl)

theorem digest64Linear_eq (personal : Vector UInt8 16) (msg : List UInt8) :
    digest64Linear personal msg = digest64 personal msg := by
  rw [digest64Linear, digest64, hashBlocksSized_eq]

/-- The byte length prefix, exact UTF-8 bytes, personalization and field reduction
are those of the selected transcript. Only block traversal is replaced. -/
def keyDigestLinear (description : String) : Fp :=
  challengeOfDigest (digest64Linear verifyKeyPersonal (keyDigestPreimage description))

theorem keyDigestLinear_eq (description : String) : keyDigestLinear description = keyDigest description := by
  rw [keyDigestLinear, keyDigest, digest64Linear_eq]

end Zcash.Primitives.Ironwood
