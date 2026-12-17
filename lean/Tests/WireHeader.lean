module

import Zcash.Header.Wire.Proofs
meta import Zcash.Header.Wire.Proofs

namespace Tests.WireHeader

open Zcash.Encoding.Fields
open Zcash.Header.Wire
open Zcash.Types

private def wireHash (first last : UInt8) : ByteArray :=
  ⟨#[first] ++ Array.replicate 30 0 ++ #[last]⟩

private def nonce : ByteArray := ⟨#[0x44] ++ Array.replicate 30 0x0a ++ #[0xf4]⟩
private def fixed : ByteArray :=
  ⟨#[0xef, 0xcd, 0xab, 0x89]⟩ ++ wireHash 0x11 0xf1 ++ wireHash 0x22 0xf2 ++ wireHash 0x33 0xf3 ++
    ⟨#[0x78, 0x56, 0x34, 0x12, 0xff, 0xff, 0, 0x1d]⟩ ++ nonce
private def smallSolution : ByteArray := ⟨#[0xa1] ++ Array.replicate 34 0x7d ++ #[0xb1]⟩
private def commonSolution : ByteArray := ⟨#[0xa2] ++ Array.replicate 1342 0x6c ++ #[0xb2]⟩
private def small : ByteArray := fixed ++ ⟨#[36]⟩ ++ smallSolution
private def common : ByteArray := fixed ++ ⟨#[0xfd, 0x40, 0x05]⟩ ++ commonSolution
private def entire (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

private def fieldsMatch (view : View) (solution : ByteArray) : Bool :=
  let value := view.materialize
  decide (value.rawVersion = 0x89abcdef ∧ signedVersion value.rawVersion = -1985229329 ∧
    Hash32.toWireBytes value.parentHash = wireHash 0x11 0xf1 ∧
    Hash32.toWireBytes value.merkleRoot = wireHash 0x22 0xf2 ∧
    Hash32.toWireBytes value.commitment = wireHash 0x33 0xf3 ∧
    value.time = 0x12345678 ∧ value.nBits = 0x1d00ffff ∧ value.nonce = nonce ∧ value.solution = solution)

#guard match decodeExact (entire common) with
  | .ok view => fieldsMatch view commonSolution && decide (view.span = ⟨0, 1487⟩ ∧
      view.nonce = ⟨108, 140⟩ ∧ view.solution = ⟨143, 1487⟩ ∧ encode view.materialize = some common)
  | .error _ => false

#guard (
  let bytes := ⟨#[1, 2, 3, 4, 5]⟩ ++ small ++ ⟨#[0xf0, 0xf1]⟩
  let outer : Cursor := ⟨bytes, 5, 184⟩
  match decodePrefix outer, decodeExact { outer with limit := 182 }, decodeExact outer with
  | .ok (leadingView, next), .ok exactView, .error .trailingBytes =>
      fieldsMatch leadingView smallSolution &&
      decide (leadingView.span = ⟨5, 182⟩ ∧ leadingView.nonce = ⟨113, 145⟩ ∧
        leadingView.solution = ⟨146, 182⟩ ∧ next = { outer with position := 182 } ∧
        exactView.materialize = leadingView.materialize ∧ encode exactView.materialize = some small ∧
        encode { exactView.materialize with nonce := ByteArray.empty } = none)
  | _, _, _ => false)

#guard match decodeExact (entire (fixed ++ ⟨#[0xfd, 36, 0]⟩ ++ smallSolution)) with
  | .error .nonCanonical => true
  | _ => false

#guard match decodeExact (entire (fixed ++ ⟨#[37]⟩ ++ smallSolution)) with
  | .error .truncated => true
  | _ => false

#guard match decodeExact (entire (fixed ++ ⟨#[0]⟩)) with
  | .ok view => decide (view.span = ⟨0, 141⟩ ∧ view.materialize.solution.size = 0)
  | .error _ => false

example : ExpectedSolutionLength 200 9 1344 ∧ ExpectedSolutionLength 48 5 36 ∧
    ¬ ExpectedSolutionLength 200 9 36 ∧ ¬ ExpectedSolutionLength 48 5 1344 := by
  unfold ExpectedSolutionLength
  decide

example : VersionAtLeastFour 5 ∧ ¬ VersionAtLeastFour 0x80000004 := by
  unfold VersionAtLeastFour signedVersion
  decide

end Tests.WireHeader
