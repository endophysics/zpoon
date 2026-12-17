module

import Zcash.Validation.Historical.V1BlockProjectionExec
import Tests.WireV1BlockFixtures
meta import Zcash.Validation.Historical.V1BlockProjectionExec
meta import Tests.WireV1BlockFixtures

namespace Tests.WireV1BlockProjection

open Zcash.Encoding.Fields
open Zcash.Validation.Historical.V1BlockProjection
open Zcash.Validation.Historical.BlockProjection
open Tests.WireV1BlockFixtures

-- Distinguish all original byte domains at a nonzero offset with a suffix.
-- These callbacks instrument their requested preimages, not cryptographic validity.
#guard (
  let cursor : Cursor := ⟨⟨#[9, 0x83, 0xff]⟩ ++ payload ++ ⟨#[0xdd, 0xab]⟩, 3, 312⟩
  let digests : Digests :=
    { rawSha256 := fun bytes => if bytes == payload then 7 else 0
      headerId := fun bytes => if bytes == header then 11 else 0
      transactionId := fun bytes => if bytes == first then 17 else if bytes == second then 29 else 0 }
  match decodePrefix digests cursor with
  | .ok ((block, view), next) =>
      decide (view.span = ⟨3, 310⟩ ∧ next.position = 310 ∧ block.rawSize = 307 ∧
        view.transactions.map (·.span) = [⟨181, 245⟩, ⟨245, 310⟩] ∧
        block.rawSha256 = 7 ∧ block.hash = 11 ∧ block.version = 5 ∧
        block.transactions.map (fun tx => (tx.hash, tx.rawSize)) = [(17, 64), (29, 65)])
  | .error _ => false)

end Tests.WireV1BlockProjection
