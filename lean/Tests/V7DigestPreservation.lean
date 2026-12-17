module

import Tests.HistoricalSourceDomain
import Zcash.Experimental.NU8.Fees.ModernExec
meta import Tests.HistoricalSourceDomain
meta import Zcash.Experimental.NU8.Fees.ModernExec

open Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Experimental.NU8.Fees
open Zcash.Validation.Historical
open Tests.HistoricalSourceDomain (nu8Parent)

namespace Tests.V7DigestPreservation

-- The transparent output-only framing is the established type-0 fixture:
-- one legacy output of seven units with script OP_1, no inputs or PQ items.
private def header : ByteArray :=
  ⟨#[7,0,0,128, 32,163,135,135, 91,22,165,55, 0,0,0,0]⟩
private def empty : ByteArray := header ++ ⟨#[0,0,0]⟩
-- Coinbase with one unit of subsidy, all removed. Unlike the empty
-- declaration, this supplies both source and sink for the direction check.
private def removal : ByteArray := header ++
  ⟨#[2, 1,0,1,0,0,0,0,0,0,0, 6,0,255,255,255,255,255,255,255,255,
     1, 1,0,15, 1,0,0,0, 1,0,0,0,0,0,0,0, 0,0,0, 0]⟩
private def transparent : ByteArray := header ++
  ⟨#[0, 1,0,0,14, 0,1,7,0,0,0,0,0,0,0,1,81,0,0, 0]⟩
private def cursor (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError name)
  IO.println (name ++ "=passed")

private def feeBinding (raw : ByteArray) (refusal : Option String) : Bool :=
  match declare7 2100000000000000 (cursor raw) with
  | .ok view =>
      match bind7 2100000000000000 (cursor raw) view with
      | .ok _ => refusal.isNone
      | .error reason => refusal == some reason
  | .error _ => false

private def zeroHash (_ : ByteArray) : Zcash.Primitives.Sha256.Digest :=
  ⟨⟨Array.replicate 32 0⟩, by decide⟩

private def nu8Refused : Bool :=
  match MixedBlockValidation.prepare zeroHash (fun _ => zeroHash) nu8Parent (cursor empty) 0 with
  | .error (.prepare (.unsupported .nu8)) => true
  | _ => false

#eval check "fee-removal-positive" (feeBinding removal none)
#eval check "fee-empty-direction" (feeBinding empty (some "direction"))
#eval check "fee-transparent-refused" (feeBinding transparent (some "transparent"))
#eval check "complete-nu8-refused" nu8Refused

end Tests.V7DigestPreservation
