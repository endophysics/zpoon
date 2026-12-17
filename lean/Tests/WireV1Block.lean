module

import Zcash.Block.V1.LocalityProofs
import Zcash.Block.V1.ValueProofs
import Tests.WireV1BlockFixtures
meta import Zcash.Block.V1.LocalityProofs
meta import Zcash.Block.V1.ValueProofs
meta import Tests.WireV1BlockFixtures

namespace Tests.WireV1Block

open Zcash.Encoding.Fields
open Zcash.Block.V1
open Tests.WireV1BlockFixtures

private def whole (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
private def shift (offset : Nat) (span : Span) : Span := ⟨span.start + offset, span.stop + offset⟩

private def spansMatch (offset : Nat) (view : View) : Bool :=
  decide (view.span = shift offset ⟨0, 307⟩ ∧ view.header.span = shift offset ⟨0, 177⟩ ∧
    view.countSpan = shift offset ⟨177, 178⟩ ∧
    view.transactions.map (·.span) = expectedTransactionSpans.map (shift offset) ∧
    view.transactions.map (fun tx => tx.inputs.map (·.scriptSig)) =
      expectedInputSpans.map (·.map (shift offset)) ∧
    view.transactions.map (fun tx => tx.outputs.map (·.scriptPubKey)) =
      expectedOutputSpans.map (·.map (shift offset)))

private def fieldsMatch (value : Value) : Bool :=
  let txs := value.transactions
  decide (value.header.rawVersion = 5 ∧ value.header.time = 0x12345678 ∧
    value.header.nBits = 0x2007ffff ∧
    txs.map (·.lockTime) = [0x12345678, 0x76543210] ∧
    txs.map (fun tx => tx.inputs.map (·.scriptSig)) = [[⟨#[0xa1, 0xa2]⟩], [⟨#[0xb1]⟩]] ∧
    txs.map (fun tx => tx.outputs.map (·.value)) = [[5], [-2]] ∧
    txs.map (fun tx => tx.outputs.map (·.scriptPubKey)) =
      [[⟨#[0x51, 0xac]⟩], [⟨#[0x52, 0x53, 0x54, 0xae]⟩]])

#guard match decodeExact (whole payload) with
  | .error _ => false
  | .ok view => spansMatch 0 view && fieldsMatch (View.materialize view) &&
    decide (encode (View.materialize view) = some payload)

#guard (
  let a : Cursor := whole (⟨#[9, 8, 7]⟩ ++ payload ++ ⟨#[0x90]⟩)
  let a := { a with position := 3 }
  let b : Cursor := ⟨⟨#[0x88, 0x99, 0xaa]⟩ ++ payload ++ ⟨#[0xa1, 0xb2, 0xc3, 0xd4, 0xe5]⟩, 3, 314⟩
  let exactB := { b with limit := 310 }
  match decodePrefix a, decodePrefix b, decodeExact exactB, decodeExact b with
  | .ok (viewA, endA), .ok (viewB, endB), .ok exactViewB, .error (.malformed .trailingBytes) =>
      spansMatch 3 viewA && spansMatch 3 viewB &&
      decide (endA = { a with position := 310 } ∧ endB = { b with position := 310 } ∧
        viewB.cursor = b ∧ viewB.header.cursor = b ∧ exactViewB = View.replaceSource viewA exactB ∧
        View.materialize viewA = View.materialize viewB ∧
        View.materialize exactViewB = View.materialize viewA ∧
        viewB.transactions.map (fun tx => (tx.cursor.bytes, tx.cursor.limit)) = [(b.bytes, 314), (b.bytes, 314)])
  | _, _, _, _ => false)

-- Count widths are raw grammar. Empty blocks and ten-byte transactions are
-- representable; neither is being claimed to pass admission.
#guard match decodeExact (whole (header ++ ⟨#[0]⟩)) with
  | .ok view => decide (view.transactions = [] ∧ view.countSpan = ⟨177, 178⟩)
  | .error _ => false

#guard match decodeExact (whole (header ++ ⟨#[1]⟩ ++ minimal)) with
  | .ok view => decide (view.transactions.map (·.span.length) = [10])
  | .error _ => false

#guard (
  let bodies := (List.replicate 253 minimal).foldl (· ++ ·) ByteArray.empty
  match decodeExact (whole (header ++ ⟨#[0xfd, 0xfd, 0]⟩ ++ bodies)) with
  | .ok view => decide (view.countSpan = ⟨177, 180⟩ ∧ view.transactions.length = 253 ∧
      (view.transactions[252]?.map (·.span)) = some ⟨2700, 2710⟩ ∧ view.transactions[253]?.isNone)
  | .error _ => false)

#guard match decodeExact (whole (header ++ ⟨#[0xfd, 0, 0]⟩)) with
  | .error (.malformed .nonCanonical) => true
  | _ => false

#guard match decodeExactWithBudget 1 (whole payload) with
  | .error .resourceRefused => true
  | _ => false

#guard match decodeExact { (whole payload) with limit := 306 } with
  | .error (.transaction 1 (.malformed .truncated)) => true
  | _ => false

#guard match decodeExact (whole (header ++ ⟨#[2]⟩ ++ first ++ ⟨#[1, 0, 0, 0x80, 0, 0, 0, 0, 0, 0]⟩)) with
  | .error (.transaction 1 (.unsupportedVersion word)) => decide (word.original = 0x80000001)
  | _ => false

end Tests.WireV1Block
