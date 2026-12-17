module

import Zcash.Types
import Zcash.Encoding.Fields.Exec
import Zcash.Transaction.Proofs
import Zcash.Validation.Historical.Exec
meta import Zcash.Types
meta import Zcash.Encoding.Fields.Exec
meta import Zcash.Transaction.Proofs
meta import Zcash.Validation.Historical.Exec

namespace Tests.Representations

open Zcash.Types Zcash.Transaction

private def display : String := "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def word : Hash32 :=
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
private def raw : ByteArray := ByteArray.mk #[
  0x1f,0x1e,0x1d,0x1c,0x1b,0x1a,0x19,0x18,0x17,0x16,0x15,0x14,0x13,0x12,0x11,0x10,
  0x0f,0x0e,0x0d,0x0c,0x0b,0x0a,0x09,0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01,0x00]

#guard Hash32.ofWireBytes raw == some word
#guard Hash32.toWireBytes word == raw
#guard Hash32.ofDisplayHex display == some word
#guard Hash32.displayHex word == display
#guard (Hash32.ofDisplayHex display.toUpper).isNone
#guard (Hash32.ofDisplayHex ("0" ++ display)).isNone
#guard (Hash32.ofWireBytes (raw.extract 0 31)).isNone
#guard (Hash32.ofWireBytes (raw.push 0)).isNone

private def left : OutPoint := ⟨0xffff, 0xffffffff⟩
private def right : OutPoint := ⟨0x10000, 0⟩

example : compare left right = .lt := by decide
example : left.key + 1 = right.key := by decide
example : compare ({ hash := word, index := 1 } : OutPoint) ⟨word, 0xffffffff⟩ = .lt := by decide

/-- A maximum index with the wrong hash is not the coinbase sentinel. -/
example : checkCoinbaseLayout ⟨[⟨[⟨1, 0xffffffff⟩]⟩]⟩ = .firstNotCoinbase := by decide
example : checkCoinbaseLayout ⟨[⟨[nullPrevout]⟩]⟩ = .pass := by decide
example : checkCoinbaseLayout ⟨[⟨[nullPrevout]⟩, ⟨[ordinaryPrevout, nullPrevout]⟩]⟩ = .laterNullPrevout := by decide

open Zcash.Validation.Historical in
private def historicalOutpoints : Bool :=
  let omitted : Output := ⟨1, ByteArray.empty.push 0x6a⟩
  let spendable : Output := ⟨2, ByteArray.empty⟩
  let transaction : Zcash.Validation.Historical.Transaction :=
    ⟨word, 1, false, 0, 0, 42, 0, [], [omitted, spendable], by decide, [], 0, [], [], none, none, none, none⟩
  let (table, added) := addOutputs transaction 1 false 4294967294 ∅ 0 transaction.outputs (by decide)
  table.size == 1 && table[({ hash := word, index := 0xffffffff } : OutPoint)]?.isSome &&
    table[({ hash := word, index := 0 } : OutPoint)]?.isNone && added == 3

#guard historicalOutpoints

open Zcash.Accounting Zcash.Encoding.Fields

private def negativeWord : Cursor := ⟨ByteArray.mk #[255,255,255,255,255,255,255,255], 0, 8⟩
#guard (match readI64 negativeWord with | .ok (value, _) => value == -1 | .error _ => false)
example : checkedAmount true (-1) = some (-1) := by decide
example : checkedAmount false (-1) = none := by decide

end Tests.Representations
