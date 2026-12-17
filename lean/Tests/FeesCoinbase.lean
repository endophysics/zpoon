module

import Zcash.Transaction.V7.Coinbase.Proofs
meta import Zcash.Transaction.V7.Coinbase.Proofs

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields

private def run (bytes : ByteArray) : Option View := decode 2100000000000000 ⟨bytes, 0, bytes.size⟩

-- Height 1, zero subsidy, empty deposits, data, and signals.
private def emptyBody : ByteArray := ⟨#[1,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0]⟩
#guard (run emptyBody).isSome
#guard (run (emptyBody ++ ⟨#[0]⟩)).isNone
#guard (run ⟨#[0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0]⟩).isNone
-- A nonempty signal list requires its 16-byte digest.
#guard (run ⟨#[1,0,0,0, 0,0,0,0,0,0,0,0, 0,0,1, 2,3]⟩).isNone
#guard (run ⟨#[1,0,0,0, 0,0,0,0,0,0,0,0, 0,0,1, 2,3,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩).isSome
-- Deposits cannot exceed the subsidy, nor use an unassigned ID.
#guard (run ⟨#[1,0,0,0, 0,0,0,0,0,0,0,0, 1,0, 1,0,0,0,0,0,0,0, 0,0]⟩).isNone
#guard (run ⟨#[1,0,0,0, 1,0,0,0,0,0,0,0, 1,2, 1,0,0,0,0,0,0,0, 0,0]⟩).isNone
#guard (run ⟨#[1,0,0,0, 1,0,0,0,0,0,0,0, 1,0, 1,0,0,0,0,0,0,0, 0,0]⟩).isSome
-- Noncanonical zero count.
#guard (run ⟨#[1,0,0,0, 0,0,0,0,0,0,0,0, 253,0,0, 0,0]⟩).isNone
end Zcash.Transaction.V7.Coinbase
