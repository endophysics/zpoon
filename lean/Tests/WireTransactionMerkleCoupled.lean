module

import Zcash.Commitments.TransactionMerkle.Exec
meta import Zcash.Commitments.TransactionMerkle.Exec

namespace Tests.WireTransactionMerkleCoupled

open Zcash.Commitments.TransactionMerkle
open Zcash.Primitives.Sha256 (Digest)
open Zcash.Types (Hash32)

private def a : Hash32 := 0x5a21
private def b : Hash32 := 0x9876
private def c : Hash32 := 0x31c4

-- The literal expected bytes come from the numeric constants, not the writer.
theorem literal_parent_preimage : parentInput a b =
    ⟨#[0x21, 0x5a] ++ Array.replicate 30 0 ++ #[0x76, 0x98] ++ Array.replicate 30 0⟩ := by decide

private def observedEarlySiblings : Bool := mutationAt [a, a, b, c]

theorem early_equal_siblings_not_mutation : observedEarlySiblings = false := by decide

theorem odd_padding_not_mutation : mutationAt [a, b, c] = false := by decide

theorem final_real_pair_mutates : mutationAt [a, b, c, c] = true := by decide

-- Deliberately noncryptographic: depends on both ordered halves of pair inputs.
private def testHash (input : ByteArray) : Digest :=
  ⟨⟨#[(input[0]?.getD 0) + 1, (input[1]?.getD 0) + 2,
    (input[2]?.getD 0) + (input[32]?.getD 0) + UInt8.ofNat input.size,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl⟩

#guard (reduce testHash [a, b, c]).root == (reduce testHash [a, b, c, c]).root
#guard !(reduce testHash [a, b, c]).mutated && (reduce testHash [a, b, c, c]).mutated
#guard duplicateIds [a, b, a]
#guard !mutationAt [a, b, a, b] && (reduce testHash [a, b, a, b]).mutated

end Tests.WireTransactionMerkleCoupled
