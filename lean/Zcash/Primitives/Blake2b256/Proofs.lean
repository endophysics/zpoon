module

public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Blake2b256.Model
public import Zcash.Primitives.Blake2b256.Compression.Proofs
public import Zcash.Primitives.Blake2b256.Batch.Proofs
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Digest

@[expose] public section

namespace Zcash.Primitives.Blake2b256

namespace Exec

theorem counter (n : Nat) :
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec) = BitVec.ofNat 128 n := by
  exact EthLib.Cryptography.Hash.Blake2b.counter n

/-- The nonwrapping bound is on the mathematical message, not the batch budget. -/
theorem counter_exact (msg : ByteArray) (i : Nat) (bound : msg.size < 2^128) :
    let n := min msg.size (128 * (i + 1))
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec).toNat = n := by
  dsimp only
  rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) bound)]

theorem compression_spec (h : Vector UInt64 8) (m : Vector UInt64 16) (n : Nat) (last : Bool) :
    (compression h m n last).map UInt64.toBitVec =
      Compression.Spec.compress 12 (h.map UInt64.toBitVec) (m.map UInt64.toBitVec)
        (BitVec.ofNat 128 n) last := by
  rw [compression, Compression.compress_toBitVec, counter]

end Exec

theorem final_block (n : Nat) :
    let k := (n - 1) / 128
    Model.blockCount n = k + 1 ∧ (n = 0 ∨ 128 * k < n) ∧ n ≤ 128 * (k + 1) := by
  unfold Model.blockCount EthLib.Cryptography.Hash.Blake2b.Spec.blockCount
  omega

/-- Total equality, without a transport bound or a success assumption. -/
theorem hash_eq_model (p : Personalization) (msg : ByteArray) : hash p msg = Model.hash p msg :=
  congrArg Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.hash256_eq_spec (Blake2b.toVector p) msg)

/-- Truth of the local provider is separate from checking the ordered association. -/
theorem ideal_hash_truthful (requests : List Batch.Request) :
    Batch.Truthful Model.hash requests (Batch.ideal hash requests) := by
  rw [show hash = Model.hash from funext fun p => funext (hash_eq_model p)]
  exact Batch.ideal_truthful _ _

end Zcash.Primitives.Blake2b256
