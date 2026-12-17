module

public import Zcash.Primitives.Blake2b256.Spec
public import Zcash.Primitives.Blake2b256.Compression.Exec

@[expose] public section

namespace Zcash.Primitives.Blake2b256

namespace Exec

open Compression (IV compress)

@[inline] def byte (bytes : ByteArray) (i : Nat) : UInt64 :=
  if h : i < bytes.size then bytes[i].toUInt64 else 0

/-- Read from the original buffer. The last block needs no padding allocation. -/
@[inline] def word (bytes : ByteArray) (offset : Nat) : UInt64 :=
  Nat.foldRev 7 (fun i _ w => (w <<< 8) ||| byte bytes (offset + i)) (byte bytes (offset + 7))

def initial (p : Personalization) : Vector UInt64 8 :=
  let h := IV.set 0 (IV[0] ^^^ 0x01010020)
  let h := h.set 6 (IV[6] ^^^ word p.val 0)
  h.set 7 (IV[7] ^^^ word p.val 8)

def block (msg : ByteArray) (k : Nat) : Vector UInt64 16 :=
  Vector.ofFn fun i => word msg (128 * k + 8 * i.val)

def compression (h : Vector UInt64 8) (m : Vector UInt64 16) (count : Nat) (last : Bool) :=
  compress 12 h m count.toUInt64 (count / 2^64).toUInt64 last

def step (msg : ByteArray) (last i : Nat) (h : Vector UInt64 8) : Vector UInt64 8 :=
  compression h (block msg i) (min msg.size (128 * (i + 1))) (i == last)

def output (h : Vector UInt64 8) : Digest :=
  let bytes := Vector.ofFn fun i : Fin 32 =>
    (h[i.val / 8] >>> UInt64.ofNat (8 * (i.val % 8))).toUInt8
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

end Exec

/-- Pure personalized BLAKE2b-256. Saturating subtraction reserves one final
block even for empty input. `Nat.fold` compiles to a tail-recursive loop. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  let last := (msg.size - 1) / 128
  Exec.output (Nat.fold (last + 1) (fun i _ => Exec.step msg last i) (Exec.initial p))

end Zcash.Primitives.Blake2b256
