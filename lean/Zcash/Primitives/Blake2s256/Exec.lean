module

public import Zcash.Primitives.Blake2s256.Spec
public import Zcash.Primitives.Blake2s256.Compression.Exec

@[expose] public section

namespace Zcash.Primitives.Blake2s256
namespace Exec

open Compression (IV compress)

@[inline] def byte (bytes : ByteArray) (i : Nat) : UInt32 :=
  if h : i < bytes.size then bytes[i].toUInt32 else 0

/-- Little-endian read directly from the message; missing bytes are zero. -/
@[inline] def word (bytes : ByteArray) (offset : Nat) : UInt32 :=
  Nat.foldRev 3 (fun i _ w => (w <<< 8) ||| byte bytes (offset + i)) (byte bytes (offset + 3))

def initial (p : Personalization) : Vector UInt32 8 :=
  let h := IV.set 0 (IV[0] ^^^ 0x01010020)
  let h := h.set 6 (IV[6] ^^^ word p.val 0)
  h.set 7 (IV[7] ^^^ word p.val 4)

def block (msg : ByteArray) (k : Nat) : Vector UInt32 16 :=
  Vector.ofFn fun i => word msg (64 * k + 4 * i.val)

def compression (h : Vector UInt32 8) (m : Vector UInt32 16) (count : Nat) (last : Bool) :=
  compress 10 h m count.toUInt32 (count / 2^32).toUInt32 last

def step (msg : ByteArray) (last i : Nat) (h : Vector UInt32 8) : Vector UInt32 8 :=
  compression h (block msg i) (min msg.size (64 * (i + 1))) (i == last)

def output (h : Vector UInt32 8) : Digest :=
  let bytes := Vector.ofFn fun i : Fin 32 =>
    (h[i.val / 4] >>> UInt32.ofNat (8 * (i.val % 4))).toUInt8
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

end Exec

/-- Unkeyed sequential BLAKE2s-256 with exact-width personalization. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  let last := (msg.size - 1) / 64
  Exec.output (Nat.fold (last + 1) (fun i _ => Exec.step msg last i) (Exec.initial p))

def unpersonalized (msg : ByteArray) : Digest := hash zeroPersonalization msg

end Zcash.Primitives.Blake2s256
