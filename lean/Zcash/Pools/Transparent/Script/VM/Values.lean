module

public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- Script numbers are little-endian sign-magnitude; negative zero decodes as zero.
    Width restrictions belong to individual opcodes, not this decoder. -/
def number (value : ByteArray) : Int := Id.run do
  if value.size == 0 then return 0
  let last := (value[value.size - 1]!).toNat
  let mut magnitude : Nat := last % 128
  for i in [0:value.size - 1] do
    magnitude := magnitude * 256 + (value[value.size - 2 - i]!).toNat
  if last ≥ 128 then return -(Int.ofNat magnitude)
  return Int.ofNat magnitude

/-- Canonical stack Boolean. -/
def boolean (b : Bool) : ByteArray :=
  if b then ByteArray.mk #[1] else ByteArray.empty

/-- Script truth tests all bytes, treating the negative-zero encoding as false. -/
def truth (value : ByteArray) : Bool := Id.run do
  for i in [0:value.size] do
    let b := (value[i]!).toNat
    if b != 0 && !(i + 1 == value.size && b == 128) then return true
  return false

private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then [] else UInt8.ofNat (n % 256) :: digits fuel (n / 256)

/-- Minimal sign-magnitude encoding of an integer. -/
@[no_expose]
def encodeNumber (n : Int) : ByteArray := Id.run do
  let magnitude := n.natAbs
  if magnitude == 0 then return ByteArray.empty
  let mut bytes := (digits (magnitude + 1) magnitude).toArray
  let last := bytes[bytes.size - 1]!.toNat
  if last ≥ 128 then
    bytes := bytes.push (if n < 0 then 128 else 0)
  else if n < 0 then
    bytes := bytes.set! (bytes.size - 1) (UInt8.ofNat (last + 128))
  return ByteArray.mk bytes

end Zcash.Pools.Transparent.Script.VM
