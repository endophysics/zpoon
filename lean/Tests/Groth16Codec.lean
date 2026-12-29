module

import Zcash.Primitives.Groth16.Codec
meta import Zcash.Primitives.Groth16.Codec

namespace Tests.Groth16Codec

open Zcash.Pools.Sapling Zcash.Primitives.Groth16 EthLib.Base

private def word (n value : Nat) := bytesOfVector (ByteOrder.toBE n value)

private def splice (raw : ByteArray) (i : Nat) (replacement : ByteArray) :=
  raw.extract 0 i ++ replacement ++ raw.extract (i + replacement.size) raw.size

private def check (tag : String) (p : Bool) : IO Unit :=
  unless p do throw (IO.userError tag)

private def expect (tag : String) (why : DecodeError) (result : Except DecodeError α) : IO Unit :=
  match result with
  | .error e => check s!"{tag}: expected {repr why}, got {repr e}" (decide (e = why))
  | .ok _ => throw (IO.userError s!"{tag}: accepted")

private def get (tag : String) (result : Except DecodeError α) : IO α :=
  match result with
  | .error e => throw (IO.userError s!"{tag}: {repr e}")
  | .ok a => pure a

private def key (k : SaplingCircuitKind) (raw : ByteArray) : IO Unit := do
  let n := k.arity + 1
  let vk ← get "selected key" (selectedKey k)
  check "SDK prefix differs" (vk.key.encode == raw && vk.key.ic.length == n)
  expect "missing final IC byte" .keyLength (decodeKey n (raw.extract 0 (raw.size - 1)))
  expect "standalone trailing" .keyLength (decodeKey n (raw.push 7))
  let (prefixKey, used) ← get "prefix" (decodeKeyPrefix n (raw.push 7))
  check "prefix consumed proving parameters" (prefixKey.encode == raw && used == raw.size)
  expect "other IC size" .icLength (decodeKey n (splice raw 864 (word 4 (n + 1))))
  expect "untrusted IC count" .icLength (decodeKey n (splice raw 864 (word 4 (2^32 - 1))))
  expect "infinite IC" .infinity (decodeKey n (splice raw 868 (KeyWire.infinity 96)))
  let fixed := splice (splice raw 0 (KeyWire.infinity 96)) 192 (KeyWire.infinity 192)
  let parsed ← get "admissible fixed infinities" (decodeKey n fixed)
  check "fixed infinity round trip" (parsed.alpha.isInfinity && parsed.beta.isInfinity && parsed.encode == fixed)
  expect "infinity payload" .invalidG2 (decodeKey n (splice fixed 383 (word 1 1)))
  expect "unexpected compression" .invalidG1 (decodeKey n (splice raw 0 (word 1 128)))
  expect "unexpected sort flag" .invalidG2 (decodeKey n (splice raw 192 (word 1 32)))
  expect "unreduced coordinate" .invalidG1 (decodeKey n (splice raw 0 (word 48 EthLib.Cryptography.Bls.Fp.modulus)))
  expect "off-curve pair" .invalidG1 (decodeKey n (splice raw 0 (word 96 0)))
  expect "finite G1 outside subgroup" .subgroup (decodeKey n (splice raw 0 (word 96 2)))
  IO.println s!"verified {used} VK bytes, {n} IC points and framing, point and role controls"

private def proof (raw : ByteArray) : IO Unit := do
  expect "short proof" .proofLength (decodeProof (raw.extract 0 191))
  expect "trailing proof" .proofLength (decodeProof (raw.push 1))
  for (i, n) in [(0, 48), (48, 96), (144, 48)] do
    let identity := word 1 192 ++ word (n - 1) 0
    expect s!"identity at {i}" .infinity (decodeProof (splice raw i identity))
    let bad := if i == 48 then DecodeError.invalidG2 else .invalidG1
    expect s!"identity with payload at {i}" bad (decodeProof (splice raw i (word 1 192 ++ word (n - 1) 1)))
    expect s!"missing compression at {i}" bad (decodeProof (splice raw i (word 1 0)))
  expect "compressed G1 outside subgroup" .subgroup (decodeProof (splice raw 0 (word 48 (2^383))))
  let p ← get "original after refusal" (decodeProof raw)
  check "original proof round trip" (p.encode == raw)
  IO.println "verified 192 proof bytes after A/B/C, size, flag and subgroup controls"

def run (args : List String) : IO Unit := do
  let [dir, sample] := args | throw (IO.userError "expected VK directory and raw proof file")
  key .spend (← IO.FS.readBinFile (System.FilePath.mk dir / "spend.vk"))
  key .output (← IO.FS.readBinFile (System.FilePath.mk dir / "output.vk"))
  proof (← IO.FS.readBinFile sample)

end Tests.Groth16Codec

public def main (args : List String) : IO Unit := Tests.Groth16Codec.run args
