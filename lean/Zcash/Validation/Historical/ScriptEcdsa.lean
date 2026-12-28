module

public import Zcash.Primitives.EthLib.Cryptography.Secp256k1.Ecdsa
public import Zcash.Pools.Transparent.Script.VM.Meaning

@[expose] public section

namespace Zcash.Validation.Historical.ScriptEcdsa

open Zcash.Pools.Transparent.Script
open EthLib.Cryptography.Secp256k1

/-- Canonical DER syntax on the raw bytes, without a Script hash-type byte.
The width bounds are those of a pair of 256-bit scalars with possible sign
padding. In particular DER zero is syntactically valid but not a scalar. -/
def DerSyntax (der : ByteArray) : Prop :=
  8 ≤ der.size ∧ der.size ≤ 72 ∧ byte der 0 = 48 ∧ byte der 1 = der.size - 2 ∧
  let r := byte der 3
  5 + r < der.size ∧
  let s := byte der (5 + r)
  r + s + 6 = der.size ∧ byte der 2 = 2 ∧ 0 < r ∧ byte der 4 < 128 ∧
  (r ≤ 1 ∨ byte der 4 ≠ 0 ∨ 128 ≤ byte der 5) ∧
  byte der (r + 4) = 2 ∧ 0 < s ∧ byte der (r + 6) < 128 ∧
  (s ≤ 1 ∨ byte der (r + 6) ≠ 0 ∨ 128 ≤ byte der (r + 7))

instance (der : ByteArray) : Decidable (DerSyntax der) := by
  unfold DerSyntax
  infer_instance

/-- Unsigned, big-endian value; no field or scalar reduction. -/
def be (bytes : ByteArray) : Nat := EthLib.Base.ByteOrder.ofBE bytes.data.toList

/-- Read the two unsigned integers after the canonical DER check. Range
admission is separate from syntax and precedes any scalar conversion. -/
def decodeDer (der : ByteArray) : Option (Nat × Nat) :=
  if DerSyntax der then
    let r := byte der 3
    some (be (der.extract 4 (4 + r)), be (der.extract (r + 6) der.size))
  else none

/-- Translate only parity-consistent hybrid encodings. Other forms are left
unchanged for the SEC1 decoder, which also rejects infinity as a public key. -/
def canonicalKey (key : ByteArray) : Option ByteArray :=
  let tag := byte key 0
  if key.size = 65 ∧ (tag = 6 ∨ tag = 7) then
    if byte key 64 % 2 = tag % 2 then some (key.set! 0 4) else none
  else some key

/-- SEC1 compressed and uncompressed keys, and historical hybrid keys. -/
def decodeKey (key : ByteArray) : Option Point := do
  let canonical ← canonicalKey key
  (Point.decode canonical).toOption

inductive WidthError where
  | digest (actual : Nat)
  deriving DecidableEq, BEq, Repr

/-- The selected verification equation accepts the entire scalar range,
including high-S. `digest` is an already-computed raw message, not a preimage. -/
def verifySized (key der : ByteArray) (digest : Vector UInt8 32) : Bool :=
  match decodeDer der with
  | none => false
  | some (r, s) =>
    match decodeKey key with
    | none => false
    | some q => Ecdsa.verify q digest r s

/-- A transport error is distinct from a negative verification. -/
def verifyChecked (key der digest : ByteArray) : Except WidthError Bool :=
  if width : digest.size = 32 then .ok (verifySized key der ⟨digest.data, width⟩)
  else .error (.digest digest.size)

/-- Total raw verification, in key / raw DER / raw digest order. An incorrect
width returns `false`; use `verifyChecked` when accepting external messages. -/
def verify (key der digest : ByteArray) : Bool :=
  (verifyChecked key der digest).toOption.getD false

/-- Replace only verification meaning, leaving every existing hash meaning. -/
def interpretation (base : VM.Primitives) : VM.Primitives := {base with verify}

/-- A reached verification uses its exact trial (including site and operand)
and the supplied digest. Neither an unowned event nor an invalid width is a
local negative verification. -/
def localAnswer : VM.Event → Option VM.Event
  | .verify trial digest _ =>
    (verifyChecked trial.candidate.key trial.der digest).toOption.map (.verify trial digest)
  | _ => none

end Zcash.Validation.Historical.ScriptEcdsa
