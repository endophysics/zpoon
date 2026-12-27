module

public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Core

@[expose] public section

namespace Zcash.Primitives.ChaCha20Poly1305

abbrev Key := EthLib.Key
abbrev Nonce := EthLib.Nonce
abbrev Tag := EthLib.Tag
abbrev Error := EthLib.ChaCha20Poly1305Error

abbrev checkLengths := EthLib.checkLengths
abbrev encrypt := EthLib.encrypt

/-- IETF detached decryption. Authenticates before producing plaintext. The tag
comparison is not constant-time; this is not a secret-handling wallet backend. -/
abbrev decrypt := EthLib.decrypt

inductive RawError where
  | keyWidth (actual : Nat)
  | nonceWidth (actual : Nat)
  | tagWidth (actual : Nat)
  | truncated (actual : Nat)
  | algorithm (reason : Error)
  deriving DecidableEq, Repr

/-- Check the width and use the original byte array without padding or copying. -/
def exactBytes (n : Nat) (bytes : ByteArray) (bad : Nat → RawError) :
    Except RawError (Vector UInt8 n) :=
  if h : bytes.size = n then .ok ⟨bytes.data, h⟩ else .error (bad bytes.size)

/-- Split the original wire at the start of its final sixteen bytes. A wire of
exactly sixteen bytes has an empty body, not an absent tag. -/
def splitAppended (wire : ByteArray) (enough : 16 ≤ wire.size) : ByteArray × Tag :=
  let endOfBody := wire.size - 16
  (wire.extract 0 endOfBody, ⟨(wire.extract endOfBody wire.size).data, by
    rw [ByteArray.size_data, ByteArray.size_extract, Nat.min_self]
    omega⟩)

def appendTag (ciphertext : ByteArray) (tag : Tag) : ByteArray :=
  ciphertext ++ EthLib.Base.bytesOfVector tag

/-- Raw detached decryption rejects any non-16-byte tag, in addition to
rejecting malformed keys, nonces, and out-of-domain lengths. -/
def decryptDetachedBytes (key nonce aad ciphertext tag : ByteArray) : Except RawError ByteArray := do
  let k ← exactBytes 32 key .keyWidth
  let n ← exactBytes 12 nonce .nonceWidth
  let t ← exactBytes 16 tag .tagWidth
  (decrypt k n aad ciphertext t).mapError .algorithm

/-- Raw IETF decryption with the complete tag appended at the end of the wire. -/
def decryptBytes (key nonce aad wire : ByteArray) : Except RawError ByteArray := do
  let k ← exactBytes 32 key .keyWidth
  let n ← exactBytes 12 nonce .nonceWidth
  if h : 16 ≤ wire.size then
    let (ciphertext, tag) := splitAppended wire h
    (decrypt k n aad ciphertext tag).mapError .algorithm
  else
    .error (.truncated wire.size)

/-- Raw IETF encryption, returning ciphertext followed by its 16-byte tag. -/
def encryptBytes (key nonce aad plaintext : ByteArray) : Except RawError ByteArray := do
  let k ← exactBytes 32 key .keyWidth
  let n ← exactBytes 12 nonce .nonceWidth
  let (ciphertext, tag) ← (encrypt k n aad plaintext).mapError .algorithm
  return appendTag ciphertext tag

/-- Bridge for existing recovery primitives. Use on admitted recovery requests,
where the only possible error is authentication failure. General callers must
use `decryptBytes` to distinguish malformed input and RFC length refusal. -/
def recoveryDecrypt (key nonce aad wire : ByteArray) : Option ByteArray :=
  (decryptBytes key nonce aad wire).toOption

end Zcash.Primitives.ChaCha20Poly1305
