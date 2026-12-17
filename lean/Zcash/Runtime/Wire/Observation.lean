module

public import Lean.Data.Json
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Transaction.Supported.Spec

public section

namespace Zcash.Runtime.Wire.Observation

open Lean Zcash.Encoding.Fields Zcash.Pools Zcash.Transaction Zcash.Types
open Zcash.Runtime.LegacyIdentity (encodeHex)

def location (span : Span) : Json := toJson #[span.start, span.stop]
private def sliceFields (bytes : ByteArray) (span : Span) : List (String × Json) :=
  [("location", location span), ("wireHex", toJson (encodeHex (span.extract bytes)))]
def slice (bytes : ByteArray) (span : Span) : Json := Json.mkObj (sliceFields bytes span)
def scalar [ToJson α] (bytes : ByteArray) (span : Span) (value : α) : Json :=
  Json.mkObj (("value", toJson value) :: sliceFields bytes span)
private def countSpan (start value : Nat) : Span := ⟨start, start + compactSizeWidth value⟩
def count (bytes : ByteArray) (start value : Nat) : Json :=
  scalar bytes (countSpan start value) value
def wireHash (value : Hash32) : String := encodeHex value.toWireBytes
private def hashSlice (start : Nat) (value : Hash32) : Json :=
  Json.mkObj [("location", location ⟨start, start + 32⟩), ("wireHex", toJson (wireHash value))]
private def indexed (bytes : ByteArray) (index : Nat) (span : Span) : Json :=
  Json.mkObj (("index", toJson index) :: sliceFields bytes span)
def indexedFields (bytes : ByteArray) (index : Nat) (span : Span)
    (fields : List (String × Json)) : Json :=
  Json.mkObj (("index", toJson index) :: sliceFields bytes span ++ fields)
def optional (f : α → Json) (value : Option α) : Json := value.elim Json.null f

/-- Report effect and authorization occurrences in lockstep. Checked
serialization reports the whole writer result separately. -/
private def withAuth (effects : List α) (proofs signatures : List Span)
    (render : α → Nat → Option Span → Option Span → Json) : List Json :=
  go effects proofs signatures 0 []
where
  go : List α → List Span → List Span → Nat → List Json → List Json
    | [], _, _, _, reversed => reversed.reverse
    | effect :: rest, proofs, signatures, index, reversed =>
        go rest (proofs.drop 1) (signatures.drop 1) (index + 1)
          (render effect index proofs.head? signatures.head? :: reversed)

private def inputStart (view : Transparent.Wire.InputView) : Nat :=
  view.scriptSig.start - compactSizeWidth view.scriptSig.length - 36
private def inputSpan (view : Transparent.Wire.InputView) : Span :=
  ⟨inputStart view, view.scriptSig.stop + 4⟩
private def outputStart (view : Transparent.Wire.OutputView) : Nat :=
  view.scriptPubKey.start - compactSizeWidth view.scriptPubKey.length - 8

def transparent (bytes : ByteArray) (inputCountStart : Nat)
    (inputs : List Transparent.Wire.InputView) (outputs : List Transparent.Wire.OutputView) : Json :=
  let outputCountStart := inputs.getLast?.elim (countSpan inputCountStart inputs.length).stop
    (fun input => input.scriptSig.stop + 4)
  Json.mkObj [
    ("inputCount", count bytes inputCountStart inputs.length),
    ("inputs", toJson (inputs.mapIdx fun index view =>
      let span := inputSpan view
      indexedFields bytes index span [
        ("previousHash", hashSlice span.start view.previousOutput.hash),
        ("previousIndex", scalar bytes ⟨span.start + 32, span.start + 36⟩ view.previousOutput.index.toNat),
        ("scriptSigLength", count bytes (span.start + 36) view.scriptSig.length),
        ("scriptSig", slice bytes view.scriptSig),
        ("sequence", scalar bytes ⟨view.scriptSig.stop, span.stop⟩ view.sequence.toNat)])),
    ("outputCount", count bytes outputCountStart outputs.length),
    ("outputs", toJson (outputs.mapIdx fun index view =>
      let start := outputStart view
      indexedFields bytes index ⟨start, view.scriptPubKey.stop⟩ [
        ("value", scalar bytes ⟨start, start + 8⟩ view.value),
        ("scriptPubKeyLength", count bytes (start + 8) view.scriptPubKey.length),
        ("scriptPubKey", slice bytes view.scriptPubKey)]))]

def sapling (bytes : ByteArray) (view : Sapling.WireV5.View) : Json :=
  let outputCountStart := view.spends.getLast?.elim (countSpan view.span.start view.spends.length).stop
    (·.span.stop)
  let spends := withAuth view.spends view.spendProofs view.spendAuthSigs fun spend index proof signature =>
    let start := spend.span.start
    indexedFields bytes index spend.span [
      ("cv", hashSlice start spend.cv), ("nullifier", hashSlice (start + 32) spend.nullifier),
      ("rk", hashSlice (start + 64) spend.rk),
      ("proof", optional (indexed bytes index) proof),
      ("spendAuthSig", optional (indexed bytes index) signature)]
  let outputs := withAuth view.outputs view.outputProofs [] fun output index proof _ =>
    let start := output.span.start
    indexedFields bytes index output.span [
      ("cv", hashSlice start output.cv), ("cmu", hashSlice (start + 32) output.cmu),
      ("ephemeralKey", hashSlice (start + 64) output.ephemeralKey),
      ("encryptedCiphertext", slice bytes output.encCiphertextSpan),
      ("outCiphertext", slice bytes output.outCiphertextSpan),
      ("proof", optional (indexed bytes index) proof)]
  Json.mkObj [
    ("spendCount", count bytes view.span.start view.spends.length), ("spends", toJson spends),
    ("outputCount", count bytes outputCountStart view.outputs.length), ("outputs", toJson outputs),
    ("valueBalance", optional (fun (value, span) => scalar bytes span value) view.balance),
    ("sharedAnchor", optional (fun (anchor, span) => hashSlice span.start anchor) view.anchor),
    ("bindingSig", optional (slice bytes) view.bindingSig)]

/-- Physical readback for one selected Orchard-protocol component. The caller
supplies the role and, when needed, attaches the component's original extent. -/
def actionBundleFields (bytes : ByteArray) (view : Orchard.WireV5.View) : List (String × Json) :=
  let signatures := view.tail.elim [] (·.actionSigs)
  let actions := withAuth view.actions [] signatures fun action index _ signature =>
    let start := action.span.start
    indexedFields bytes index action.span [
      ("cv", hashSlice start action.cv), ("nullifier", hashSlice (start + 32) action.nullifier),
      ("rk", hashSlice (start + 64) action.rk), ("cmx", hashSlice (start + 96) action.cmx),
      ("ephemeralKey", hashSlice (start + 128) action.ephemeralKey),
      ("encryptedCiphertext", slice bytes action.encCiphertext),
      ("outCiphertext", slice bytes action.outCiphertext),
      ("spendAuthSig", optional (indexed bytes index) signature)]
  [("actionCount", count bytes view.span.start view.actions.length), ("actions", toJson actions),
   ("flags", optional (fun tail => scalar bytes tail.flagsSpan tail.flags.toNat) view.tail),
   ("valueBalance", optional (fun tail => scalar bytes tail.balanceSpan tail.balance) view.tail),
   ("anchor", optional (fun tail => hashSlice tail.anchorSpan.start tail.anchor) view.tail),
   ("proofLength", optional (fun tail => scalar bytes tail.proofLengthSpan tail.proof.length) view.tail),
   ("proof", optional (fun tail => slice bytes tail.proof) view.tail),
   ("bindingSig", optional (fun tail => slice bytes tail.bindingSig) view.tail)]

def classification : Supported.View → String
  | .legacy (.v1 _) => "v1"
  | .legacy (.effectiveV2 _) => "effective-v2"
  | .v3 _ => "v3"
  | .v4 _ => "v4"
  | .v5 _ => "v5"
  | .v6 _ => "v6"

abbrev Failure := String × String

def fieldFailure : DecodeError → Failure
  | .truncated => ("wire", "truncated")
  | .nonCanonical => ("wire", "nonCanonical")
  | .outOfRange => ("wire", "outOfRange")
  | .invalidCursor => ("wire", "invalidCursor")
  | .trailingBytes => ("wire", "trailing")
  | .resourceRefused => ("resource", "budget")

private def envelopeFailure : Envelope.Error → Failure
  | .version .truncated => ("wire", "versionTruncated")
  | .group .truncated => ("wire", "groupTruncated")
  | .version error | .group error => fieldFailure error
  | .trailingBytes => ("wire", "trailing")

def v5Failure : V5.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => ("wire", "unsupported")
  | .malformed error => fieldFailure error
  | .resourceRefused => ("resource", "budget")

def v6Failure : V6.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => ("wire", "unsupported")
  | .malformed error => fieldFailure error
  | .resourceRefused => ("resource", "budget")

def supportedFailure : Supported.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => ("wire", "unsupported")
  | .trailingBytes => ("wire", "trailing")
  | .v5 error => v5Failure error
  | .v6 error => v6Failure error
  | .v1 .resourceRefused | .effectiveV2 .resourceRefused | .v3 .resourceRefused |
    .v4 .resourceRefused => ("resource", "budget")
  | _ => ("wire", "malformed")

end Zcash.Runtime.Wire.Observation
