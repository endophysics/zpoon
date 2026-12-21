module

public import Zcash.Transaction.SignatureDigest.Sprout.Context
public import Zcash.Primitives.Sha256.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Words
open Zcash.Encoding.Fields
open Zcash.Transaction.Transparent.Wire (InputView OutputView)
open Zcash.Transaction.SignatureDigest.V3

/-- The selected ordinal controls both the script substitution and the
sequence rule. These fields are specified independently of the writer. -/
def InputFields (ctx : Context) (i : Nat) (input : InputView) (bytes : ByteArray) : Prop :=
  ∃ outpoint scriptLength sequence,
    OutPointBytes input.previousOutput outpoint ∧
    CompactSizeBytes
      (if selectedIndex ctx = some i then selectedScript ctx else ByteArray.empty).size
      scriptLength ∧
    UInt32Bytes
      (if selectedIndex ctx ≠ some i ∧ (isNone ctx.rawHashType ∨ isSingle ctx.rawHashType)
       then 0 else input.sequence) sequence ∧
    OrderedJoin [outpoint, scriptLength,
      if selectedIndex ctx = some i then selectedScript ctx else ByteArray.empty, sequence] bytes

inductive InputFieldList (ctx : Context) : List (Nat × InputView) → List ByteArray → Prop where
  | nil : InputFieldList ctx [] []
  | cons {entry entries bytes fields} :
      InputFields ctx entry.1 entry.2 bytes → InputFieldList ctx entries fields →
      InputFieldList ctx (entry :: entries) (bytes :: fields)

/-- Original ordinal occurrences selected before input rewriting. -/
def SourceInputs (view : Legacy.View) (ctx : Context) : List (Nat × InputView) :=
  let occurrences := view.inputs.zipIdx.map (fun (input, i) => (i, input))
  if anyoneCanPay ctx.rawHashType then
    occurrences.filter (fun entry => selectedIndex ctx == some entry.1)
  else occurrences

/-- Counted sequence of ordinal-tagged transformed input fields. -/
def InputVector (view : Legacy.View) (ctx : Context) (bytes : ByteArray) : Prop :=
  ∃ count fields,
    CompactSizeBytes (SourceInputs view ctx).length count ∧
    InputFieldList ctx (SourceInputs view ctx) fields ∧
    OrderedJoin (count :: fields) bytes

/-- Original output amount and exact source script with canonical framing. -/
def OutputFields (view : Legacy.View) (output : OutputView) (bytes : ByteArray) : Prop :=
  ∃ amount length,
    I64Bytes output.value amount ∧
    CompactSizeBytes (output.scriptPubKey.extract view.cursor.bytes).size length ∧
    OrderedJoin [amount, length, output.scriptPubKey.extract view.cursor.bytes] bytes

inductive OutputFieldList (view : Legacy.View) : List OutputView → List ByteArray → Prop where
  | nil : OutputFieldList view [] []
  | cons {output outputs bytes fields} :
      OutputFields view output bytes → OutputFieldList view outputs fields →
      OutputFieldList view (output :: outputs) (bytes :: fields)

/-- A SINGLE padding slot is the serialized null transaction output. -/
def NullOutput (bytes : ByteArray) : Prop :=
  ∃ amount length, I64Bytes (-1) amount ∧ CompactSizeBytes 0 length ∧
    OrderedJoin [amount, length] bytes

/-- NONE removes outputs, SINGLE retains the original selected ordinal with
null padding, and all other base modes retain the whole original sequence. -/
def OutputVector (view : Legacy.View) (ctx : Context) (bytes : ByteArray) : Prop :=
  if isNone ctx.rawHashType then CompactSizeBytes 0 bytes
  else if isSingle ctx.rawHashType then
    ∃ i output count padding selected,
      selectedIndex ctx = some i ∧ view.outputs[i]? = some output ∧
      CompactSizeBytes (i + 1) count ∧ NullOutput padding ∧
      OutputFields view output selected ∧
      OrderedJoin (count :: ((List.range i).map (fun _ => padding) ++ [selected])) bytes
  else
    ∃ count fields,
      CompactSizeBytes view.outputs.length count ∧
      OutputFieldList view view.outputs fields ∧ OrderedJoin (count :: fields) bytes

/-- The legacy JoinSplit extension commits the original descriptions and key,
but replaces the transaction signature by 64 zero bytes. -/
def JoinSplitVector (view : Legacy.View) (bytes : ByteArray) : Prop :=
  match view with
  | .v1 _ => bytes = ByteArray.empty
  | .effectiveV2 body =>
    ∃ count,
      CompactSizeBytes body.joinSplits.length count ∧
      OrderedJoin
        (count :: (body.joinSplits.map (fun js => js.span.extract body.bytes) ++
          if body.joinSplits.isEmpty then [] else
            match body.authorization with
            | none => []
            | some auth => [auth.publicKey.extract body.bytes,
                (List.replicate 64 (0 : UInt8)).toByteArray])) bytes

/-- Abstract natural-index helper domain, excluding sentinel ACP which would
index the sentinel in C++. The C++ unsigned-index correspondence additionally
requires at most 0xffffffff inputs; this is not authorization eligibility. -/
def ContextValid (view : Legacy.View) (ctx : Context) : Prop :=
  (match ctx.target with
   | .noTransparentInput => True
   | .transparent i _ _ => i < view.inputs.length) ∧
  (if isSingle ctx.rawHashType then
    match ctx.target with
    | .noTransparentInput => False
    | .transparent i _ _ => i < view.outputs.length
   else True) ∧
  (match ctx.target with
   | .noTransparentInput => anyoneCanPay ctx.rawHashType = false
   | .transparent _ _ _ => True) ∧
  (match view with
   | .v1 _ => True
   | .effectiveV2 body => body.joinSplits ≠ [] → body.authorization ≠ none)

/-- Representation bounds for the source relations; no validity or monetary
consensus claim is implied. -/
def Bounds (view : Legacy.View) (ctx : Context) : Prop :=
  (selectedScript ctx).size ≤ maxCompactSize64 ∧
  (SourceInputs view ctx).length ≤ maxCompactSize64 ∧
  (match view with
   | .v1 _ => True
   | .effectiveV2 body => body.joinSplits.length ≤ maxCompactSize64) ∧
  view.outputs.length ≤ maxCompactSize64 ∧
  ∀ output ∈ view.outputs,
    I64InRange output.value ∧
    (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64

instance (view : Legacy.View) (ctx : Context) : Decidable (Bounds view ctx) := by
  unfold Bounds
  cases view <;> infer_instance

/-- Independent ordered field relation for the complete signing message. -/
def Preimage (view : Legacy.View) (ctx : Context) (bytes : ByteArray) : Prop :=
  ContextValid view ctx ∧
  ∃ version inputs outputs lock joins raw,
    UInt32Bytes view.version.original version ∧
    InputVector view ctx inputs ∧
    OutputVector view ctx outputs ∧
    UInt32Bytes view.lockTime lock ∧
    JoinSplitVector view joins ∧
    UInt32Bytes ctx.rawHashType raw ∧
    OrderedJoin [version, inputs, outputs, lock, joins, raw] bytes

/-- Two explicit SHA-256 applications over the independently specified
preimage. The interpretation supplies the primitive's truthfulness. -/
def DigestSpec (sha : Zcash.Primitives.Sha256.Interpretation)
    (view : Legacy.View) (ctx : Context) (digest : Zcash.Primitives.Sha256.Digest) : Prop :=
  ∃ bytes first, Preimage view ctx bytes ∧ first = sha bytes ∧ digest = sha first.val

end Zcash.Transaction.SignatureDigest.Sprout
