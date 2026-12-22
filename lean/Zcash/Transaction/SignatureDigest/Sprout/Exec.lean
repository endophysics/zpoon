module

public import Zcash.Transaction.SignatureDigest.Sprout.Context
public import Zcash.Transaction.SignatureDigest.V3.Exec
public import Zcash.Primitives.Sha256.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction.Transparent.Wire
open Zcash.Transaction.SignatureDigest.V3 (isNone isSingle anyoneCanPay)

inductive Error where
  | inputIndex
  | missingSingleOutput
  | sentinelAnyoneCanPay
  | missingAuthorization
  deriving DecidableEq, Repr

def check (view : Legacy.View) (ctx : Context) : Except Error Unit := do
  match ctx.target with
  | .transparent i _ _ =>
    if i ≥ view.inputs.length then throw .inputIndex
  | .noTransparentInput => pure ()
  if isSingle ctx.rawHashType then
    match selectedIndex ctx with
    | none => throw .missingSingleOutput
    | some i => if i ≥ view.outputs.length then throw .missingSingleOutput
  if anyoneCanPay ctx.rawHashType && (selectedIndex ctx).isNone then
    throw .sentinelAnyoneCanPay
  match view with
  | .v1 _ => pure ()
  | .effectiveV2 body =>
    if !body.joinSplits.isEmpty && body.authorization.isNone then
      throw .missingAuthorization

def appendInput (ctx : Context) (out : ByteArray) (entry : Nat × InputView) : ByteArray :=
  let (i, input) := entry
  let out := appendUInt32 (input.previousOutput.hash.appendWireBytes out) input.previousOutput.index
  let selected := selectedIndex ctx == some i
  let out := appendVarBytes out (if selected then selectedScript ctx else ByteArray.empty)
  appendUInt32 out (if !selected && (isNone ctx.rawHashType || isSingle ctx.rawHashType)
    then 0 else input.sequence)

def selectedInputs (view : Legacy.View) (ctx : Context) : List (Nat × InputView) :=
  let indexed := view.inputs.zipIdx.map (fun (input, i) => (i, input))
  if anyoneCanPay ctx.rawHashType then
    indexed.filter (fun entry => selectedIndex ctx == some entry.1)
  else indexed

def appendOutput (view : Legacy.View) (out : ByteArray) (output : OutputView) : ByteArray :=
  appendVarBytes (appendI64 out output.value) (output.scriptPubKey.extract view.cursor.bytes)

def appendNullOutput (out : ByteArray) : ByteArray :=
  appendVarBytes (appendI64 out (-1)) ByteArray.empty

def outputBytes (view : Legacy.View) (ctx : Context) : ByteArray :=
  if isNone ctx.rawHashType then
    appendCompactSize64 ByteArray.empty 0
  else if isSingle ctx.rawHashType then
    match selectedIndex ctx with
    | none => ByteArray.empty
    | some i =>
      let out := appendCompactSize64 ByteArray.empty (i + 1)
      let out := (List.range i).foldl (fun out _ => appendNullOutput out) out
      match view.outputs[i]? with
      | none => out
      | some output => appendOutput view out output
  else
    view.outputs.foldl (appendOutput view) (appendCompactSize64 ByteArray.empty view.outputs.length)

def joinSplitBytes (view : Legacy.View) : ByteArray :=
  match view with
  | .v1 _ => ByteArray.empty
  | .effectiveV2 body =>
    let out := appendCompactSize64 ByteArray.empty body.joinSplits.length
    let out := body.joinSplits.foldl (fun out js => out.fastAppend (js.span.extract body.bytes)) out
    if body.joinSplits.isEmpty then out else
      match body.authorization with
      | none => out
      | some auth => (out.fastAppend (auth.publicKey.extract body.bytes)).fastAppend
          (List.replicate 64 (0 : UInt8)).toByteArray

def inputBytes (view : Legacy.View) (ctx : Context) : ByteArray :=
  let inputs := selectedInputs view ctx
  inputs.foldl (appendInput ctx) (appendCompactSize64 ByteArray.empty inputs.length)

/-- Serialize the selected original fields; neither amount nor branch is used. -/
def preimage (view : Legacy.View) (ctx : Context) : Except Error ByteArray := do
  check view ctx
  let out := appendUInt32 ByteArray.empty view.version.original
  let out := out.fastAppend (inputBytes view ctx)
  let out := out.fastAppend (outputBytes view ctx)
  let out := appendUInt32 out view.lockTime
  let out := out.fastAppend (joinSplitBytes view)
  pure (appendUInt32 out ctx.rawHashType)

/-- The SHA interpretation denotes one primitive application; the second
application consumes exactly the first application's raw bytes. -/
def digest (sha : Zcash.Primitives.Sha256.Interpretation) (view : Legacy.View)
    (ctx : Context) : Except Error Zcash.Primitives.Sha256.Digest := do
  let bytes ← preimage view ctx
  pure (sha (sha bytes).val)

end Zcash.Transaction.SignatureDigest.Sprout
