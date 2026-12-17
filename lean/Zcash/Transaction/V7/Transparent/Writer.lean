module

public import Zcash.Transaction.V7.Transparent.Spec
public import Zcash.Transaction.Transparent.Wire.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

def appendInput (out : ByteArray) (x : Input) :=
  appendUInt32 (appendUInt32 (Hash32.appendWireBytes out x.previousOutput.hash)
    x.previousOutput.index) x.sequence

def appendPQ (out : ByteArray) (x : PQOutput) :=
  let out := appendI64 out x.value
  let out := appendLE out 1 x.format.toNat
  let out := appendLE out 1 x.scheme.toNat
  Hash32.appendWireBytes out x.commitment

def appendRecord (out : ByteArray) (x : AuthValue) :=
  appendVarBytes (appendVarBytes out x.info) x.scriptSig

def appendLock (out : ByteArray) (lock : Option UInt32) :=
  match lock with
  | none => out
  | some t => appendUInt32 out t

def appendEffects (out : ByteArray) (v : Value) :=
  let out := appendCounted out appendInput v.inputs
  let out := appendCounted out Zcash.Transaction.Transparent.Wire.appendOutput v.outputs
  let out := appendCounted out appendInput v.pqInputs
  let out := appendCounted out appendPQ v.pqOutputs
  appendLock out v.lockTime

def appendAuth (out : ByteArray) (a : Auth ByteArray) :=
  appendElements appendRecord (appendElements appendRecord out a.legacy) a.pq

structure Payloads where
  effect : ByteArray
  auth : Option ByteArray
  deriving DecidableEq

def Payloads.cursor (b : ByteArray) : Cursor := ⟨b, 0, b.size⟩

def encode (v : Value) : Except DecodeError Payloads :=
  if v.WellFormed then .ok ⟨appendEffects .empty v, v.auth.map (appendAuth .empty)⟩
  else .error .nonCanonical

end Zcash.Transaction.V7.Transparent
