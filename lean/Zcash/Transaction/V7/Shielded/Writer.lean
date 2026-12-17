module

public import Zcash.Transaction.V7.Shielded.Spec
public import Zcash.Pools.Sapling.WireV5.Exec
public import Zcash.Pools.Orchard.WireV5.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

def Signature.append (out : ByteArray) (r : SignatureValue) : ByteArray :=
  appendBytes (appendVarBytes out r.info) r.signature

structure Payloads where
  effect : ByteArray
  auth : ByteArray
  deriving DecidableEq

def Payloads.cursor (b : ByteArray) : Cursor := ⟨b, 0, b.size⟩

namespace Sapling
open Zcash.Pools.Sapling.WireV5

def appendEffects (out : ByteArray) (v : Value) :=
  appendCounted (appendCounted out Spend.append v.spends) Output.append v.outputs

def appendAuth (out : ByteArray) (a : Auth ByteArray) :=
  let out := match a.anchor with | none => out | some bytes => appendBytes out bytes
  let out := appendElements appendBytes out a.spendProofs
  let out := appendElements Signature.append out a.spendSigs
  let out := appendElements appendBytes out a.outputProofs
  Signature.append out a.binding

def encode (v : Value) : Except DecodeError Payloads :=
  if v.WellFormed then .ok ⟨appendEffects .empty v, appendAuth .empty v.auth⟩
  else .error .nonCanonical

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5

def appendEffects (out : ByteArray) (v : Value) :=
  appendLE (appendCounted out Action.append v.actions) 1 v.flags.toNat

def appendAuth (out : ByteArray) (a : Auth ByteArray) :=
  let out := appendVarBytes (appendBytes out a.anchor) a.proof
  Signature.append (appendElements Signature.append out a.actionSigs) a.binding

def encode (pool : Pool) (v : Value) : Except DecodeError Payloads :=
  if v.WellFormed pool then .ok ⟨appendEffects .empty v, appendAuth .empty v.auth⟩
  else .error .nonCanonical

end Protocol
end Zcash.Transaction.V7.Shielded
