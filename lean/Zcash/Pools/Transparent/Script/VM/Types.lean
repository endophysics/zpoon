module

public import Zcash.Pools.Transparent.Script.Spec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

inductive Phase where
  | unlock | lock | redeem
  deriving DecidableEq, BEq, Repr

inductive Policy where
  | sprout | zip | modern
  deriving DecidableEq, BEq, Repr

/-- The non-script fields observable at a single input. The surrounding
occurrence owns the transaction and the entire previous-output vector. -/
structure Context where
  inputIndex : Nat
  outputCount : Nat
  lockTime : Nat
  sequence : Nat
  policy : Policy := .modern
  requireAll : Bool := false
  deriving DecidableEq, BEq

structure Site where
  phase : Phase
  program : ByteArray
  pc : Nat
  opcode : Nat
  ordinal : Nat
  deriving DecidableEq, BEq

structure Candidate where
  site : Site
  signatureIndex : Nat
  keyIndex : Nat
  operand : ByteArray
  key : ByteArray
  deriving DecidableEq, BEq

structure Trial where
  candidate : Candidate
  der : ByteArray
  tag : UInt8
  deriving DecidableEq, BEq

inductive Algorithm where
  | ripemd160 | sha1 | sha256 | hash160 | hash256
  deriving DecidableEq, BEq, Repr

def Algorithm.width : Algorithm → Nat
  | .sha256 | .hash256 => 32
  | _ => 20

inductive Failure where
  | scriptSize | malformed | elementSize | opCount | disabled | invalid | stackSize
  | underflow | numeric | conditional | verify | returned | lockTime | der | hashType
  | single | keyCount | signatureCount | falseTop | pushOnly
  deriving DecidableEq, BEq, Repr

/-- A reached candidate is observable even when no digest is requested.
The digest belongs to the individual verification, not the input as a whole. -/
inductive Event where
  | attempt (candidate : Candidate)
  | hash (site : Site) (algorithm : Algorithm) (input output : ByteArray)
  | verify (trial : Trial) (digest : ByteArray) (result : Bool)
  deriving DecidableEq, BEq

/-- Only the result of the pending operation can select the continuation.
The caller builds the ZIP message from the transaction occurrence and tag. -/
inductive Plan (α : Type) where
  | done (result : Except Failure α)
  | attempt (candidate : Candidate) (next : Plan α)
  | hash (site : Site) (algorithm : Algorithm) (input : ByteArray) (resume : ByteArray → Plan α)
  | verify (trial : Trial) (resume : Bool → Plan α)

/-- An ordered path through a suspension tree. No operation can share a
receipt with its successor. Primitive meanings are deliberately separate. -/
inductive Runs : Plan α → List Event → Except Failure α → Prop where
  | done : Runs (.done result) [] result
  | attempt : Runs next tail result → Runs (.attempt c next) (.attempt c :: tail) result
  | hash : output.size = a.width → Runs (k output) tail result →
      Runs (.hash s a input k) (.hash s a input output :: tail) result
  | verify : digest.size = 32 → Runs (k b) tail result →
      Runs (.verify t k) (.verify t digest b :: tail) result

end Zcash.Pools.Transparent.Script.VM
