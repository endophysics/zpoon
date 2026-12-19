module

public import Zcash.Pools.Transparent.Script.Spec
public import Zcash.Pools.Transparent.Script.VM.Local

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM

open Zcash.Pools.Transparent.Script (Instruction)
open Zcash.Pools.Transparent.Script.VM (Stack encodeNumber)

/- Data and pure encodings shared by the instruction relation and interpreter.
   No scanner, executable VM transition or foreign operation is imported. -/
structure Context where
  lockTime : Nat
  sequence : Nat
  deriving DecidableEq, BEq, Repr

structure Push where
  instruction : Instruction
  data : ByteArray
  deriving DecidableEq, BEq

structure Input where
  arguments : List Push
  body : Push
  deriving DecidableEq, BEq

structure Site where
  pc : Nat
  opcode : Nat
  ordinal : Nat
  deriving DecidableEq, BEq, Repr

inductive Event where
  | hash (site : Site) (double : Bool) (input output : ByteArray)
  | verify (site : Site) (key signature : ByteArray) (accepted : Bool)
  deriving DecidableEq, BEq

structure State where
  pc : Nat := 0
  ops : Nat := 0
  stack : Stack := []
  alt : Stack := []
  branches : List Bool := []

def stackBytes (s : State) : Nat :=
  (s.stack.foldl (fun n x => n + x.size) 0) + (s.alt.foldl (fun n x => n + x.size) 0)

def pushData (program : ByteArray) (ins : Instruction) : ByteArray :=
  if ins.opcode ≤ 78 then program.extract ins.payloadStart ins.payloadStop
  else if ins.opcode = 79 then encodeNumber (-1)
  else encodeNumber (Int.ofNat (ins.opcode - 80))

def minimalPush (op : Nat) (data : ByteArray) : Bool :=
  if data.size = 0 then op == 0
  else if data.size = 1 && (data[0]!).toNat ≥ 1 && (data[0]!).toNat ≤ 16 then
    op == (data[0]!).toNat + 80
  else if data.size = 1 && (data[0]!).toNat = 129 then op == 79
  else if data.size ≤ 75 then op == data.size
  else if data.size ≤ 255 then op == 76
  else if data.size ≤ 65535 then op == 77
  else op == 78

end Zcash.Experimental.NU8.Authorization.PQ.VM
