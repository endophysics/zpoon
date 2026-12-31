module

public import Zcash.Pools.Orchard.Recovery.Local

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.LocalExec

/-- Use the same ownership order as historical selected replay. Only hashes
reach the last arm. An owned failure never leaves that branch. -/
def answer (op : Recovery.Operation) : Option ByteArray :=
  match Recovery.selectedAnswer Recovery.localAnswer op with
  | some owned => owned
  | none => Recovery.concreteAnswer op

structure Stop where
  stage : Recovery.Error
  operation : Option String := none
  calls : List Recovery.Call := []
  deriving DecidableEq

/-- Execute the existing dependent plan once while retaining the reached
conversation, including the prefix of a failed execution. -/
def execute (program : Recovery.Plan α) (calls : List Recovery.Call := []) : Except Stop (α × List Recovery.Call) :=
  match program with
  | .done a => .ok (a, calls.reverse)
  | .failed stage => .error ⟨stage, none, calls.reverse⟩
  | .request op next =>
    if !decide op.Valid then .error ⟨.transcript, some op.role, calls.reverse⟩ else
    match answer op with
    | none => .error ⟨Recovery.Plan.failure op, some op.role, calls.reverse⟩
    | some out =>
      if out.size = op.width then execute (next out) (⟨op.role, op.input, out⟩ :: calls)
      else .error ⟨.transcript, some op.role, calls.reverse⟩

def recover (input : Recovery.Input) : Except Stop (Recovery.Note × List Recovery.Call) :=
  execute (Recovery.plan input)

end Zcash.Pools.Orchard.Recovery.LocalExec
