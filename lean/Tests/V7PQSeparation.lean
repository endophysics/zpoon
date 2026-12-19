module

public import Zcash.Experimental.NU8.Authorization.PQ.VM
meta import Zcash.Experimental.NU8.Authorization.PQ.VM

@[expose] public section

namespace Tests.V7PQSeparation
open Zcash.Experimental.NU8.Authorization.PQ.VM

def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
def push (data : ByteArray) : Push := ⟨⟨0, 0, 0, 0, 0⟩, data⟩
def input (signature : ByteArray) : Input :=
  ⟨[push signature, push (bytes (List.replicate 40 1))], push (bytes [186, 145])⟩

def outcome : Plan → String
  | .done (.ok _) => "ok"
  | .done (.error .budget) => "budget"
  | .done (.error .verify) => "verify-error"
  | .done (.error .conditional) => "conditional"
  | .done (.error .elementSize) => "element-size"
  | .done (.error .falseTop) => "false-top"
  | .done (.error _) => "other-error"
  | .hash .. => "hash"
  | .verify _ _ _ k => "call/" ++ match k false with
    | .done (.ok _) => "ok"
    | .done (.error .verify) => "verify-error"
    | _ => "other"

def report : IO Unit := do
  IO.println s!"budget: {budget 7811} {budget 7812} {budget 999999}"
  IO.println s!"dead: {checks (bytes [0, 99, 186, 104, 81])}"
  let bad := match parse (bytes [81]) ByteArray.empty with
    | .error .commitment => "commitment-error"
    | .error _ => "other-error"
    | .ok _ => "opened"
  IO.println s!"commitment: {bad}"
  IO.println s!"empty: {outcome (execute ⟨0, 0⟩ 0 (input ByteArray.empty))}"
  let signature := bytes (List.replicate 7812 1)
  IO.println s!"budget-check: {outcome (execute ⟨0, 0⟩ 0 (input signature))}"
  IO.println s!"false: {outcome (execute ⟨0, 0⟩ 7812 (input signature))}"
  let localRun := fun arg body => outcome (execute ⟨0, 0⟩ 0 ⟨[push arg], push (bytes body)⟩)
  IO.println s!"strict: {localRun (bytes [2]) [99, 104, 81]}"
  IO.println s!"ifdup: {localRun (bytes (List.replicate 521 0)) [115, 117, 81]}"
  IO.println s!"clean: {localRun (bytes [2]) [81]}"

end Tests.V7PQSeparation

def main : IO Unit := Tests.V7PQSeparation.report
