module

public import Zcash.Pools.Transparent.Script.VM.SigningSpec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- Structural parsing occurs before any signature candidate is inspected. -/
def signingLayout (site : Site) (ops : Nat) (stack : List ByteArray) : Except Failure SigningLayout :=
  if site.opcode = 172 ∨ site.opcode = 173 then
    match stack with
    | key :: sig :: tail => .ok ⟨ops, [key], [sig], tail, false⟩
    | _ => .error .underflow
  else
    match stack with
    | [] => .error .underflow
    | n :: rest =>
      if n.size > 4 then .error .numeric
      else if number n < 0 ∨ 20 < number n then .error .keyCount
      else
        let nk := (number n).toNat
        let cost := ops + nk
        if cost > 201 then .error .opCount
        else match rest[nk]? with
        | none => .error .underflow
        | some m =>
          if m.size > 4 then .error .numeric
          else if number m < 0 ∨ (nk : Int) < number m then .error .signatureCount
          else
            let ns := (number m).toNat
            let remaining := rest.drop (nk + 1)
            if remaining.length ≤ ns then .error .underflow
            else .ok ⟨cost, rest.take nk, remaining.take ns, remaining.drop ns, true⟩

/-- One candidate, with attempt recorded before encoding and digest checks. -/
def checkCandidate (ctx : Context) (c : Candidate)
    (next : Except Failure Bool → Plan α) : Plan α :=
  .attempt c <|
    if c.operand.size = 0 then next (.ok false)
    else if ¬ StrictDER c.operand then next (.error .der)
    else if ¬ KeySyntax c.key then next (.ok false)
    else
      let trial := makeTrial c
      if c.operand ≠ trial.der.push trial.tag then next (.error .der)
      else if ¬ AllowedTag trial.tag then next (.error .hashType)
      else if isSingle trial.tag ∧ ctx.outputCount ≤ ctx.inputIndex then next (.error .single)
      else .verify trial (fun b => next (.ok b))

/-- The key list supplies a structural termination measure, not execution fuel. -/
def searchCandidates (ctx : Context) (site : Site) (si ki : Nat)
    (sigs keys : List ByteArray) (next : Except Failure Bool → Plan α) : Plan α :=
  match sigs with
  | [] => next (.ok true)
  | sig :: more =>
    if keys.length < sigs.length then next (.ok false)
    else match keys with
    | [] => next (.ok false)
    | key :: rest =>
      checkCandidate ctx ⟨site, si, ki, sig, key⟩ fun r =>
        match r with
        | .error e => next (.error e)
        | .ok b => searchCandidates ctx site (if b then si + 1 else si) (ki + 1)
            (if b then more else sig :: more) rest next
termination_by keys.length

def signing (ctx : Context) (site : Site) (ops : Nat)
    (stack : List ByteArray) : Plan (Nat × List ByteArray) :=
  match signingLayout site ops stack with
  | .error e => .done (.error e)
  | .ok l =>
    if ctx.requireAll = true ∧ ¬ OperandPolicy l then .done (.error .hashType)
    else searchCandidates ctx site 0 0 l.signatures l.keys fun r =>
      match r with
      | .error e => .done (.error e)
      | .ok b => .done (finish site l.ops l.tail l.multi b)

end Zcash.Pools.Transparent.Script.VM
