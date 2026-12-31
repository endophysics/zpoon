module

public import Zcash.Transaction.Digest.V7.Plan
public import Zcash.Primitives.Blake2b256.Batch.Exec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256

/-- The length of a constructed message, without executing any hashes. -/
def Message.size : Message → Nat
  | .bytes b => b.size
  | .cat a b => a.size + b.size
  | .hash _ _ _ => 32

def Message.eval (hash : Interpretation) : Message → ByteArray
  | .bytes b => b
  | .cat a b => (a.eval hash) ++ (b.eval hash)
  | .hash _ person body => (hash person (body.eval hash)).val

def Root.eval (hash : Interpretation) (root : Root) : Digest :=
  hash root.person (root.body.eval hash)

/-- All nested hash inputs are bounded, including children of concatenations. -/
def Message.fits (bound : Nat) : Message → Bool
  | .bytes _ => true
  | .cat a b => a.fits bound && b.fits bound
  | .hash _ _ body => body.fits bound && decide (body.size ≤ bound)

def Root.fits (bound : Nat) (root : Root) : Bool :=
  root.body.fits bound && decide (root.body.size ≤ bound)

def fits (plan : Plan) (limit : Nat) : Bool :=
  let bound := limit
  plan.txid.fits bound && plan.auth.fits bound &&
    match plan.signing with
    | none => true
    | some signing =>
      signing.amounts.fits bound && signing.scripts.fits bound &&
        signing.pqSpent.fits bound &&
        signing.suffixes.all (fun suffix => decide (129 + suffix.bytes.size ≤ bound))

/-- Largest preimage in the tree. The 32-byte child result is counted
by `size`; no hash input or result is constructed during selection. -/
def Message.required : Message → Nat
  | .bytes _ => 0
  | .cat a b => max a.required b.required
  | .hash _ _ b => max b.size b.required

def Root.required (r : Root) : Nat := max r.body.size r.body.required

def suffixRequired : List Suffix → Nat
  | [] => 0
  | x :: xs => max (129 + x.bytes.size) (suffixRequired xs)

def SignPlan.required (s : SignPlan) : Nat :=
  max (max s.amounts.required s.scripts.required)
    (max s.pqSpent.required (suffixRequired s.suffixes))

def Plan.required (p : Plan) : Nat :=
  max (max p.txid.required p.auth.required) (p.signing.elim 0 SignPlan.required)

def Fits (plan : Plan) (limit : Nat) : Prop := fits plan limit = true
instance (plan : Plan) (limit : Nat) : Decidable (Fits plan limit) := inferInstanceAs (Decidable (_ = _))

namespace Staged

def roleIndex : Role → Nat
  | .header => 0 | .deltas => 1 | .prevouts => 2 | .sequence => 3
  | .outputs => 4 | .pqEffects => 5 | .transparent => 6 | .coinbase => 7
  | .spendCompact => 8 | .spendNoncompact => 9 | .spends => 10
  | .outputCompact => 11 | .outputMemos => 12 | .outputNoncompact => 13
  | .saplingOutputs => 14 | .sapling => 15 | .orchardCompact => 16
  | .orchardMemos => 17 | .orchardNoncompact => 18 | .orchard => 19
  | .ironwoodCompact => 20 | .ironwoodMemos => 21 | .ironwoodNoncompact => 22
  | .ironwood => 23 | .effects => 24 | .txid => 25 | .pqAuth => 26
  | .transparentAuth => 27 | .saplingAuth => 28 | .orchardAuth => 29
  | .ironwoodAuth => 30 | .auths => 31 | .auth => 32 | .amounts => 33
  | .scripts => 34 | .pqSpent => 35 | .signature => 36

inductive Error where
  | transport
  | batch (error : Batch.Error)
  | budget
  deriving DecidableEq, Repr

abbrev Exchange := List Batch.Request → Except Unit (List Batch.Reply)

def request (scope : Scope) (role : Role) (person : Personalization)
    (input : ByteArray) (signingRequest : Option Nat := none) : Batch.Request :=
  { job := scope.job, occurrence := scope.occurrence, stage := .primitive,
    index := roleIndex role, personalization := person, input, signingRequest,
    version := some 7 }

/-- An operation evaluates one whole batch and retains the exact associated trace. -/
abbrev Handler := List (Role × Batch.Request) → Except Error (List Observation)

def direct (hash : Interpretation) : Handler := fun rows => .ok <|
  rows.map fun (role, req) => ⟨role, req, hash req.personalization req.input⟩

def checked (exchange : Exchange) : Handler := fun rows => do
  let requests := rows.map Prod.snd
  let replies ← (exchange requests).mapError fun _ => .transport
  let digests ← (Batch.check requests replies).mapError Error.batch
  return (rows.zip digests).map fun ((role, req), digest) => ⟨role, req, digest⟩

/-- Each tree edge is resolved only after the child's checked reply. -/
def executeMessage (handle : Handler) (scope : Scope) : Message → Except Error (ByteArray × List Observation)
  | .bytes b => .ok (b, [])
  | .cat a b => do
    let (aBytes, aTrace) ← executeMessage handle scope a
    let (bBytes, bTrace) ← executeMessage handle scope b
    return (aBytes ++ bBytes, aTrace ++ bTrace)
  | .hash role person body => do
    let (input, trace) ← executeMessage handle scope body
    let rows ← handle [(role, request scope role person input)]
    match rows with
    | [row] => return (row.digest.val, trace ++ [row])
    | _ => throw (.batch .wrongCardinality)

def executeRoot (handle : Handler) (scope : Scope) (root : Root) : Except Error (Digest × List Observation) := do
  let (input, trace) ← executeMessage handle scope root.body
  let rows ← handle [(root.role, request scope root.role root.person input)]
  match rows with
  | [row] => return (row.digest, trace ++ [row])
  | _ => throw (.batch .wrongCardinality)

def signatureInput (txid amounts scripts pqSpent : Digest) (suffix : Suffix) : ByteArray :=
  let out := (ByteArray.emptyWithCapacity (129 + suffix.bytes.size)).push 0
  (((out.fastAppend txid.val).fastAppend amounts.val).fastAppend scripts.val
    |>.fastAppend pqSpent.val).fastAppend suffix.bytes

def execute (handle : Handler) (scope : Scope) (plan : Plan) : Except Error Result := do
  let (txid, txTrace) ← executeRoot handle scope plan.txid
  let (auth, authTrace) ← executeRoot handle scope plan.auth
  match plan.signing with
  | none => return ⟨txid, auth, [], txTrace ++ authTrace⟩
  | some signing =>
    let (amounts, amountsTrace) ← executeRoot handle scope signing.amounts
    let (scripts, scriptsTrace) ← executeRoot handle scope signing.scripts
    let (pqSpent, pqTrace) ← executeRoot handle scope signing.pqSpent
    let rows := signing.suffixes.map fun suffix =>
      (Role.signature, request scope .signature signing.person
        (signatureInput txid amounts scripts pqSpent suffix) (some suffix.request))
    let observations ← handle rows
    return ⟨txid, auth, observations.map Observation.digest,
      txTrace ++ authTrace ++ amountsTrace ++ scriptsTrace ++ pqTrace ++ observations⟩

def pureMessage (hash : Interpretation) (scope : Scope) : Message → ByteArray × List Observation
  | .bytes b => (b, [])
  | .cat a b =>
    let (aBytes, aTrace) := pureMessage hash scope a
    let (bBytes, bTrace) := pureMessage hash scope b
    (aBytes ++ bBytes, aTrace ++ bTrace)
  | .hash role person body =>
    let (input, trace) := pureMessage hash scope body
    let digest := hash person input
    (digest.val, trace ++ [⟨role, request scope role person input, digest⟩])

def pureRoot (hash : Interpretation) (scope : Scope) (root : Root) : Digest × List Observation :=
  let (input, trace) := pureMessage hash scope root.body
  let digest := hash root.person input
  (digest, trace ++ [⟨root.role, request scope root.role root.person input, digest⟩])

end Staged

/-- Direct interpretation does not invoke or depend on a batch transport. -/
def purePlan (hash : Interpretation) (scope : Scope) (plan : Plan) : Result :=
  let (txid, txTrace) := Staged.pureRoot hash scope plan.txid
  let (auth, authTrace) := Staged.pureRoot hash scope plan.auth
  match plan.signing with
  | none => ⟨txid, auth, [], txTrace ++ authTrace⟩
  | some signing =>
    let (amounts, amountsTrace) := Staged.pureRoot hash scope signing.amounts
    let (scripts, scriptsTrace) := Staged.pureRoot hash scope signing.scripts
    let (pqSpent, pqTrace) := Staged.pureRoot hash scope signing.pqSpent
    let observations := signing.suffixes.map fun suffix =>
      let input := Staged.signatureInput txid amounts scripts pqSpent suffix
      let req := Staged.request scope .signature signing.person input (some suffix.request)
      ⟨Role.signature, req, hash signing.person input⟩
    ⟨txid, auth, observations.map Observation.digest,
      txTrace ++ authTrace ++ amountsTrace ++ scriptsTrace ++ pqTrace ++ observations⟩

def runPlan (exchange : Staged.Exchange) (scope : Scope) (plan : Plan) (limit : Nat) : Except Staged.Error Result :=
  if Fits plan limit then Staged.execute (Staged.checked exchange) scope plan
  else .error .budget

def concreteExchange : Staged.Exchange := fun requests =>
  .ok (requests.map fun req => ⟨req, (Zcash.Primitives.Blake2b256.hash req.personalization req.input).val⟩)

def concretePlan (scope : Scope) (plan : Plan) (limit : Nat) : Except Staged.Error Result :=
  runPlan concreteExchange scope plan limit

end Zcash.Transaction.Digest.V7
