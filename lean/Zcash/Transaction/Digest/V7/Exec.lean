module

public import Zcash.Transaction.Digest.V7.Source
public import Zcash.Transaction.Digest.V7.Context
public import Zcash.Transaction.Digest.V7.Build
public import Zcash.Transaction.Digest.V7.Staged

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Encoding.Fields Zcash.Primitives.Blake2b256

inductive Operation where
  | roots
  | sign (coins : Coins) (selection : Selection)

/-- `branch = none` is raw construction on the encoded word. Otherwise the
caller supplies the epoch independently. This is not an activation selector. -/
structure Query where
  cursor : Cursor
  scope : Scope
  budget : Nat
  branch : Option Nat
  operation : Operation
  /-- Select message storage by the local plan, not by the enclosing raw wire
  extent. The wire decoding budget is still honored in either mode. -/
  derivedWorkspace : Bool := false

def Query.messageBudget (q : Query) (plan : Plan) : Nat :=
  if q.derivedWorkspace then plan.required else q.budget

abbrev Work := Option (Coins × List Signing)

/-- Original typed outputs, occurrence, supplied context and demand operand
remain available. Neither the tag nor successful construction authenticates
an input coin, a Script use, a signature, a branch deployment or a block. -/
structure Computed where
  query : Query
  view : Joined
  work : Work
  result : Result

inductive Error where
  | source (reason : SourceError)
  | branch
  | signing (reason : SignError)
  | provider (reason : Staged.Error)

def Agrees (branch : Option Nat) (word : Nat) : Prop :=
  ∀ epoch, branch = some epoch → epoch ≠ 0 ∧ word = epoch

instance (branch word) : Decidable (Agrees branch word) := by
  cases branch with
  | none => exact isTrue (by simp [Agrees])
  | some epoch => exact decidable_of_iff (epoch ≠ 0 ∧ word = epoch) (by simp [Agrees])

def resolve (v : Joined) (occurrence : Nat) : Operation → Except SignError Work
  | .roots => .ok none
  | .sign coins selection => (select v occurrence coins selection).map fun rows => some (coins, rows)

inductive Route where
  | direct (hash : Interpretation)
  | checked (exchange : Staged.Exchange)
  | localHash

def evaluate (route : Route) (q : Query) (plan : Plan) : Except Staged.Error Result :=
  match route with
  | .direct interpret =>
    if Fits plan (q.messageBudget plan) then .ok (purePlan interpret q.scope plan) else .error .budget
  | .checked exchange => runPlan exchange q.scope plan (q.messageBudget plan)
  | .localHash => concretePlan q.scope plan (q.messageBudget plan)

/-- The only public byte route. All source and context checks precede any
hashing. Failed batch checks never yield a partial computed transaction. -/
def construct (route : Route) (q : Query) : Except Error Computed := do
  let view ← (decode q.budget q.cursor).mapError Error.source
  if Agrees q.branch view.envelope.header.branch then
    let work ← (resolve view q.scope.occurrence q.operation).mapError Error.signing
    let result ← (evaluate route q (Build.plan (fields view) work)).mapError Error.provider
    return ⟨q, view, work, result⟩
  else .error .branch

def concrete (q : Query) : Except Error Computed := construct .localHash q

end Zcash.Transaction.Digest.V7
