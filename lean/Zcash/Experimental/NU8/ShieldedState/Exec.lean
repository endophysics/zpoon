module

public import Zcash.Experimental.NU8.ShieldedState.Spec
public import Zcash.Experimental.NU8.ShieldedState.EventExec
public import Zcash.Experimental.NU8.ShieldedState.InventoryExec
public import Zcash.Experimental.NU8.ShieldedState.TreeExec
public import Zcash.Experimental.NU8.Block.Resolver
public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Authorization.Shielded.Coverage

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Primitives Zcash.Validation.Historical
open Zcash.Pools Zcash.Experimental.NU8.Authorization

inductive Error where
  | parent
  | block (reason : Block.Error)
  | header (reason : Block.HeaderError)
  | manifest (reason : Block.Resolver.Error)
  | economic (cause : Coins.ResolverError)
  | orchard
  | inventory (reason : Inventory.Error)
  | trees (reason : Trees.Error)
  | provider (reason : Trees.RunError)
  | oldAuthorization
  | schedule (reason : String)
  | verifier (reason : String)
  | authorization (reason : Shielded.Failure)

/-- Retain the block and the full resolver result. Every subsequent use of a
row, including scheduling, is by the same ordered resolution. -/
structure Prepared where
  block : Block.Result
  request : Coins.Request
  proposal : Coins.Proposal
  rows : List Events
  fresh : Triple HashSet
  inputs : Trees.Inputs

/-- For integration with an external preflight. The caller must establish
that `block` was decoded from `input`; the standalone entries do this below. -/
def fromBlock (input : Block.Input) (ctx : Block.Context) (state : State)
    (parent : Coins.Parent) (funding : Fees.Scope) (block : Block.Result) : Except Error Prepared := do
  if ¬ ParentAgreement ctx state parent then throw .parent
  let _ ← (Block.check Blake2b256.Model.hash ctx block).mapError Error.header
  let req ← (Block.Resolver.request block ctx parent funding input.job input.budget).mapError Error.manifest
  let proposal ← (Authorization.submit state.profile req).2.mapError Error.economic
  let rows := proposal.rows.map events
  if ¬ ∀ r ∈ rows, OrchardRule r then throw .orchard
  let fresh ← (Inventory.check state rows).mapError Error.inventory
  let inputs ← (Trees.prepare state rows).mapError Error.trees
  return ⟨block, req, proposal, rows, fresh, inputs⟩

structure Request where
  input : Block.Input
  context : Block.Context
  parent : Coins.Parent
  funding : Fees.Scope

def prepare (sha : Sha256.Interpretation) (s : State) (q : Request) : Except Error Prepared := do
  let b ← (Block.decodeExact sha Blake2b256.Model.hash q.input).mapError Error.block
  fromBlock q.input q.context s q.parent q.funding b

def start (send : Block.Staged.ShaExchange) (s : State) (q : Request) : Except Error Prepared := do
  let b ← (Block.Staged.localHash send q.input).mapError Error.block
  fromBlock q.input q.context s q.parent q.funding b

structure Candidate where
  prepared : Prepared
  pools : Triple NotePoolState

def Candidate.historyRoots (c : Candidate) := roots c.pools

/-- Explicit outstanding dispatch for V5/V6, even if a row has no bundle.
A contextual result also makes no claim about V7 authorization. -/
def outstanding (rows : List Events) : List (Nat × Nat) :=
  rows.filterMap fun r => if r.version = 7 then none else some (r.ordinal, r.version)

def slice (before : NotePoolState) (tree : TreeState) (fresh : HashSet) (balance : Int) : NotePoolState :=
  ⟨before.active, tree, Inventory.register before tree, fresh, balance⟩

def assemble (s : State) (p : Prepared) (trees : Triple TreeState) : Candidate :=
  let b := p.proposal.economics.after.physical
  ⟨p, ⟨slice s.sapling trees.sapling p.fresh.sapling b.sapling,
       slice s.orchard trees.orchard p.fresh.orchard b.orchard,
       slice s.ironwood trees.ironwood p.fresh.ironwood b.ironwood⟩⟩

def construct (sha : Sha256.Interpretation) (pedersen : Sapling.NoteTree.Pedersen)
    (sinsemilla : Orchard.NoteTree.Sinsemilla) (s : State) (q : Request) : Except Error Candidate := do
  let p ← prepare sha s q
  let trees ← (Trees.construct pedersen sinsemilla p.inputs).mapError Error.trees
  return assemble s p trees

abbrev SaplingExchange (m : Type → Type) := SaplingTreeStaged.Request →
  m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
abbrev ActionExchange (m : Type → Type) := NoteTreeStaged.Request →
  m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))

/-- The two granular channels share one fresh attempt identity and the exact
constructed block fingerprint. No caller-supplied tree root enters this API. -/
def complete [Monad m] (sap : SaplingExchange m) (act : ActionExchange m)
    (job : Nat) (s : State) (p : Prepared) : m (Except Error Candidate) := do
  let ctx := p.block
  let built ← Trees.run sap act ⟨job,ctx.headerId,s.tip,ctx.fingerprint⟩
    ⟨job,ctx.headerId,s.tip,ctx.fingerprint⟩ p.inputs
  return match built with
    | .error (.construction reason) => .error (.trees reason)
    | .error reason => .error (.provider reason)
    | .ok trees => .ok (assemble s p trees)

/-- Scheduling consumes the already resolved proposal, not a fresh submission
or a caller-selected subset of rows. -/
def schedule (p : Prepared) : Except Error Shielded.Plan := do
  if outstanding p.rows ≠ [] then throw .oldAuthorization
  let jobs ← (p.proposal.signatures.mapM (Shielded.schedule p.request.parent.economics.cut)).mapError Error.schedule
  return ⟨p.proposal, jobs⟩

inductive Result where
  | contextual (candidate : Candidate)
  | authorized (candidate : Candidate) (coverage : Shielded.Coverage)

abbrev Verify (m : Type → Type) := List Shielded.Job → m (Except String (List Shielded.Answer))

def authorize [Monad m] (verify : Verify m) (c : Candidate) : m (Except Error Result) := do
  match schedule c.prepared with
  | .error e => return .error e
  | .ok plan =>
    match ← verify plan.rows.flatten with
    | .error e => return .error (.verifier e)
    | .ok answers => return do
      let coverage ← (Shielded.finish plan answers).mapError Error.authorization
      return .authorized c coverage

/-- The entire outcome is speculative, including successful authorization.
The returned state is what the next request must use. -/
def submit [Monad m] (send : Block.Staged.ShaExchange) (sap : SaplingExchange m)
    (act : ActionExchange m) (verify : Verify m) (job : Nat) (auth : Bool) (s : State) (q : Request) :
    m (State × Except Error Result) := do
  match start send s q with
  | .error e => return (s, .error e)
  | .ok p =>
    match ← complete sap act job s p with
    | .error e => return (s, .error e)
    | .ok c =>
      if auth then return (s, ← authorize verify c)
      else return (s, .ok (.contextual c))

end Zcash.Experimental.NU8.ShieldedState
