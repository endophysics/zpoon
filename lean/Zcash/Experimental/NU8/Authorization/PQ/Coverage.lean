module

public import Zcash.Experimental.NU8.Authorization.Legacy
public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Experimental.NU8.Authorization.PQ.Spec
public import Zcash.Experimental.NU8.Authorization.PQ.Source
public import Zcash.Experimental.NU8.Authorization.PQ.VM

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Network.Historical Zcash.Encoding.Fields

/-- One shared immutable binding, including the original buffers, epochs,
supplied cut, funding, balances and parent inventory. -/
structure Session where
  scope : Legacy.Binding
  build : Build
  deriving DecidableEq

structure Header where
  session : Session
  input : Job
  body : ByteArray
  implementation : String
  parameters : String
  ctx : ByteArray
  deriving DecidableEq

def header (s : Session) (job : Job) (body : ByteArray) : Header :=
  ⟨s, job, body, revision, parameterHash, context⟩

/-- A receipt has one result at one site, not a verdict about the enclosing
program. The event carries the actual operands, site and dynamic ordinal. -/
structure Receipt where
  header : Header
  event : VM.Event

structure Record where
  input : Job
  body : Option ByteArray
  calls : List Receipt

structure Transcript where
  session : Session
  records : List Record

structure Resource where
  occurrence : Nat
  index : Nat
  span : Span
  opcodes : Nat
  dynamic : Nat
  deriving DecidableEq

def Resource.budget (r : Resource) := VM.budget r.span.length
def Resource.sigops (r : Resource) := min r.opcodes r.budget

def Record.events (r : Record) := r.calls.map Receipt.event

def Record.resource (r : Record) : Resource :=
  ⟨r.input.occurrence, r.input.index, r.input.span, r.body.elim 0 VM.checks,
   VM.verifyEvents r.events⟩

def program (job : Job) (opened : VM.Input) : VM.Plan :=
  VM.execute ⟨job.lockTime, job.sequence⟩ job.span.length opened

/-- Only the script interval determines the budget. A failure to open a
commitment permits no native calls or claimed body. `none` is a bad trace,
never a consensus refusal. -/
def replay (s : Session) (r : Record) : Option (Except VM.Failure Nat) :=
  match VM.parse r.input.script r.input.commitment with
  | .error e => if r.body.isNone && r.calls.isEmpty then some (.error e) else none
  | .ok opened =>
    let body := opened.body.data
    if r.body = some body ∧ ∀ c ∈ r.calls, c.header = header s r.input body then
      VM.replay (program r.input opened) r.events
    else none

structure Coverage where
  proposal : Coins.Proposal
  records : List Record

def Coverage.resources (c : Coverage) := c.records.map Record.resource

def Coverage.creations (c : Coverage) := outputs c.proposal

inductive Error where
  | source (cause : Coins.ResolverError)
  | unsupported
  | association
  | script (occurrence index : Nat) (reason : VM.Failure)
  deriving Repr, DecidableEq

/-- An empty successful prefix is not authorization of a nonempty suffix.
Errors in an exact, otherwise complete failing prefix are reported only at
its last input. -/
def scan (s : Session) : List Job → List Record → Except Error Unit
  | [], [] => .ok ()
  | j :: js, r :: rs =>
    if r.input = j then
      match replay s r with
      | none => .error .association
      | some (.error e) =>
        if rs.isEmpty then .error (.script j.occurrence j.index e) else .error .association
      | some (.ok _) => scan s js rs
    else .error .association
  | _, _ => .error .association

/-- Internal finalizer. Callers with an untrusted proposal must use `check`. -/
def finish (s : Session) (out : Coins.Proposal) (t : Transcript) : Except Error Coverage :=
  if supported out then
    if t.session = s then
      match scan s (jobs out) t.records with
      | .error e => .error e
      | .ok _ => .ok ⟨out, t.records⟩
    else .error .association
  else .error .unsupported

def check (p : Profile) (q : Coins.Request) (build : Build) (t : Transcript) :
    Coins.Parent × Except Error Coverage :=
  (q.parent, match (Authorization.submit p q).2 with
    | .error e => .error (.source e)
    | .ok out => finish ⟨Legacy.binding p q, build⟩ out t)

end Zcash.Experimental.NU8.Authorization.PQ
