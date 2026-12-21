module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Economics.Streams
public import Zcash.Experimental.NU8.Coins.FrameExec
public import Zcash.Validation.Historical.IronwoodRecoveryExec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Economics

open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard
open Zcash.Validation.Historical (RecoveredOutput)
open Zcash.Experimental.NU8.Authorization

/-- The cursor is the entire bounded coinbase occurrence, including authorization.
The fingerprint is the historical SHA-256 of the entire original block, not a
replacement for the source or binding. Action spans refer into that source. -/
structure RecoveryJob where
  binding : Legacy.Binding
  revision : String
  generation : Nat
  source : Cursor
  rawSha256 : Hash32
  branchId : Nat
  actions : List WireV5.Action.View
  ready : Bool
  deriving DecidableEq

structure Replies where
  job : RecoveryJob
  ironwoodRecovery : List Recovery.Trace
  recoveredOutputs : List RecoveredOutput
  deriving DecidableEq

/-- Read V6 from the first resolved occurrence, not from a DTO that has erased
its Ironwood wire views. V7 uses the already resolved joined bundle owner. -/
def recoveryJob (p : Policy.Prepared) : RecoveryJob := Id.run do
  let binding := Legacy.binding p.flight.context.profile p.request
  let generation := p.request.parameters.job
  let source := (p.proposal.rows.head?).map (·.frame.request.source) |>.getD p.flight.context.source
  let (actions, ready) := match p.proposal.rows.head? with
    | none => ([], false)
    | some row => match row.frame.body with
      | .old (.v5 _) => ([], true)
      | .old (.v6 _) => match Zcash.Transaction.V6.decodeExact source with
        | .ok v => (v.ironwood.actions, true)
        | .error _ => ([], false)
      | .modern v _ => (v.shielded.ironwood.elim [] (fun x => x.body.effects.actions), true)
  return ⟨binding, revision, generation, source, p.block.fingerprint,
    p.request.parameters.epoch, actions, ready⟩

/-- BLAKE2b-256 is interpreted by the local implementation. Other operations,
including BLAKE2b-512, retain their explicitly scoped primitive meanings. -/
def localPrimitives (p : Recovery.Primitives) : Recovery.Primitives :=
  { p with blake256 := fun personal message =>
      if h : personal.size = 16 then (Zcash.Primitives.Blake2b256.hash ⟨personal, h⟩ message).val
      else ByteArray.empty }

def localAnswer : Recovery.Operation → Option ByteArray
  | .Ock cv cmx epk => some ((Zcash.Primitives.Blake2b256.hash
      ⟨"Zcash_Orchardock".toUTF8, by decide⟩ (Recovery.zeros 32 ++ cv ++ cmx ++ epk)).val)
  | .Kdf shared epk => some ((Zcash.Primitives.Blake2b256.hash
      ⟨"Zcash_OrchardKDF".toUTF8, by decide⟩ (shared ++ epk)).val)
  | _ => none

/-- Only nonlocal operations require provider-correctness assumptions. -/
def truthful (p : Recovery.Primitives) (r : Replies) : Prop :=
  ∀ t ∈ r.ironwoodRecovery, ∀ c ∈ t.calls, ∀ op : Recovery.Operation,
    localAnswer op = none → op.Valid → c.role = op.role → c.input = op.input →
      op.eval (localPrimitives p) = some c.output

def replayLocal : Recovery.Plan α → List Recovery.Call → Except Recovery.Error α
  | .done a, [] => .ok a
  | .failed e, _ => .error e
  | .request op next, c :: cs =>
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width ∧
        (localAnswer op).all (fun expected => expected == c.output) then
      replayLocal (next c.output) cs
    else .error .transcript
  | _, _ => .error .transcript

def checkRows (raw : ByteArray) (digest : Hash32) (branch : Nat) : Nat →
    List WireV5.Action.View → List Recovery.Trace → List RecoveredOutput → Except String Unit
  | _, [], [], [] => .ok ()
  | index, a :: actions, t :: traces, o :: outputs =>
    if t.rawSha256 = digest ∧ t.branchId = branch ∧ t.actionIndex = index ∧
        t.action = a.span.extract raw ∧ a.span.length = 820 then
      match replayLocal (Recovery.plan (a.materialize raw)) t.calls with
      | .error _ => .error "recovery"
      | .ok n =>
        if t.sdkPlaintext ≠ n.plaintext then .error "plaintext"
        else if o ≠ n.project index then .error "summary"
        else checkRows raw digest branch (index + 1) actions traces outputs
    else .error "association"
  | _, _, _, _ => .error "cardinality"

/-- Foreign, stale and contradictory successful reports are not consensus
invalidity. Native invalid-note and operational responses are handled by the
caller before constructing this success-only receipt. -/
def checkRecovery (job : RecoveryJob) (r : Replies) : Except Acceptance.Failure Unit :=
  if r.job.generation ≠ job.generation then .error (.stale "recovery")
  else if r.job ≠ job then .error (.provider "recovery association")
  else if !job.ready then .error (.operational "recovery source")
  else (checkRows job.source.bytes job.rawSha256 job.branchId 0 job.actions
    r.ironwoodRecovery r.recoveredOutputs).mapError (.provider ·)

/-- Exact, ordered coverage of the original action occurrences. -/
structure RecoverySource (p : Recovery.Primitives) (job : RecoveryJob) (r : Replies) : Prop where
  association : r.job = job
  ready : job.ready = true
  traceCount : r.ironwoodRecovery.length = job.actions.length
  outputCount : r.recoveredOutputs.length = job.actions.length
  atAction : ∀ {i a}, job.actions[i]? = some a →
    ∃ t o n, r.ironwoodRecovery[i]? = some t ∧ r.recoveredOutputs[i]? = some o ∧
      a.span.length = 820 ∧
      Zcash.Validation.Historical.IronwoodRecovery.Entry (localPrimitives p)
        job.source.bytes job.rawSha256 job.branchId i a t o n

end Zcash.Experimental.NU8.Economics
