module

public import Zcash.Experimental.NU8.Economics.Recovery
public import Zcash.Validation.Historical.RecoveryLocal

@[expose] public section

namespace Zcash.Experimental.NU8.Economics.LocalRecovery
open Zcash.Pools.Orchard
open Zcash.Experimental.NU8.Acceptance (Failure)

/-- Use the same ownership order as historical selected replay. Only hashes
reach the last arm. An owned failure never leaves that branch. -/
def answer (op : Recovery.Operation) : Option ByteArray :=
  (Recovery.selectedAnswer Recovery.localAnswer op).getD (Recovery.concreteAnswer op)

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

structure Output where
  index : Nat
  action : WireV5.Action.View
  note : Recovery.Note
  calls : List Recovery.Call
  deriving DecidableEq

inductive Refusal where
  | source (index : Option Nat)
  | note (index : Nat) (stop : Stop)
  deriving DecidableEq

structure Run where
  rows : List Output
  refused : Option Refusal
  deriving DecidableEq

/-- Positions from the job must still name complete intervals in its
coinbase, even if a raw caller constructed the job by hand. -/
def InCoinbase (job : RecoveryJob) (a : WireV5.Action.View) : Prop :=
  job.source.position ≤ a.span.start ∧ a.span.length = 820 ∧ a.span.stop ≤ job.source.limit

instance (job : RecoveryJob) (a : WireV5.Action.View) : Decidable (InCoinbase job a) :=
  inferInstanceAs (Decidable (job.source.position ≤ a.span.start ∧
    a.span.length = 820 ∧ a.span.stop ≤ job.source.limit))

def runRows (job : RecoveryJob) (i : Nat) : List WireV5.Action.View → Run
  | [] => ⟨[], none⟩
  | a :: as =>
    if ¬ InCoinbase job a then ⟨[], some (.source (some i))⟩ else
    match recover (a.materialize job.source.bytes) with
    | .error stop => ⟨[], some (.note i stop)⟩
    | .ok (note, calls) =>
      let rest := runRows job (i + 1) as
      ⟨⟨i, a, note, calls⟩ :: rest.rows, rest.refused⟩

def run (job : RecoveryJob) : Run :=
  if job.ready && decide job.source.Valid then runRows job 0 job.actions else ⟨[], some (.source none)⟩

/-- This is the existing economic replay message, not an SDK observation.
The legacy `sdkPlaintext` slot here carries the independently computed bytes.
The local public record and runtime observation use `Note.plaintext`. -/
def Output.replayTrace (job : RecoveryJob) (r : Output) : Recovery.Trace :=
  ⟨job.rawSha256, job.branchId, r.index, r.action.span.extract job.source.bytes, r.calls, r.note.plaintext⟩

def Output.project (r : Output) := r.note.project r.index

def Refusal.failure : Refusal → Failure
  | .source _ => .operational "recovery source"
  | .note _ stop =>
    if stop.stage = .transcript then .operational "local recovery contract"
    else .rejected "invalid-note"

def Run.replies (job : RecoveryJob) (r : Run) : Except Failure Replies :=
  match r.refused with
  | some e => .error e.failure
  | none => .ok ⟨job, r.rows.map (Output.replayTrace job), r.rows.map Output.project⟩

def collect (job : RecoveryJob) : Except Failure Replies := (run job).replies job

end Zcash.Experimental.NU8.Economics.LocalRecovery
