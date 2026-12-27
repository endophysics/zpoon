module

public import Zcash.Validation.Historical.SaplingRecoverySpec
public import Zcash.Validation.Historical.Exec
public import Zcash.Pools.Sapling.Recovery.Replay

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Types Zcash.Upgrades.Historical
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf format)

/-- These errors contradict a provider's asserted success. An SDK refusal on
an invalid ciphertext is a failed receipt, handled by the preceding fold. -/
inductive Error where
  | association | cardinality | summary | plaintext | primitive (cause : Recovery.Error)
  deriving Repr, DecidableEq

/-- Do not search the block for a bundle. In particular a modern, empty head
is different from a historical head whose receipt has the old meaning. -/
def selected (projection : MixedBlockProjection.Projection) : Option TxView :=
  match projection.view.transactions.head? with
  | some (.v5 v) => some (.v5 v)
  | some (.v6 v) => some (.v6 v)
  | _ => none

def jobs (prepared : Prepared) := prepared.jobs.filter fun j => j.kind == .coinbaseRecovery

def responses (receipts : List Receipt) := receipts.filter fun r => r.job.kind == .coinbaseRecovery

def expected (prepared : Prepared) : Job :=
  baseJob prepared.before prepared.block .coinbaseRecovery 0 0 [] .empty .empty [] none

abbrev RowAssociated (v : TxView) (digest : Hash32) (i : Nat) (a : WireV5.Output.View)
    (t : Recovery.Trace) : Prop :=
  t.rawSha256 = digest ∧ t.branchId = v.branch ∧ t.format = format v ∧
    t.outputIndex = i ∧ t.start = a.span.start ∧ t.output = a.span.extract v.bytes

def checkRow (v : TxView) (digest : Hash32) (i : Nat) (a : WireV5.Output.View)
    (t : Recovery.Trace) (o : RecoveredOutput) : Except Error Unit :=
  if RowAssociated v digest i a t then
    match Recovery.check (a.materialize v.bytes) t.calls with
    | .error e => .error (.primitive e)
    | .ok n =>
      if t.sdkPlaintext = n.plaintext then
        if o = n.project i then .ok () else .error .summary
      else .error .plaintext
  else .error .association

def checkRows (v : TxView) (digest : Hash32) : Nat → List WireV5.Output.View →
    List Recovery.Trace → List RecoveredOutput → Except Error Unit
  | _, [], [], [] => .ok ()
  | i, a :: rest, t :: traces, o :: outputs => do
    checkRow v digest i a t o
    checkRows v digest (i + 1) rest traces outputs
  | _, _, _, _ => .error .cardinality

/-- Checked before either finisher can install anything. `outputs` is exactly
`native.recovered` from the existing ordered receipt fold. -/
def check (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (receipts : List Receipt) (outputs : List RecoveredOutput) : Except Error Unit :=
  if receipts.any (fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) then
    .error .association
  else match selected projection with
    | none => if receipts.all (·.saplingRecovery.isEmpty) then .ok () else .error .association
    | some v =>
      if (componentOf v).outputs = [] then
        if jobs prepared = [] ∧ responses receipts = [] ∧ outputs = [] then .ok () else .error .association
      else match responses receipts with
        | [r] =>
          if prepared.effective.sapling.coinbaseNotes = true ∧ prepared.effective.sapling.plaintextVersion = 2 ∧
              v.branch = branchId prepared.era ∧ jobs prepared = [r.job] ∧ r.job = expected prepared ∧
              r.ok = true ∧ r.recoveredOutputs = outputs then
            checkRows v prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery outputs
          else .error .association
        | _ => .error .cardinality

end Zcash.Validation.Historical.SaplingRecovery
