module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Pools.Orchard.Recovery.LocalExec

@[expose] public section

namespace Zcash.Validation.Historical.LocalIronwoodRecovery

open Zcash.Encoding.Fields Zcash.Pools.Orchard Zcash.Primitives.Historical
open Zcash.Upgrades.Historical

inductive Error where
  | source
  | note (index : Nat) (stop : Recovery.LocalExec.Stop)
  deriving DecidableEq

/-- Invalid original ciphertext is a candidate refusal, not a bad reply.
Malformed source associations and local execution-contract faults are distinct. -/
def Error.toHistorical : Error → MixedBlockValidation.Error
  | .source => .ironwoodRecovery .association
  | .note _ stop =>
    if stop.stage = .transcript ∨ stop.stage = .actionWidth then
      .ironwoodRecovery (.primitive stop.stage)
    else .completion .nativeInvalid

structure Row where
  index : Nat
  action : WireV5.Action.View
  note : Recovery.Note
  calls : List Recovery.Call

structure Witness where
  job : Job
  view : Zcash.Transaction.V6.View
  rows : List Row

def Witness.recoveredOutputs (w : Witness) : List RecoveredOutput :=
  w.rows.map fun row => row.note.project row.index

/-- Compatibility data for the existing receipt fold, derived only from
local execution. The legacy plaintext slot carries computed, not SDK, bytes. -/
def Witness.receipt (w : Witness) : Receipt where
  job := w.job
  ok := true
  code := .ok
  sigops := 0
  merkleRoot := none
  mutated := false
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := w.recoveredOutputs
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0
  ironwoodRecovery := w.rows.map fun row =>
    ⟨w.job.rawSha256, w.view.branchId.toNat, row.index,
      row.action.span.extract w.view.bytes, row.calls, row.note.plaintext⟩

/-- Positions use the original block's backing store. In particular both
ciphertext intervals must be the fixed suffixes of this same Action. -/
def InCoinbase (v : Zcash.Transaction.V6.View) (a : WireV5.Action.View) : Prop :=
  v.common.span.stop ≤ a.span.start ∧ a.span.stop ≤ v.stop ∧
  a.span.stop = a.span.start + WireV5.Action.wireBytes ∧
  a.encCiphertext.start = a.span.start + 160 ∧ a.encCiphertext.stop = a.span.start + 740 ∧
  a.outCiphertext.start = a.encCiphertext.stop ∧ a.outCiphertext.stop = a.span.stop

instance (v : Zcash.Transaction.V6.View) (a : WireV5.Action.View) : Decidable (InCoinbase v a) := by
  unfold InCoinbase
  infer_instance

def Bound (scope : MixedBlockValidation.Prepared) (job : Job) (v : Zcash.Transaction.V6.View) : Prop :=
  job = IronwoodRecovery.expected scope.prepared ∧ IronwoodRecovery.jobs scope.prepared = [job] ∧
  scope.prepared.era.hasIronwood = true ∧ v.branchId.toNat = branchId scope.prepared.era ∧
  v.cursor.Valid ∧ v.stop ≤ v.cursor.limit

instance (scope : MixedBlockValidation.Prepared) (job : Job) (v : Zcash.Transaction.V6.View) :
    Decidable (Bound scope job v) := by
  unfold Bound
  infer_instance

def runRows (v : Zcash.Transaction.V6.View) (i : Nat) : List WireV5.Action.View → Except Error (List Row)
  | [] => .ok []
  | a :: as =>
    if ¬ InCoinbase v a then .error .source else
      match Recovery.LocalExec.recover (a.materialize v.bytes) with
      | .error stop => .error (.note i stop)
      | .ok (note, calls) =>
        (runRows v (i + 1) as).map (fun rest => ⟨i, a, note, calls⟩ :: rest)

/-- Only the original first coinbase's V6 Ironwood Actions are eligible.
An absent component schedules no work and never becomes Orchard recovery. -/
def produce (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Witness :=
  match IronwoodRecovery.selected scope.commitments.projection with
  | none => .error .source
  | some v =>
    if Bound scope job v then (runRows v 0 v.ironwood.actions).map (fun rows => ⟨job, v, rows⟩)
    else .error .source

end Zcash.Validation.Historical.LocalIronwoodRecovery
