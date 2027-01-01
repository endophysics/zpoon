module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.ScriptLocal
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.LocalScript

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptDigest (TxView)

inductive Error where
  | context | association | cardinality
  | signing (cause : ScriptDigest.Error)
  | script (transaction : Nat) (cause : VM.Failure) (input : ScriptInput)
  deriving DecidableEq

def Error.toHistorical : Error → MixedBlockValidation.Error
  | .context => .scriptExecution .context
  | .association => .scriptExecution .association
  | .cardinality => .scriptExecution .cardinality
  | .signing cause => .scriptExecution (.signing cause)
  | .script tx cause row => .scriptExecution (.script tx row.index cause)

structure Witness where
  execution : ScriptTranscript
  additional : Nat

/-- Compatibility for the existing receipt fold. The header owns legacy
sigops; this row contains only the additional P2SH charge. -/
def Witness.receipt (w : Witness) : Receipt where
  job := w.execution.job
  ok := true
  code := .ok
  sigops := w.additional
  scriptExecution := some w.execution
  merkleRoot := none
  mutated := false
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := []
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0

@[simp] theorem Witness.receipt_unsigned (w : Witness) : w.receipt.sproutSignature = none := rfl
@[simp] theorem Witness.receipt_sigops (w : Witness) : w.receipt.sigops = w.additional := rfl
@[simp] theorem Witness.receipt_job (w : Witness) : w.receipt.job = w.execution.job := rfl
@[simp] theorem Witness.receipt_execution (w : Witness) : w.receipt.scriptExecution = some w.execution := rfl

/-- Drive the continuation selected by each real response. SHA signing events
are kept separately from VM hash opcodes; ZIP signing is evaluated directly,
without staging any external signing request or placing a synthetic hash in
the VM trace. The reverse-order accumulators are local to one input. -/
def drive (tx : TxView) (previous : List Output) (i : Nat) :
    VM.Plan Unit → List VM.Event → List VM.Event →
      Except ScriptDigest.Error (List VM.Event × List VM.Event × Except VM.Failure Unit)
  | .done result, events, signing => .ok (events.reverse, signing.reverse, result)
  | .attempt candidate next, events, signing =>
      drive tx previous i next (.attempt candidate :: events) signing
  | .hash site algorithm input next, events, signing =>
      let out := ScriptLocal.primitives.hash algorithm input
      drive tx previous i (next out.val) (.hash site algorithm input out.val :: events) signing
  | .verify trial next, events, signing =>
      match ScriptDigest.message Zcash.Primitives.Blake2b256.hash tx previous i trial with
      | .error e => .error e
      | .ok demand =>
          let digest := demand.value ScriptLocal.primitives
          let valid := ScriptLocal.primitives.verify trial.candidate.key trial.der digest
          let signing := match demand with
            | .ready _ => signing
            | .sha256d raw => .hash trial.candidate.site .hash256 raw digest :: signing
          drive tx previous i (next valid) (.verify trial digest valid :: events) signing

/-- Charge only the P2SH redeem script from this exact pair, and only after
Script has accepted that spend. Non-P2SH inputs never add sigops here. -/
def additionalFor (unlock lock : ByteArray) : Nat := ((p2sh unlock lock).map Redeem.count).getD 0

def inputs (tx : TxView) (job : Job) :
    Nat → List InputView → List Output → List ScriptInput → Nat →
      Except Error (List ScriptInput × Nat)
  | _, [], [], rows, count => .ok (rows.reverse, count)
  | i, wire :: wires, coin :: coins, rows, count =>
      let unlock := wire.scriptSig.extract tx.bytes
      match drive tx job.previousOutputs i
          (VM.execute (ScriptExecution.context tx i wire) unlock coin.scriptPubKey) [] [] with
      | .error e => .error (.signing e)
      | .ok (events, signing, verdict) =>
          let row : ScriptInput := ⟨i, events, signing⟩
          match verdict with
          | .error cause => .error (.script job.txIndex cause row)
          | .ok () => inputs tx job (i + 1) wires coins (row :: rows)
              (count + additionalFor unlock coin.scriptPubKey)
  | _, _, _, _, _ => .error .cardinality

/-- Original Script job, with only the ordered resolution at this position.
Reconstruction checks all job identity fields without scanning earlier jobs. -/
def originalJob (scope : MixedBlockValidation.Prepared) (i : Nat) (coins : List Output) : Job :=
  baseJob scope.prepared.before scope.prepared.block .scripts i 0 coins .empty .empty [] none

def produce (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Witness := do
  let some tx := ScriptExecution.selected scope.commitments.projection scope.prepared job | .error .context
  if !ScriptExecution.admitted scope.prepared tx then .error .context else
    let some coins := scope.prepared.scriptContexts[job.txIndex]? | .error .association
    if job ≠ originalJob scope job.txIndex coins then .error .association else do
      let (rows, additional) ← inputs tx job 0 (ScriptExecution.spends tx job.txIndex) coins [] 0
      return ⟨⟨job, ScriptExecution.version tx, tx.branch, rows⟩, additional⟩

end Zcash.Validation.Historical.LocalScript
