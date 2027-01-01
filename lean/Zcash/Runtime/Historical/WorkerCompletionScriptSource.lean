module

public import Zcash.Validation.Historical.ScriptExecutionProofs
public import Zcash.Validation.Historical.MixedBlockValidationSpec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptDigest (TxView)

/-- Source signing messages in verification order. Only legacy SHA preimages
consume an auxiliary hash row; other events do not consume signing evidence. -/
inductive ScriptSigning (hash : Interpretation) (p : VM.Primitives)
    (tx : TxView) (previous : List Output) (input : Nat) : List VM.Event → List VM.Event → Prop where
  | nil : ScriptSigning hash p tx previous input [] []
  | attempt : ScriptSigning hash p tx previous input events signing →
      ScriptSigning hash p tx previous input (.attempt candidate :: events) signing
  | hash : ScriptSigning hash p tx previous input events signing →
      ScriptSigning hash p tx previous input (.hash site alg bytes reply :: events) signing
  | verify : ScriptDigest.DigestSpec hash p tx previous input trial digest →
      (∀ demand, ScriptDigest.message hash tx previous input trial = .ok demand →
        signing = match demand with
        | .ready _ => rest
        | .sha256d bytes => .hash trial.candidate.site .hash256 bytes digest :: rest) →
      ScriptSigning hash p tx previous input events rest →
      ScriptSigning hash p tx previous input (.verify trial digest valid :: events) signing

private theorem ScriptSigning.checked {hash p tx previous input events signing}
    (source : ScriptSigning hash p tx previous input events signing) (wire : tx.Wire) :
    ScriptDigest.check hash tx previous input events signing = .ok () := by
  induction source with
  | nil => rfl
  | attempt _ ih | hash _ ih => exact ih
  | verify truth aligned _ ih =>
    obtain ⟨demand, made, rfl⟩ := (ScriptDigest.message_iff wire).mpr truth
    rw [aligned demand made]
    cases demand with
    | ready digest => simp [ScriptDigest.check, made, ScriptDigest.consume, ScriptDigest.Demand.value, ih,
        bind, Except.bind]
    | sha256d bytes =>
      have width : (p.hash .hash256 bytes).val.size = 32 := (p.hash .hash256 bytes).property
      simp [ScriptDigest.check, made, ScriptDigest.consume, ScriptDigest.Demand.value, width, ih,
        bind, Except.bind]

/-- Exact selected input, resolved coin and full VM evaluation in receipt
order. The signing stream is separately associated with verification events. -/
inductive ScriptInputs (hash : Interpretation) (p : VM.Primitives) (tx : TxView) (job : Job) :
    Nat → List InputView → List Output → List ScriptInput → Prop where
  | nil : ScriptInputs hash p tx job i [] [] []
  | cons : VM.Evaluation (ScriptExecution.context tx i wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events (.ok ()) →
    ScriptSigning hash p tx job.previousOutputs i events signing →
    ScriptInputs hash p tx job (i + 1) wires coins rest →
    ScriptInputs hash p tx job i (wire :: wires) (coin :: coins) (⟨i, events, signing⟩ :: rest)

private theorem ScriptInputs.checked {hash p tx job i wires coins rows}
    (source : ScriptInputs hash p tx job i wires coins rows) (wire : tx.Wire) :
    ScriptExecution.replayInputs tx job i wires coins rows = .ok () ∧
      ∀ w ∈ rows.map (ScriptExecution.workFor tx job),
        ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events w.signing = .ok () := by
  induction source with
  | nil => exact ⟨rfl, by simp⟩
  | cons evaluation digests _ ih =>
    obtain ⟨replayed, rest⟩ := ih
    have replay := (ScriptExecution.replay_exact _ _ _ _ _ _).mpr evaluation
    refine ⟨by simp [ScriptExecution.replayInputs, replay, replayed], ?_⟩
    intro w member
    rcases List.mem_cons.mp member with rfl | later
    · exact digests.checked wire
    · exact rest w later

/-- Non-Script rows carry no attached transcript. Script rows carry the
exact selected transaction and typed input evaluation evidence. -/
def ScriptRow (hash : Interpretation) (p : VM.Primitives) (scope : MixedBlockValidation.Prepared)
    (r : Receipt) : Prop :=
  (r.job.kind ≠ .scripts ∧ r.scriptExecution = none) ∨
    ∃ tx trace, ScriptExecution.selected scope.commitments.projection scope.prepared r.job = some tx ∧
      tx.Wire ∧ ScriptExecution.admitted scope.prepared tx = true ∧ r.scriptExecution = some trace ∧
      trace.job = r.job ∧ trace.version = ScriptExecution.version tx ∧ trace.branch = tx.branch ∧
      ScriptInputs hash p tx r.job 0 (ScriptExecution.spends tx r.job.txIndex) r.job.previousOutputs trace.inputs

/-- The selected VM interpretation is common to the original receipt vector. -/
def ScriptSource (hash : Interpretation) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Prop :=
  ∃ prim, ∀ row ∈ rows, ScriptRow hash prim scope row

private theorem ScriptRow.checked {hash p scope row} (source : ScriptRow hash p scope row) :
    ∃ items, ScriptExecution.inspect scope.commitments.projection scope.prepared row = .ok items ∧
      ∀ w ∈ items, ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events w.signing = .ok () := by
  rcases source with ⟨other, none⟩ | ⟨tx, trace, picked, wire, admitted, attached, job, version, branch, rows⟩
  · exact ⟨[], by simp [ScriptExecution.inspect, ScriptExecution.selected, other, none], by simp⟩
  · obtain ⟨passed, digests⟩ := rows.checked wire
    exact ⟨_, by simp [ScriptExecution.inspect, picked, attached, admitted, job, version, branch, passed], digests⟩

/-- Relational VM evaluations and selected signing rows suffice for the
pure successful component check. No capture replay or staged success is used. -/
theorem ScriptSource.checked {hash scope rows} (source : ScriptSource hash scope rows) :
    ScriptExecution.check hash scope.commitments.projection scope.prepared rows = .ok () := by
  have gather (rows : List Receipt) (facts : ∀ row ∈ rows, ∃ prim, ScriptRow hash prim scope row) :
      ∃ items, ScriptExecution.collect scope.commitments.projection scope.prepared rows = .ok items ∧
        ∀ w ∈ items, ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events w.signing = .ok () := by
    induction rows with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons row rest ih =>
      obtain ⟨_, bound⟩ := facts row List.mem_cons_self
      obtain ⟨head, checked, first⟩ := bound.checked
      obtain ⟨tail, collected, more⟩ := ih (fun r mem => facts r (List.mem_cons_of_mem _ mem))
      refine ⟨head ++ tail, by simp [ScriptExecution.collect, checked, collected, bind, Except.bind, pure, Except.pure], ?_⟩
      intro w member
      exact (List.mem_append.mp member).elim (first w) (more w)
  obtain ⟨prim, facts⟩ := source
  obtain ⟨items, collected, all⟩ := gather rows (fun row mem => ⟨prim, facts row mem⟩)
  rw [ScriptExecution.check, collected]
  clear collected gather facts
  induction items with
  | nil => rfl
  | cons w tail ih =>
    simp [ScriptExecution.messages, all w List.mem_cons_self, ih (fun v mem => all v (List.mem_cons_of_mem _ mem)),
      Except.mapError, bind, Except.bind]

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
