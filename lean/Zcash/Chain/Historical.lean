module

public import Zcash.Validation.Historical.StateInvariant

@[expose] public section

namespace Zcash.Chain.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical
/-- States that arise only from successful genesis initialization and successful
prepared-block finalization. -/
inductive AcceptedHistory : State → Prop where
  | genesis (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      initializeGenesis profile block receipt = .ok state →
      AcceptedHistory state
  | step (before : State) (block : Block) (receivedAt : Nat) (prepared : Prepared)
      (receipts : List Receipt) (after : State) :
      AcceptedHistory before →
      prepareBlock before block receivedAt = .ok prepared →
      finalizePrepared prepared receipts = .ok after →
      AcceptedHistory after

/-- The worker can only advance through its actual public operations. -/
inductive WorkerReachable : Worker → Prop where
  | cold : WorkerReachable .cold
  | initialize (worker : Worker) (profile : Profile) (block : Block) (receipt : Receipt) :
      WorkerReachable worker →
      WorkerReachable (workerInitialize worker profile block receipt).1
  | prepare (worker : Worker) (block : Block) (receivedAt : Nat) :
      WorkerReachable worker →
      WorkerReachable (workerPrepare worker block receivedAt).1
  | finalize (worker : Worker) (receipts : List Receipt) :
      WorkerReachable worker →
      WorkerReachable (workerFinalize worker receipts).1
  | snapshot (worker : Worker) :
      WorkerReachable worker →
      WorkerReachable (workerSnapshot worker).1
  | close (worker : Worker) :
      WorkerReachable worker →
      WorkerReachable (workerClose worker).1

private def ReadyWitness : Worker → Prop
  | .cold | .closed => True
  | .ready state pending =>
      AcceptedHistory state ∧
        ∀ prepared, pending = some prepared →
          prepared.before = state ∧
            ∃ block receivedAt, prepareBlock state block receivedAt = .ok prepared

private theorem readyWitness_none (state : State) (history : AcceptedHistory state) :
    ReadyWitness (.ready state none) := by
  constructor
  · exact history
  · intro prepared equal
    simp at equal

private theorem workerReachable_ready_witness {worker : Worker}
    (reachable : WorkerReachable worker) : ReadyWitness worker := by
  induction reachable
  case cold => trivial
  next worker profile block receipt reachable ih =>
    cases worker with
    | cold =>
      cases initialized : initializeGenesis profile block receipt with
      | error reason => simp [workerInitialize, initialized, ReadyWitness]
      | ok state =>
        simp only [workerInitialize, initialized]
        exact readyWitness_none state
          (AcceptedHistory.genesis profile block receipt state initialized)
    | ready state pending => simpa [workerInitialize] using ih
    | closed => simp [workerInitialize, ReadyWitness]
  case prepare worker block receivedAt reachable ih =>
    cases worker with
    | cold => simp [workerPrepare, ReadyWitness]
    | ready state pending =>
      cases pending with
      | none =>
        cases prepared : prepareBlock state block receivedAt with
        | error reason =>
          cases reason <;> simpa [workerPrepare, prepared] using ih
        | ok candidate =>
          simp only [workerPrepare, prepared]
          constructor
          · exact ih.1
          · intro pending equal
            cases equal
            exact ⟨(prepareBlock_success_binding state block receivedAt candidate prepared).1,
              ⟨block, receivedAt, prepared⟩⟩
      | some pending => simpa [workerPrepare] using ih
    | closed => simp [workerPrepare, ReadyWitness]
  case finalize worker receipts reachable ih =>
    cases worker with
    | cold => simp [workerFinalize, ReadyWitness]
    | ready state pending =>
      cases pending with
      | none => simpa [workerFinalize] using ih
      | some prepared =>
        cases finalized : finalizePrepared prepared receipts with
        | error reason =>
          cases reason <;>
            simp only [workerFinalize, finalized] <;>
            first | exact ih | exact readyWitness_none state ih.1
        | ok after =>
          simp only [workerFinalize, finalized]
          rcases ih.2 prepared rfl with ⟨_, ⟨block, receivedAt, preparedAccepted⟩⟩
          exact readyWitness_none after
            (AcceptedHistory.step state block receivedAt prepared receipts after ih.1
              preparedAccepted finalized)
    | closed => simp [workerFinalize, ReadyWitness]
  case snapshot worker reachable ih =>
    cases worker <;> simpa [workerSnapshot] using ih
  case close worker reachable ih =>
    cases worker <;> simp [workerClose, ReadyWitness]

/-- Every reachable ready worker retains an actual accepted execution history. -/
theorem workerReachable_ready_history (state : State) (pending : Option Prepared)
    (reachable : WorkerReachable (.ready state pending)) :
    AcceptedHistory state :=
  (workerReachable_ready_witness reachable).1

/-- A reachable pending preparation is exactly the result of preparation from
its retained ready state. -/
theorem workerReachable_pending_witness (state : State) (prepared : Prepared)
    (reachable : WorkerReachable (.ready state (some prepared))) :
    prepared.before = state ∧
      ∃ block receivedAt, prepareBlock state block receivedAt = .ok prepared :=
  (workerReachable_ready_witness reachable).2 prepared rfl

/-- The combined ready-state witness also covers ready workers without pending
work. -/
theorem workerReachable_ready (state : State) (pending : Option Prepared)
    (reachable : WorkerReachable (.ready state pending)) :
    AcceptedHistory state ∧
      ∀ prepared, pending = some prepared →
        prepared.before = state ∧
          ∃ block receivedAt, prepareBlock state block receivedAt = .ok prepared :=
  workerReachable_ready_witness reachable

/-- An accepted worker-finalization response exposes its actual finalization,
returned state, height, and tip. -/
theorem workerFinalize_accepted_witness (state : State) (prepared : Prepared)
    (receipts : List Receipt) (next : Worker) (height : Nat) (tip : Hash32)
    (reachable : WorkerReachable (.ready state (some prepared)))
    (accepted : workerFinalize (.ready state (some prepared)) receipts =
      (next, .accepted height tip)) :
    ∃ after, finalizePrepared prepared receipts = .ok after ∧
      next = .ready after none ∧ height = after.height ∧ tip = after.tip ∧
        AcceptedHistory after := by
  cases finalized : finalizePrepared prepared receipts with
  | error reason =>
    cases reason <;> simp [workerFinalize, finalized] at accepted
  | ok after =>
    have response : next = .ready after none ∧ height = after.height ∧ tip = after.tip := by
      simpa [workerFinalize, finalized] using accepted.symm
    rcases workerReachable_pending_witness state prepared reachable with
      ⟨_, ⟨block, receivedAt, preparedAccepted⟩⟩
    exact ⟨after, rfl, response.1, response.2.1, response.2.2,
      AcceptedHistory.step state block receivedAt prepared receipts after
        (workerReachable_ready_history state (some prepared) reachable)
        preparedAccepted finalized⟩


/-- The induction runs over actual successful initialization and accepted
prepare/finalize pairs, so no caller has to assert UTXO origin or fee bounds. -/
theorem acceptedHistory_stateInvariant (state : State) (history : AcceptedHistory state) :
    StateInvariant state := by
  induction history with
  | genesis profile block receipt state initialized =>
      exact initializeGenesis_stateInvariant profile block receipt state initialized
  | step before block receivedAt prepared receipts after ancestor preparedOk accepted ih =>
      exact acceptedStep_preserves_stateInvariant before block receivedAt prepared receipts after ih preparedOk accepted

theorem workerReachable_stateInvariant (state : State) (pending : Option Prepared)
    (reachable : WorkerReachable (.ready state pending)) : StateInvariant state :=
  acceptedHistory_stateInvariant state (workerReachable_ready_history state pending reachable)

end Zcash.Chain.Historical
