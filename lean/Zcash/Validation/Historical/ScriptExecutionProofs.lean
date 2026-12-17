module

public import Zcash.Validation.Historical.ScriptStagedProofs
public import Zcash.Pools.Transparent.Script.VM.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Transaction.Transparent.Wire (InputView)
open ActionAuthorization (TxView)

attribute [local simp] bind Except.bind pure Except.pure Except.mapError

theorem replay_exact (tx : TxView) (i : Nat) (wire : InputView) (coin : Output)
    (events : List VM.Event) (result : Except VM.Failure Unit) :
    VM.replay (program tx i wire coin) events = .ok result ↔
    VM.Evaluation (context tx i wire) (wire.scriptSig.extract tx.bytes) coin.scriptPubKey events result :=
  (VM.replay_iff _ _ _).trans (VM.execute_iff _ _ _ _ _)

/-- A legal input evaluation under the matching meanings is accepted by
both pure checks used by the block consumer. This does not assert that a
redundant foreign provider or a bounded transport can always be obtained. -/
theorem InputSource.complete {hash p tx previous i wire coin events}
    (source : InputSource hash p tx previous i wire coin events) (original : tx.Wire) :
    VM.replay (program tx i wire coin) events = .ok (.ok ()) ∧
    ScriptDigest.check hash tx previous i events = .ok () :=
  ⟨(replay_exact _ _ _ _ _ _).mpr source.evaluated, ScriptDigest.check_complete original source.message⟩


private theorem replay_at {tx job start wires coins rows} (ok : replayInputs tx job start wires coins rows = .ok ())
    {i : Nat} {wire : InputView} (atWire : wires[i]? = some wire) :
    ∃ coin events, coins[i]? = some coin ∧ rows[i]? = some (start + i, events) ∧
      VM.replay (program tx (start+i) wire coin) events = .ok (.ok ()) := by
  induction wires generalizing start coins rows i with
  | nil => simp at atWire
  | cons w ws ih =>
    cases coins with
    | nil => simp [replayInputs] at ok
    | cons coin tail =>
      cases rows with
      | nil => simp [replayInputs] at ok
      | cons row rest =>
        obtain ⟨index, events⟩ := row
        simp only [replayInputs] at ok
        split at ok <;> try contradiction
        rename_i same
        simp at same
        subst index
        cases result : VM.replay (program tx start w coin) events with
        | error e => simp [result] at ok
        | ok value =>
          cases value with
          | error e => simp [result] at ok
          | ok _ =>
            simp only [result] at ok
            cases i with
            | zero =>
              simp at atWire
              subst wire
              exact ⟨coin, events, rfl, rfl, result⟩
            | succ i =>
              simpa [Nat.add_assoc, Nat.add_comm 1] using ih ok (i := i) atWire

/-- A replayed Script error identifies the exact reached row and its failing
evaluation, independently of any later input rows. -/
theorem replayInputs_failed {tx job start wires coins rows txIndex input cause}
    (failed : replayInputs tx job start wires coins rows = .error (.script txIndex input cause)) :
    job.txIndex = txIndex ∧ ∃ offset wire coin events, input = start + offset ∧
      wires[offset]? = some wire ∧ coins[offset]? = some coin ∧
      rows[offset]? = some (input, events) ∧
      VM.replay (program tx input wire coin) events = .ok (.error cause) := by
  induction wires generalizing start coins rows with
  | nil =>
    cases coins <;> cases rows <;> simp [replayInputs] at failed
  | cons wire wires ih =>
    cases coins with
    | nil => simp [replayInputs] at failed
    | cons coin coins =>
      cases rows with
      | nil => simp [replayInputs] at failed
      | cons row rows =>
        obtain ⟨index, events⟩ := row
        simp only [replayInputs] at failed
        split at failed
        · simp_all
        · rename_i same
          have same : index = start := by omega
          subst index
          cases result : VM.replay (program tx start wire coin) events with
          | error e => simp [result] at failed
          | ok outcome =>
            cases outcome with
            | error e =>
              simp only [result, Except.error.injEq, Error.script.injEq] at failed
              obtain ⟨htx, rfl, rfl⟩ := failed
              exact ⟨htx, 0, wire, coin, events, by simp, rfl, rfl, rfl, result⟩
            | ok u =>
              cases u
              simp only [result] at failed
              obtain ⟨htx, offset, w, c, ev, pos, hw, hc, hr, eval⟩ := ih failed
              refine ⟨htx, offset + 1, w, c, ev, ?_, ?_, ?_, ?_, eval⟩
              · omega
              · simpa using hw
              · simpa using hc
              · simpa using hr

private theorem collect_failed_receipt {projection prepared receipts txIndex input cause}
    (failed : collect projection prepared receipts = .error (.script txIndex input cause)) :
    ∃ r, r ∈ receipts ∧ inspect projection prepared r = .error (.script txIndex input cause) ∧
      ∀ w ∈ failedPrefix projection prepared [r], w ∈ failedPrefix projection prepared receipts := by
  induction receipts with
  | nil => simp [collect] at failed
  | cons r rs ih =>
    cases first : inspect projection prepared r with
    | error e =>
      simp only [collect, first, bind, Except.bind, Except.error.injEq] at failed
      subst e
      refine ⟨r, by simp, first, ?_⟩
      intro w member
      simpa [failedPrefix, first] using member
    | ok work =>
      have tail : collect projection prepared rs = .error (.script txIndex input cause) := by
        cases rest : collect projection prepared rs with
        | error e => simpa [collect, first, rest] using failed
        | ok work' => simp [collect, first, rest] at failed
      obtain ⟨r', member, inspected, sub⟩ := ih tail
      refine ⟨r', by simp [member], inspected, ?_⟩
      intro w inRow
      simp only [failedPrefix, first, List.mem_append]
      exact Or.inr (sub w inRow)

private theorem collect_member {projection prepared receipts work}
    (made : collect projection prepared receipts = .ok work) {r : Receipt} (member : r ∈ receipts) :
    ∃ items, inspect projection prepared r = .ok items ∧ ∀ w ∈ items, w ∈ work := by
  induction receipts generalizing work with
  | nil => simp at member
  | cons head rest ih =>
    cases first : inspect projection prepared head with
    | error e => simp [collect, first] at made
    | ok front =>
      cases next : collect projection prepared rest with
      | error e => simp [collect, first, next] at made
      | ok back =>
        simp [collect, first, next] at made
        subst work
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨_, first, fun w h => List.mem_append_left _ h⟩
        · obtain ⟨_, eq, sub⟩ := ih next later
          exact ⟨_, eq, fun w h => List.mem_append_right _ (sub w h)⟩

private theorem checked_digest {hash work} (ok : messages hash work = .ok ()) {w : Work} (member : w ∈ work) :
    ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events = .ok () := by
  induction work with
  | nil => simp at member
  | cons head rest ih =>
    cases first : ScriptDigest.check hash head.tx head.job.previousOutputs head.input head.events with
    | error e => simp [messages, first] at ok
    | ok u =>
      cases u
      rcases List.mem_cons.mp member with rfl | later
      · exact first
      · exact ih (by simpa [messages, first] using ok) later

/-- Every verification in a reached row has its source digest, including rows
from earlier inputs and false verification results. -/
theorem failed_prefix_message {hash projection prepared receipts}
    {exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply}
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    {job txIndex input : Nat} {cause : VM.Failure}
    (replayed : collect projection prepared receipts = .error (.script txIndex input cause))
    (rejected : checkM (m := Id) exchange job projection prepared receipts =
      .error (.script txIndex input cause))
    {w : Work} (reached : w ∈ failedPrefix projection prepared receipts)
    (original : w.tx.Wire) {trial digest result}
    (event : VM.Event.verify trial digest result ∈ w.events) :
    ScriptDigest.DigestSpec hash w.tx w.job.previousOutputs w.input trial digest := by
  have checked := checkM_script_error_sound hash exchange truth job projection prepared receipts
    txIndex input cause replayed rejected
  exact ScriptDigest.check_sound original (checked_digest checked reached) event

/-- A reached failing input has its relational failure, truthful primitive
interpretation, and source-bound messages; no assertion of ECDSA success. -/
theorem failed_outcome_source {hash projection prepared receipts p}
    {exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply}
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (primitives : ∀ w ∈ failedPrefix projection prepared receipts, ∀ e ∈ w.events, VM.Meaning p e)
    {job txIndex input : Nat} {cause : VM.Failure}
    (replayed : collect projection prepared receipts = .error (.script txIndex input cause))
    (rejected : checkM (m := Id) exchange job projection prepared receipts =
      .error (.script txIndex input cause))
    {w : Work} (reached : w ∈ failedPrefix projection prepared receipts)
    (original : w.tx.Wire)
    {wire : InputView} {coin : Output}
    (selected : w.tx.supported.inputs[w.input]? = some wire)
    (spent : w.job.previousOutputs[w.input]? = some coin)
    (evaluation : VM.replay (program w.tx w.input wire coin) w.events = .ok (.error cause)) :
    FailedInputSource hash p w.tx w.job.previousOutputs w.input wire coin w.events cause := by
  refine ⟨selected, spent, (replay_exact _ _ _ _ _ _).mp evaluation,
    primitives w reached, ?_⟩
  intro trial digest result event
  exact failed_prefix_message truth replayed rejected reached original event

/-- A staged Script rejection identifies a source-bound failing input, rather
than merely asserting that some unrelated input failed. -/
theorem failed_outcome {hash projection prepared receipts p}
    {exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply}
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (primitives : ∀ w ∈ failedPrefix projection prepared receipts, ∀ e ∈ w.events, VM.Meaning p e)
    {job txIndex input : Nat} {cause : VM.Failure}
    (rejected : checkM (m := Id) exchange job projection prepared receipts =
      .error (.script txIndex input cause))
    (original : ∀ r ∈ receipts, ∀ tx, selected projection r.job = some tx → tx.Wire) :
    ∃ r ∈ receipts, ∃ t tx wire coin events,
      r.scriptExecution = some t ∧ selected projection r.job = some tx ∧
      t.job = r.job ∧ t.version = version tx ∧ t.branch = tx.branch ∧
      admitted prepared tx = true ∧ r.job.txIndex = txIndex ∧
      t.inputs[input]? = some (input, events) ∧
      FailedInputSource hash p tx r.job.previousOutputs input wire coin events cause := by
  have replayed := checkM_script_error_replayed exchange job projection prepared receipts
    txIndex input cause rejected
  obtain ⟨r, member, inspected, sub⟩ := collect_failed_receipt replayed
  cases choice : selected projection r.job with
  | none => cases trace : r.scriptExecution <;> simp [inspect, choice, trace] at inspected
  | some tx =>
    cases trace : r.scriptExecution with
    | none => simp [inspect, choice, trace] at inspected
    | some t =>
      have inspectedOriginal := inspected
      simp only [inspect, choice, trace] at inspected
      split at inspected <;> try cases inspected
      rename_i allowed
      split at inspected <;> try cases inspected
      rename_i bound
      have admittedTx : admitted prepared tx = true := by simpa using allowed
      cases running : replayInputs tx r.job 0 (spends tx r.job.txIndex) r.job.previousOutputs t.inputs with
      | ok u => cases u; simp [running] at inspected
      | error e =>
        simp only [running, Except.error.injEq] at inspected
        subst e
        obtain ⟨htx, offset, wire, coin, events, pos, found, spent, row, evaluated⟩ :=
          replayInputs_failed running
        simp only [Nat.zero_add] at pos
        subst offset
        have selectedWire : tx.supported.inputs[input]? = some wire := by
          by_cases zero : r.job.txIndex = 0
          · simp [spends, zero] at found
          · simpa [spends, zero] using found
        have reached : (⟨tx, r.job, input, events⟩ : Work) ∈ failedPrefix projection prepared receipts := by
          apply sub
          simp only [failedPrefix, inspectedOriginal, choice, trace, List.mem_map]
          refine ⟨(input, events), ?_, rfl⟩
          apply List.mem_of_getElem? (i := input)
          simpa [List.getElem?_take_of_succ] using row
        refine ⟨r, member, t, tx, wire, coin, events, trace, choice,
          bound.1, bound.2.1, bound.2.2, admittedTx, htx, row, ?_⟩
        exact failed_outcome_source truth primitives replayed rejected reached
          (original r member tx choice) selectedWire spent evaluated

/-- The selected receipt is not a predicate about Script. Its ordered primitive
results are consumed by the uniquely derived original programs and message trees. -/
theorem input_source {hash projection prepared receipts p} {r : Receipt} {tx : TxView} {i : Nat} {wire : InputView}
    (ok : check hash projection prepared receipts = .ok ())
    (truth : Truthful p receipts) (member : r ∈ receipts) (choice : selected projection r.job = some tx)
    (ordinary : 0 < r.job.txIndex) (original : tx.Wire) (found : tx.supported.inputs[i]? = some wire) :
    ∃ t coin events, r.scriptExecution = some t ∧ t.job = r.job ∧
      t.version = version tx ∧ t.branch = tx.branch ∧ tx.branch = branchId prepared.era ∧
      admitted prepared tx = true ∧ t.inputs[i]? = some (i,events) ∧
      InputSource hash p tx r.job.previousOutputs i wire coin events := by
  cases made : collect projection prepared receipts with
  | error e =>
    cases e <;> simp [check, made] at ok
    split at ok <;> simp_all
  | ok work =>
    have checked : messages hash work = .ok () := by simpa [check, made] using ok
    obtain ⟨items, inspected, sub⟩ := collect_member made member
    cases trace : r.scriptExecution with
    | none => simp [inspect, choice, trace] at inspected
    | some t =>
      simp only [inspect, choice, trace] at inspected
      split at inspected <;> try contradiction
      rename_i allowed
      simp at allowed
      split at inspected <;> try contradiction
      rename_i bound
      have policy := allowed
      unfold admitted at policy
      have branch := (Bool.and_eq_true _ _).mp policy
      cases running : replayInputs tx r.job 0 (spends tx r.job.txIndex) r.job.previousOutputs t.inputs with
      | error e => simp [running] at inspected
      | ok u =>
        cases u
        simp only [running, Except.ok.injEq] at inspected
        subst items
        simp only [spends, ite_eq_right (Nat.ne_of_gt ordinary)] at running
        obtain ⟨coin, events, spent, atIndex, evaluated⟩ := replay_at running found
        simp only [Nat.zero_add] at atIndex evaluated
        have row := List.mem_of_getElem? atIndex
        have digest := checked_digest checked (sub ⟨tx,r.job,i,events⟩ (List.mem_map.mpr ⟨_, row, rfl⟩))
        refine ⟨t, coin, events, rfl, bound.1, bound.2.1, bound.2.2, eq_of_beq branch.1, allowed,
          atIndex, found, spent, (replay_exact _ _ _ _ _ _).mp evaluated,
          truth r member t trace _ row, ?_⟩
        exact fun _ _ _ mem => ScriptDigest.check_sound original digest mem

end Zcash.Validation.Historical.ScriptExecution
