module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Experimental.NU8.Authorization.ScopeProofs
public import Zcash.Pools.Transparent.Script.VM.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Pools.Transparent.Script Zcash.Network.Historical

/-- Replay is exact for errors too; a well-associated false trial is not
itself a protocol failure or necessarily a failed Script. -/
theorem replay_iff (r result) : replay r = .ok result ↔ Execution r result := by
  unfold replay Execution program
  split
  next messages =>
    rw [VM.replay_iff, VM.execute_iff]
    refine ⟨fun run => ⟨run, ?_⟩, And.left⟩
    intro trial digest b member
    simpa using List.all_eq_true.mp messages _ member
  next mismatch =>
    refine ⟨by intro h; contradiction, fun h => ?_⟩
    apply False.elim
    apply mismatch
    apply List.all_eq_true.mpr
    intro event member
    cases event with
    | verify trial digest b => simpa using h.2 trial digest b member
    | _ => rfl

/-- Construction needs a meaning for primitives, not an oracle for Script. -/
theorem construct (p : VM.Primitives) (input : Job) :
    ∃ events result, replay ⟨input, events⟩ = .ok result ∧
      (∀ e ∈ events, VM.Meaning p e) ∧ Execution ⟨input, events⟩ result := by
  obtain ⟨events, result, path, truth, messages⟩ :=
    VM.realize p (fun _ => input.message) (program input)
  have executed : Execution ⟨input, events⟩ result :=
    ⟨(VM.execute_iff ..).mp ((VM.replay_iff ..).mp path), messages⟩
  exact ⟨events, result, (replay_iff ..).mpr executed, truth, executed⟩

theorem accepted_iff (records) : accepted records = true ↔
    ∀ r ∈ records, Execution r (.ok ()) := by
  unfold accepted
  rw [List.all_eq_true]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  rw [← replay_iff]
  cases replay r with
  | error => simp
  | ok result => cases result <;> simp

structure Authorized (p : Profile) (q : Coins.Request) (t : Transcript) (c : Coverage) : Prop where
  epoch : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Registered
  resolved : Coins.Component p (normalize q) c.proposal
  scope : t.scope = binding p q
  records : c.legacy = t.records
  order : c.legacy.map Record.input = jobs c.proposal
  execution : ∀ r ∈ c.legacy, Execution r (.ok ())

theorem check_iff (p q t c) : (check p q t).2 = .ok c ↔ Authorized p q t c := by
  change ((Authorization.submit p q).2.bind fun out => finish p q out t) = .ok c ↔ _
  constructor
  · intro ok
    cases h : (Authorization.submit p q).2 with
    | error => simp [h, Except.bind] at ok
    | ok out =>
      simp only [h, Except.bind, finish] at ok
      split at ok <;> try contradiction
      rename_i association
      split at ok <;> try contradiction
      rename_i success
      cases ok
      obtain ⟨epoch, registry, done⟩ := (Authorization.submit_iff ..).mp h
      exact ⟨epoch, registry, done, association.1, rfl, association.2, (accepted_iff _).mp success⟩
  · intro h
    have ok := (Authorization.submit_iff p q c.proposal).mpr ⟨h.epoch, h.registered, h.resolved⟩
    have success := (accepted_iff _).mpr h.execution
    simp only [ok, Except.bind, finish, h.scope, ← h.records, h.order, success, and_self, ite_true]

theorem failure_preserves {p q t e} (failure : (check p q t).2 = .error e)
    (next : Coins.Request) (fresh : Transcript) :
    check p q t = (q.parent, .error e) ∧
    check p {next with parent := (check p q t).1} fresh =
      check p {next with parent := q.parent} fresh := ⟨Prod.ext rfl failure, rfl⟩

/-- Exact location in the suspension tree before the next operation. -/
inductive Consumed : VM.Plan Unit → List VM.Event → VM.Plan Unit → Prop where
  | nil : Consumed plan [] plan
  | attempt : Consumed next xs rest → Consumed (.attempt c next) (.attempt c :: xs) rest
  | hash {output : ByteArray} {a : VM.Algorithm} : output.size = a.width → Consumed (k output) xs rest →
      Consumed (.hash site a input k) (.hash site a input output :: xs) rest
  | verify {digest : ByteArray} : digest.size = 32 → Consumed (k b) xs rest →
      Consumed (.verify trial k) (.verify trial digest b :: xs) rest

private theorem cut_verify {plan : VM.Plan Unit} {before after trial digest b result}
    (run : VM.Runs plan (before ++ VM.Event.verify trial digest b :: after) result) :
    ∃ k, Consumed plan before (.verify trial k) ∧ VM.Runs (k b) after result := by
  induction before generalizing plan with
  | nil => cases run with | verify _ tail => exact ⟨_, .nil, tail⟩
  | cons event xs ih =>
    cases run with
    | attempt tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .attempt h, r⟩
    | hash w tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .hash w h, r⟩
    | verify w tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .verify w h, r⟩

/-- The suffix starts at the continuation selected by this very Boolean,
even when another event has equal bytes. -/
theorem Execution.trial {r result before after trial digest b}
    (run : Execution r result) (v7 : r.input.context.requireAll = true)
    (atEvent : r.events = before ++ VM.Event.verify trial digest b :: after) :
    digest = r.input.message.val ∧ VM.VerifyOrigin (.verify trial digest b) ∧
    ∃ k, Consumed (program r.input) before (.verify trial k) ∧ VM.Runs (k b) after result := by
  have member : VM.Event.verify trial digest b ∈ r.events := by simp [atEvent]
  have path := (VM.execute_iff ..).mpr run.1
  rw [atEvent] at path
  exact ⟨run.2 _ _ _ member, VM.evaluation_verify_origin run.1 v7 _ member, cut_verify path⟩

end Zcash.Experimental.NU8.Authorization.Legacy
