module

import all Init.Control.Except
import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.NU8PQWork
public import Zcash.Runtime.NU8PQWork

@[expose] public section

namespace Zcash.Runtime.NU8PQReplies
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Runtime.NU8PQWork

private def Valid (records : Array PQ.Record) : Prop :=
  ∀ r ∈ records.toList, ∀ opened, PQ.VM.parse r.input.script r.input.commitment = .ok opened →
    ∃ verdict, PQ.VM.Runs (PQ.program r.input opened) r.events verdict

private theorem valid_push {records : Array PQ.Record} {record : PQ.Record}
    (prior : Valid records)
    (new : ∀ opened, PQ.VM.parse record.input.script record.input.commitment = .ok opened →
      ∃ verdict, PQ.VM.Runs (PQ.program record.input opened) record.events verdict) :
    Valid (records.push record) := by
  intro r mem opened parsed
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact prior r mem opened parsed
  · exact new opened parsed

private theorem driver_pure_bind {α β} (x : α) (f : α → V7PQ.Driver β) :
    (pure x >>= f : V7PQ.Driver β) = f x := by rfl

private theorem driver_throw_bind {α β} (e : String) (f : α → V7PQ.Driver β) :
    (throw e >>= f : V7PQ.Driver β) = throw e := by rfl

private def kept : ForInStep NU8PQWork.State → Array PQ.Record
  | .done st => st.1
  | .yield st => st.1

private theorem item_valid {backend id s job st world result cost}
    (item : NU8PQWork.Item backend id s job st world result cost)
    (prior : Valid st.1) {decision after}
    (success : result = .ok (.ok decision) after) : Valid (kept decision) := by
  cases item with
  | parse parsed =>
    rename_i e
    simp only [NU8PQWork.step, parsed] at success
    simp only [driver_pure_bind, driver_throw_bind] at success
    split at success
    · cases success
      apply valid_push prior
      intro opened impossible
      simp [parsed] at impossible
    · cases success
  | execute parsed drive visit replay =>
    rename_i opened result events stop waiting cost
    simp only [NU8PQWork.step, parsed] at success
    change EST.bind _ _ _ = _ at success
    unfold EST.bind at success
    have actual := NU8PQDrive.driveRun_result drive
    unfold ExceptT.run at actual
    rw [actual] at success
    cases hresult : result with
    | error e after' => rw [hresult] at success; cases success
    | ok res after' =>
      rw [hresult] at success
      cases res with
      | error e => cases success
      | ok pair =>
        obtain ⟨receipts, verdict⟩ := pair
        have ⟨path, receiptsEq, _⟩ := NU8PQDrive.driveRun_success drive hresult
        have newValid : ∀ other, PQ.VM.parse job.script job.commitment = .ok other →
            ∃ v, PQ.VM.Runs (PQ.program job other)
              (PQ.Record.events ⟨job, some opened.body.data, receipts⟩) v := by
          intro other same
          have sameOpened : opened = other := Except.ok.inj (parsed.symm.trans same)
          subst other
          have eventsEq : (PQ.Record.mk job (some opened.body.data) receipts).events = events := by
            simp [PQ.Record.events, receiptsEq, V7PQ.receipt, List.map_map, Function.comp_def]
          rw [eventsEq]
          exact ⟨verdict, path⟩
        dsimp [ExceptT.bindCont] at success
        simp only [driver_pure_bind, driver_throw_bind] at success
        cases verdict with
        | error e =>
          cases hd : V7PQ.diagnose job opened (receipts.map PQ.Receipt.event) e with
          | none => simp only [hd] at success; cases success
          | some diagnosis =>
            simp only [hd] at success
            cases retained : NU8Framing.retain V7PQ.maxBytes st.2.2.1
              (V7PQ.render ⟨job, some opened.body.data, receipts⟩ (some diagnosis.json)) with
            | none => simp only [retained] at success; cases success
            | some next =>
              simp only [retained] at success
              cases success
              exact valid_push prior newValid
        | ok n =>
          simp only at success
          cases retained : NU8Framing.retain V7PQ.maxBytes st.2.2.1
            (V7PQ.render ⟨job, some opened.body.data, receipts⟩ none) with
          | none => simp only [retained] at success; cases success
          | some next =>
            simp only [retained] at success
            cases success
            exact valid_push prior newValid

private theorem loop_valid {backend id s jobs st world result cost}
    (run : NU8PQWork.Loop backend id s jobs st world result cost) :
    Valid st.1 → ∀ final after, result = .ok (.ok final) after → Valid final.1 := by
  induction run with
  | nil => intro prior final after returned; cases returned; exact prior
  | io => intro _ _ _ returned; cases returned
  | error => intro _ _ _ returned; cases returned
  | done item =>
    intro prior final after returned
    cases returned
    exact item_valid item prior rfl
  | next item tail ih =>
    intro prior final after returned
    have nextValid := item_valid item prior rfl
    exact ih nextValid final after returned

/-- Every retained parseable record is backed by the actual completed driver
execution, including the final semantic failure. -/
theorem records {backend id session out world n attempt after}
    (run : NU8PQWork.Run backend id session out world n)
    (returned : (V7PQ.collect backend id session out).run world = .ok (.ok attempt) after) :
    ∀ r ∈ attempt.records, ∀ opened,
      PQ.VM.parse r.input.script r.input.commitment = .ok opened →
      ∃ verdict, PQ.VM.Runs (PQ.program r.input opened) r.events verdict := by
  obtain ⟨result, loop, outcome⟩ := run
  rw [returned] at outcome
  cases result with
  | error e w => cases outcome
  | ok res w =>
    cases res with
    | error e => cases outcome
    | ok final =>
      cases final with
      | mk records rest =>
        cases rest with
        | mk observations rest =>
          cases rest with
          | mk size failure =>
            cases outcome
            have initial : Valid (#[] : Array PQ.Record) := by
              intro r mem; simp at mem
            exact loop_valid loop initial _ _ rfl

end Zcash.Runtime.NU8PQReplies
