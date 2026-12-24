module

import all Zcash.Runtime.NU8PQReplies
public import Zcash.Runtime.NU8PQWork

public section

namespace Zcash.Runtime.NU8PQRetention
open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Resources

private abbrev Counts := Nat × Nat × Nat

private def retained (size : Nat) (r : PQ.Record) (detail : Option Json) : Counts :=
  match NU8Framing.retain V7PQ.maxBytes size (V7PQ.render r detail) with
  | none => (1, 0, 0)
  | some _ => (1, 1, r.events.length)

/-- Counts the actual call to retain, not the text of an operational error. -/
private def itemCounts (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (job : PQ.Job) (st : NU8PQWork.State) (world : NU8PQWork.World) : Counts :=
  match PQ.VM.parse job.script job.commitment with
  | .error e =>
    let phase := if e == .commitment then "commitment" else "parse"
    retained st.2.2.1 ⟨job, none, []⟩ (some (V7PQ.Diagnosis.json ⟨e, phase, none⟩))
  | .ok opened =>
    match (V7PQ.drive backend id (PQ.header s job opened.body.data)
      (PQ.program job opened) #[]).run world with
    | .ok (.ok (receipts, .ok _)) _ =>
      retained st.2.2.1 ⟨job, some opened.body.data, receipts⟩ none
    | .ok (.ok (receipts, .error e)) _ =>
      match V7PQ.diagnose job opened (receipts.map PQ.Receipt.event) e with
      | none => (0, 0, 0)
      | some d => retained st.2.2.1 ⟨job, some opened.body.data, receipts⟩ (some d.json)
    | _ => (0, 0, 0)

private theorem retained_bound (size : Nat) (r : PQ.Record) (detail : Option Json) :
    (retained size r detail).1 ≤ 1 ∧
    (retained size r detail).2.1 ≤ (retained size r detail).1 ∧
    (retained size r detail).2.2 ≤ r.events.length := by
  unfold retained
  split <;> simp

private theorem item_bound {backend id s job st world result cost}
    (item : NU8PQWork.Item backend id s job st world result cost) :
    let n := itemCounts backend id s job st world
    n.1 ≤ 1 ∧ n.2.1 ≤ n.1 ∧ n.2.2 ≤ cost .events := by
  cases item with
  | parse parsed =>
    rename_i e
    simp only [itemCounts, parsed]
    have h := retained_bound st.2.2.1 ⟨job, none, []⟩
      (some (V7PQ.Diagnosis.json ⟨e, if e == .commitment then "commitment" else "parse", none⟩))
    simpa [PQ.Record.events, Collector.zero] using h
  | execute parsed drive visit replay =>
    rename_i opened result events stop waiting cost
    simp only [itemCounts, parsed]
    have actual := NU8PQDrive.driveRun_result drive
    rw [actual]
    cases hr : result with
    | error e after => simp
    | ok res after =>
      cases res with
      | error e => simp
      | ok pair =>
        obtain ⟨receipts, verdict⟩ := pair
        have ⟨_, receiptsEq, _⟩ := NU8PQDrive.driveRun_success drive hr
        have len : (PQ.Record.mk job (some opened.body.data) receipts).events.length = events.length := by
          simp [PQ.Record.events, receiptsEq, V7PQ.receipt, List.map_map, Function.comp_def]
        have ce : events.length ≤ NU8PQWork.charge backend s job opened events result cost .events := by
          rw [hr] at replay
          obtain ⟨n, _, hc⟩ := replay
          subst cost
          unfold NU8PQWork.charge
          rw [hr]
          cases verdict <;> split <;> simp_all [NU8PQWork.replayCost, Collector.add, Collector.charge] <;> omega
        rw [hr] at ce
        cases verdict with
        | ok n =>
          have h := retained_bound st.2.2.1 ⟨job, some opened.body.data, receipts⟩ none
          rw [len] at h
          exact ⟨h.1, h.2.1, Nat.le_trans h.2.2 ce⟩
        | error e =>
          simp only
          cases V7PQ.diagnose job opened (receipts.map PQ.Receipt.event) e with
          | none => simp
          | some d =>
            have h := retained_bound st.2.2.1 ⟨job, some opened.body.data, receipts⟩ (some d.json)
            rw [len] at h
            exact ⟨h.1, h.2.1, Nat.le_trans h.2.2 ce⟩

private inductive Trace (backend : V7PQ.Backend) (id : String) (s : PQ.Session) :
    {jobs : List PQ.Job} → {st : NU8PQWork.State} → {world : NU8PQWork.World} →
    {result : NU8PQWork.Output NU8PQWork.State} → {cost : Collector.Cost} →
    NU8PQWork.Loop backend id s jobs st world result cost → Nat → Nat → Nat → Prop where
  | nil : Trace backend id s (.nil : NU8PQWork.Loop backend id s [] st world (.ok (.ok st) world) Collector.zero) 0 0 0
  | io (item : NU8PQWork.Item backend id s job st world (.error e after) c) :
      Trace backend id s (.io (jobs := jobs) item) (itemCounts backend id s job st world).1
        (itemCounts backend id s job st world).2.1 (itemCounts backend id s job st world).2.2
  | error (item : NU8PQWork.Item backend id s job st world (.ok (.error e) after) c) :
      Trace backend id s (.error (jobs := jobs) item) (itemCounts backend id s job st world).1
        (itemCounts backend id s job st world).2.1 (itemCounts backend id s job st world).2.2
  | done (item : NU8PQWork.Item backend id s job st world (.ok (.ok (.done st')) after) c) :
      Trace backend id s (.done (jobs := jobs) item) (itemCounts backend id s job st world).1
        (itemCounts backend id s job st world).2.1 (itemCounts backend id s job st world).2.2
  | next (item : NU8PQWork.Item backend id s job st world (.ok (.ok (.yield st')) after) c)
      (tail : NU8PQWork.Loop backend id s jobs st' after result d)
      (trace : Trace backend id s tail t k n) :
      Trace backend id s (.next item tail) ((itemCounts backend id s job st world).1 + t)
        ((itemCounts backend id s job st world).2.1 + k) ((itemCounts backend id s job st world).2.2 + n)

private theorem trace_exists {backend id s jobs st world result cost}
    (loop : NU8PQWork.Loop backend id s jobs st world result cost) :
    ∃ t k n, Trace backend id s loop t k n ∧ t ≤ jobs.length ∧ k ≤ t ∧ n ≤ cost .events := by
  induction loop with
  | nil => exact ⟨0, 0, 0, .nil, by simp, by simp, by simp [Collector.zero]⟩
  | io item =>
    have h := item_bound item
    exact ⟨_, _, _, .io item, by simp only [List.length_cons]; omega, h.2.1, h.2.2⟩
  | error item =>
    have h := item_bound item
    exact ⟨_, _, _, .error item, by simp only [List.length_cons]; omega, h.2.1, h.2.2⟩
  | done item =>
    have h := item_bound item
    exact ⟨_, _, _, .done item, by simp only [List.length_cons]; omega, h.2.1, h.2.2⟩
  | next item tail ih =>
    obtain ⟨t, k, n, trace, ht, hk, hn⟩ := ih
    have h := item_bound item
    refine ⟨_, _, _, .next item tail trace, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · omega
    · simp only [Collector.add]; omega

/-- The counts are indexed by the same collector loop and cost as the work witness. -/
def Run (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (out : Coins.Proposal) (world : ST.Internal.Void IO.RealWorld) (cost : Collector.Cost)
    (tested kept slots : Nat) : Prop :=
  ∃ result, ∃ loop : NU8PQWork.Loop backend id s (PQ.jobs out) (#[], #[], 0, none) world result cost,
    NU8PQWork.finish result = (V7PQ.collect backend id s out).run world ∧ Trace backend id s loop tested kept slots

theorem bound {backend id s out world cost}
    (run : NU8PQWork.Run backend id s out world cost) :
    ∃ tested kept slots, Run backend id s out world cost tested kept slots ∧
      tested ≤ (PQ.jobs out).length ∧ kept ≤ tested ∧ slots ≤ cost .events := by
  obtain ⟨result, loop, outcome⟩ := run
  obtain ⟨t, k, n, trace, ht, hk, hn⟩ := trace_exists loop
  exact ⟨t, k, n, ⟨result, loop, outcome, trace⟩, ht, hk, hn⟩

end Zcash.Runtime.NU8PQRetention
