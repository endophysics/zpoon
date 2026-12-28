module

import all Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8LegacyWork

public section

namespace Zcash.Runtime.NU8LegacyRetention

open Lean Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8LegacyWork

/-- Retention measurements indexed by the very loop derivation that incurred
its cost. Interrupted drivers have not reached the retention test. -/
inductive LegacyCounts : {backend : ScriptBackend.Backend} → {id : String} → {job : Nat} →
    {jobs : List Authorization.Legacy.Job} → {records : Array Authorization.Legacy.Record} →
    {observations : Array Json} → {bytes : Nat} →
    {reported : Option (Nat × Nat × VM.Failure)} → {world : NU8ScriptDrive.World} →
    {result : EST.Out IO.Error IO.RealWorld (Option V7LegacyProbe.Attempt)} →
    {cost : Collector.Cost} →
    LegacyLoop backend id job jobs records observations bytes reported world result cost →
    Nat → Nat → Nat → Prop where
  | done : LegacyCounts .done 0 0 0
  | interrupted (trace) (visit) : LegacyCounts (.interrupted trace visit) 0 0 0
  | refused (trace) (visit) (retain) : LegacyCounts (.refused trace visit retain) 1 0 0
  | semantic (trace) (visit : Collector.LegacyVisit input es false cost) (retain) :
      LegacyCounts (.semantic trace visit retain) 1 1 es.length
  | next (trace) (visit : Collector.LegacyVisit input es false cost) (retain) (tail)
      (counts : LegacyCounts tail tested kept slots) :
      LegacyCounts (.next trace visit retain tail) (tested + 1) (kept + 1) (es.length + slots)

inductive OldCounts : {backend : ScriptBackend.Backend} → {identity : Json} →
    {p : Policy.Prepared} → {limit : Nat} → {jobs : List Acceptance.OldScript.Job} →
    {records : List Acceptance.OldScript.Record} → {bytes : Nat} →
    {world : NU8ScriptDrive.World} →
    {result : EST.Out IO.Error IO.RealWorld (Except NU8OldScript.CollectFailure Acceptance.OldScript.Transcript)} →
    {cost : Collector.Cost} → OldLoop backend identity p limit jobs records bytes world result cost →
    Nat → Nat → Nat → Prop where
  | done : OldCounts .done 0 0 0
  | interrupted (trace) (visit) : OldCounts (.interrupted trace visit) 0 0 0
  | refused (trace) (visit) (retain) : OldCounts (.refused trace visit retain) 1 0 0
  | semantic (trace) (visit : Collector.OldVisit input es false cost) (retain) :
      OldCounts (.semantic trace visit retain) 1 1 es.length
  | next (trace) (visit : Collector.OldVisit input es false cost) (retain) (tail)
      (counts : OldCounts tail tested kept slots) :
      OldCounts (.next trace visit retain tail) (tested + 1) (kept + 1) (es.length + slots)

private theorem legacy_counts {backend id job jobs records observations bytes reported world result cost}
    (run : LegacyLoop backend id job jobs records observations bytes reported world result cost) :
    ∃ tested kept slots, LegacyCounts run tested kept slots ∧ tested ≤ jobs.length ∧
      kept ≤ tested ∧ slots ≤ cost .events := by
  induction run with
  | done => exact ⟨0, 0, 0, .done, by simp, by simp, by simp [Collector.zero]⟩
  | interrupted trace visit => exact ⟨0, 0, 0, .interrupted trace visit, by simp, by simp, Nat.zero_le _⟩
  | refused trace visit retain => exact ⟨1, 0, 0, .refused trace visit retain, by simp, by simp, Nat.zero_le _⟩
  | semantic trace visit retain =>
    refine ⟨1, 1, _, .semantic trace visit retain, by simp, by simp, ?_⟩
    cases visit
    simp [Collector.charge]
  | next trace visit retain tail ih =>
    obtain ⟨t, k, s, counts, ht, hk, hs⟩ := ih
    refine ⟨t+1, k+1, _, .next trace visit retain tail counts, ?_, ?_, ?_⟩
    · simpa using Nat.add_le_add_right ht 1
    · exact Nat.add_le_add_right hk 1
    · cases visit
      simp_all [Collector.add, Collector.charge]

private theorem old_counts {backend identity p limit jobs records bytes world result cost}
    (run : OldLoop backend identity p limit jobs records bytes world result cost) :
    ∃ tested kept slots, OldCounts run tested kept slots ∧ tested ≤ jobs.length ∧
      kept ≤ tested ∧ slots ≤ cost .events := by
  induction run with
  | done => exact ⟨0, 0, 0, .done, by simp, by simp, by simp [Collector.zero]⟩
  | interrupted trace visit => exact ⟨0, 0, 0, .interrupted trace visit, by simp, by simp, Nat.zero_le _⟩
  | refused trace visit retain => exact ⟨1, 0, 0, .refused trace visit retain, by simp, by simp, Nat.zero_le _⟩
  | semantic trace visit retain =>
    refine ⟨1, 1, _, .semantic trace visit retain, by simp, by simp, ?_⟩
    cases visit
    simp [Collector.charge]
  | next trace visit retain tail ih =>
    obtain ⟨t, k, s, counts, ht, hk, hs⟩ := ih
    refine ⟨t+1, k+1, _, .next trace visit retain tail counts, ?_, ?_, ?_⟩
    · simpa using Nat.add_le_add_right ht 1
    · exact Nat.add_le_add_right hk 1
    · cases visit
      simp_all [Collector.add, Collector.charge]

def Legacy (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (out : Coins.Proposal) (world : NU8ScriptDrive.World) (cost : Collector.Cost)
    (tested kept slots : Nat) : Prop :=
  ∃ run : NU8LegacyWork.Legacy backend id job out world cost, LegacyCounts run tested kept slots

theorem legacy_bound {backend id job out world cost}
    (run : NU8LegacyWork.Legacy backend id job out world cost) :
    ∃ tested kept slots, Legacy backend id job out world cost tested kept slots ∧
      tested ≤ (Authorization.Legacy.jobs out).length ∧ kept ≤ tested ∧ slots ≤ cost .events := by
  obtain ⟨t, k, s, graph, ht, hk, hs⟩ := legacy_counts run
  exact ⟨t, k, s, ⟨run, graph⟩, ht, hk, hs⟩

def Old (backend : ScriptBackend.Backend) (identity : Json) (p : Policy.Prepared)
    (limit : Nat) (world : NU8ScriptDrive.World) (cost : Collector.Cost)
    (tested kept slots : Nat) : Prop :=
  (∃ e, Acceptance.OldScript.plan p = .error e ∧
    NU8LegacyWork.Old backend identity p limit world cost ∧ tested = 0 ∧ kept = 0 ∧ slots = 0) ∨
  (∃ jobs, Acceptance.OldScript.plan p = .ok jobs ∧
    ∃ run : OldLoop backend identity p limit jobs [] 0 world
      (NU8OldScript.collect backend identity p limit world) cost,
      OldCounts run tested kept slots)

theorem old_bound {backend identity p limit world cost}
    (run : NU8LegacyWork.Old backend identity p limit world cost) :
    ∃ tested kept slots, Old backend identity p limit world cost tested kept slots ∧
      tested ≤ (Collector.oldJobs p).length ∧ kept ≤ tested ∧ slots ≤ cost .events := by
  cases plan : Acceptance.OldScript.plan p with
  | error e =>
    refine ⟨0, 0, 0, ?_, ?_, by simp, Nat.zero_le _⟩
    · exact Or.inl ⟨e, plan, run, rfl, rfl, rfl⟩
    · simp [Collector.oldJobs, plan]
  | ok jobs =>
    have loop : OldLoop backend identity p limit jobs [] 0 world
        (NU8OldScript.collect backend identity p limit world) cost := by
      simpa [NU8LegacyWork.Old, plan] using run
    obtain ⟨t, k, s, graph, ht, hk, hs⟩ := old_counts loop
    refine ⟨t, k, s, ?_, ?_, hk, hs⟩
    · exact Or.inr ⟨jobs, plan, loop, graph⟩
    · simpa [Collector.oldJobs, plan] using ht

end Zcash.Runtime.NU8LegacyRetention
