module

import all Zcash.Runtime.NU8LegacyWork
import all Zcash.Experimental.NU8.Resources.ReplayWork
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Experimental.NU8.Resources.ReplayWork

public section

namespace Zcash.Runtime.NU8LegacyReplies

open Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8LegacyWork

private def LegacyRecords (records : List Authorization.Legacy.Record) : Prop :=
  ∀ r ∈ records, ∃ verdict, VM.Runs (Authorization.Legacy.program r.input) r.events verdict

private theorem legacy_extend {input es cost records}
    (visit : Collector.LegacyVisit input es false cost) (previous : LegacyRecords records) :
    LegacyRecords (records ++ [⟨input, es⟩]) := by
  cases visit with
  | finished run trace =>
    intro r member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact previous r member
    · exact ⟨_, run⟩

private theorem legacy_loop_records {backend id job jobs records observations bytes reported world result cost}
    (run : LegacyLoop backend id job jobs records observations bytes reported world result cost)
    (prior : LegacyRecords records.toList) :
    ∀ attempt endWorld, result = .ok (some attempt) endWorld → LegacyRecords attempt.records := by
  induction run with
  | done =>
    intro attempt endWorld eq
    cases eq
    exact prior
  | interrupted trace visit =>
    intro attempt endWorld eq
    cases eq
  | refused trace visit retain =>
    intro attempt endWorld eq
    cases eq
  | semantic trace visit retain =>
    intro attempt endWorld eq
    cases eq
    simpa using legacy_extend visit prior
  | next trace visit retain tail ih =>
    apply ih
    simpa using legacy_extend visit prior

theorem legacy_records {backend id job out world cost attempt endWorld}
    (run : Legacy backend id job out world cost)
    (returned : V7LegacyProbe.collect backend id job out world = .ok (some attempt) endWorld) :
    ∀ r ∈ attempt.records, ∃ verdict,
      VM.Runs (Authorization.Legacy.program r.input) r.events verdict := by
  exact legacy_loop_records run (by simp [LegacyRecords]) attempt endWorld returned

private theorem old_loop_records {backend identity p limit jobs records bytes world result cost}
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (assoc : Associated backend)
    (run : OldLoop backend identity p limit jobs records bytes world result cost) :
    ∀ transcript endWorld, result = .ok (.ok transcript) endWorld →
      ∃ suffix, transcript.records = records.reverse ++ suffix ∧
        ReplayWork.OldReplies hash jobs suffix := by
  induction run with
  | done =>
    intro transcript endWorld eq
    cases eq
    exact ⟨[], by simp, by simp [ReplayWork.OldReplies]⟩
  | interrupted trace visit =>
    intro transcript endWorld eq
    cases eq
  | refused trace visit retain =>
    intro transcript endWorld eq
    cases eq
  | @semantic input world es reason nextWorld cost bytes nextBytes rest records trace visit retain =>
    intro transcript endWorld eq
    cases eq
    have outcome := trace.outcome (old_associated backend assoc identity p.request.parameters.job input)
    cases outcome with
    | finished execution =>
      rename_i es
      refine ⟨[⟨input.occurrence, input.input, es⟩], ?_, ?_⟩
      · simp
      · simp only [ReplayWork.OldReplies, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
        exact ⟨_, execution, by simp⟩
  | @next input world es nextWorld cost bytes nextBytes rest records result other trace visit retain tail ih =>
    intro transcript endWorld eq
    obtain ⟨suffix, same, replies⟩ := ih transcript endWorld eq
    have outcome := trace.outcome (old_associated backend assoc identity p.request.parameters.job input)
    cases outcome with
    | finished execution =>
      rename_i es
      refine ⟨⟨input.occurrence, input.input, es⟩ :: suffix, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using same
      · simp only [ReplayWork.OldReplies, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
        exact ⟨_, execution, fun _ _ => replies⟩

/-- Only records aligned with their actual entered old job are required:
duplicate occurrence/input coordinates do not identify unrelated jobs. -/
theorem old_replies {backend identity p limit world cost transcript endWorld}
    (assoc : Associated backend) (run : Old backend identity p limit world cost)
    (returned : NU8OldScript.collect backend identity p limit world = .ok (.ok transcript) endWorld) :
    ReplayWork.OldReplies Zcash.Primitives.Blake2b256.Model.hash
      (Collector.oldJobs p) transcript.records := by
  cases plan : Acceptance.OldScript.plan p with
  | error e =>
    simp only [Old, plan] at run
    rw [run.2] at returned
    cases returned
  | ok jobs =>
    simp only [Old, plan] at run
    obtain ⟨suffix, same, replies⟩ := old_loop_records
      Zcash.Primitives.Blake2b256.Model.hash assoc run transcript endWorld returned
    simpa [Collector.oldJobs, plan] using same ▸ replies

end Zcash.Runtime.NU8LegacyReplies
