import Zcash.Runtime.NU8SelectionSessionRecorded
import Zcash.Runtime.NU8SessionMoneyRecorded

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance Monetary
open Parallel.SpendBatch (OwnedSession Observation TranscriptBad)
open NU8BatchPublication NU8BatchOwner

/-- Read the owner's prefix from the finite measured execution itself. The
book, EOF world, and historical cut remain the installed indices. Both
monetary corollaries use these same observed commands and debits. -/
theorem SelectorSessionRun.settlementFromCut {d m old modern check replay installed reader commands invocation s final exit observations}
    {meaning p} {boundary : Boundary meaning p} {owner : OwnedSession cap} {path : owner.Coordinates}
    (run : SelectorSessionRun old modern (some check) replay installed reader commands invocation
      (selectorInitial replay d.handle.session (some d.handle)) s final exit observations)
    (host : SelectorOwnerServices d m old modern (some check) replay installed reader)
    (history : RecordedRoot d (some check) m replay.controller.active)
    (base : boundary.base = replay.controller.active)
    (closed : Closed d path) (later : OwnerContinues d exit d.last) :
    ∃ publications trace charges,
      RecordedPrefix d m replay.controller.active (some check) old none final.book publications s exit trace ∧
      RecordedPrefixCharges d (some check) trace charges ∧ SessionDebits d s exit charges path ∧
      ((∀ command ∈ trace, RecordedOpeningLaws boundary d (some check) command) →
        (∀ command ∈ trace, RecordedDeterminism d check command) →
        SessionMoney boundary final.book ∧ DeterministicBook final.book) ∧
      (∀ lifetime : List Observation,
        (∀ command ∈ trace, RecordedOpeningLaws boundary d (some check) command) →
        path.observations ⊆ lifetime → ¬ TranscriptBad lifetime →
        SessionMoney boundary final.book ∧
          ∀ published ∈ publications, RecordedPublicationMoney boundary d (some check) trace published) := by
  obtain ⟨publications,trace,recorded⟩ := run.recorded host (.start _ rfl history)
  obtain ⟨charges,indexed,paid⟩ := recorded.sessionDebits closed later
  refine ⟨publications,trace,charges,recorded,indexed,paid,?_,?_⟩
  · intro rules modes
    obtain ⟨money,clean,_⟩ := recorded.deterministicSettlement base rules modes closed later
    exact ⟨money,clean⟩
  · intro _ rules included safe
    exact recorded.conditionalMoney base rules closed included safe

end Zcash.Runtime.NU8Capacity.Selection
