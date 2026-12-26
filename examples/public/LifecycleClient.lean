module

import Zcash.Chain.Historical.Lifecycle
meta import Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical
open Lifecycle Zcash.Pools.Orchard.Statement ActionAuthorization

/-- Inspect an actual successful controller call. The private assignment and
finite exclusions are supplied only after selecting the original plan. -/
theorem inspectSpend {h : Branch.Interpreters} {m : Model} {c : Branch.Controller}
    {candidate : Branch.Candidate} {ok : Branch.Checked c candidate} {pool : Pool} {native}
    {check : Branch.Checker Id} (sound : Branch.Refines h check)
    (history : Branch.Certified h c.active) (passed : check c candidate = .ok ok)
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (s : Site (Step c.active (c.generation + 1) candidate.source ok.result) pool)
    (meaning : Meanings h m s native) (laws : GroupLaws m.group)
    (bridge : CompressionAgreement h.sinsemilla m.primitives) :
    ∃ call, Authorized h m s call ∧ ∀ a : Assignment, Returned m call (s.rows a) →
      ∃ w, (s.rows a)[s.index]? = some w ∧
        Witness.Absent pool (Branch.occurrences c.active) 0 (Branch.occurrences c.active).length s.action.nullifier ∧
        Insertion c.active ok.result pool s.txIndex s.index s.action.nullifier ∧
        Installed (Step c.active (c.generation + 1) candidate.source ok.result) pool s.txIndex (totalNet (s.rows a)) ∧
        (w.oldValue ≠ 0 → ∃ k, ParentCut h c.active pool s.bundle.anchor k ∧
          ((∃ creator, Earlier h c.active pool k w creator ∧
            (ShieldedHistory.events pool ((Branch.occurrences c.active).take k))[w.path.position.toNat]? =
              some creator.site.event) ∨ OriginFailure h m.primitives c.active pool k w)) := by
  obtain ⟨_, call, auth, run⟩ := Lifecycle.checked sound history passed initial s meaning
  refine ⟨call, auth, ?_⟩
  intro a returned
  obtain ⟨w, life⟩ := run a laws returned
  refine ⟨w, life.accounted.atRow, life.facts.parentFresh, life.facts.insertion, life.accounted.installed, ?_⟩
  intro positive
  obtain ⟨k, cut, outcome⟩ := life.origin bridge positive
  exact ⟨k, cut, outcome.imp_left fun ⟨creator, earlier⟩ => ⟨creator, earlier, earlier.located⟩⟩

-- Executable projection model only. An interval beginning at the creation
-- cut misses the earlier key. The other pool has a separate inventory.
public def main : IO Unit := do
  let tx : Transaction := ⟨0, 6, true, 0, 0, 0, 0, [], [], by decide, [], 0, [], [], none, none,
    some ⟨false, true, 0, 0, [⟨11, 4⟩, ⟨12, 4⟩], 0, false⟩, none⟩
  let first : CheckedHistory.AcceptedOccurrence := ⟨⟨#[11]⟩, ⟨0, 0, 0, 4, 0, 0, 0, 0, 0, [tx]⟩, 1, ⟨0, 0, 0⟩⟩
  let quiet := { first with raw := ⟨#[12]⟩, block := { first.block with transactions := [] }, height := 2 }
  let xs := [first, quiet]
  let .absent _ := Witness.query .orchard xs 1 2 12 | throw (IO.userError "later interval")
  let .present hit := Witness.query .orchard xs 0 2 12 | throw (IO.userError "missing earlier insertion")
  let .absent _ := Witness.query .ironwood xs 0 2 12 | throw (IO.userError "foreign key")
  unless hit.event.actionIndex == 1 && hit.occurrence.raw == first.raw &&
      (Witness.precedingCandidate .orchard 1 first.block 0 1).map (·.action.nullifier) == [11] do
    throw (IO.userError "wrong Action or candidate prefix")
  IO.println "ok: full parent, same-transaction predecessor and distinct pool"
