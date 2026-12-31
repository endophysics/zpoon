module

import Zcash.Runtime.NU8MonetaryCharges

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8MonetaryPublication
open Zcash.Chain.Historical.Monetary (Inventory)

/-- An accepted public result is read at its exact returned state, with
measurements from its own source rows. Availability of openings is not
inferred from a successful provider reply. -/
example {m p base notes initialWitness subsequent past historicalEdges atActivation choice c keys inputs s t out recent live}
    {check : Retained.Checker IO}
    (cut : Zcash.Chain.Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes initialWitness)
    (history : Prefix m p base notes initialWitness subsequent past historicalEdges atActivation)
    (activation : AtActivation past)
    (ran : Retained.switchM check c keys inputs s = .ok out t)
    (prior : RetainedOpenings m p past atActivation choice
      (Zcash.Chain.Historical.Monetary.cutAuthority notes initialWitness subsequent) c.active recent live)
    (rules : ∀ hit ∈ (LivePath.switch_trace ran).choose,
      ModernOpenRule m p past atActivation choice
        (Zcash.Chain.Historical.Monetary.cutAuthority notes initialWitness subsequent) hit.ready) :
    ∃ opened,
      assetValue out.published.active.state.view opened +
          (Zcash.Chain.Historical.Monetary.skippedValue historicalEdges + retainedSkipped out.published.active.records) =
        assetValue (embed base.state) (Inventory.initial notes) +
          scheduled (embed base.state) out.published.active.state.view +
          (Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus out.published.active.state.view.height -
            Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  obtain ⟨_,opened,⟨used⟩⟩ := (switched ran prior rules).1
  have accounting := used.accounting cut history activation
  exact ⟨opened,by simpa only [accounting.lossZero,Int.add_zero] using accounting.exactAssets⟩

/-- A selected branch and an eligible competitor get different statements,
each about its own typed entries and selected shielded opens. -/
example {m p v book key result s t} (boundary : Boundary m p)
    (rules : SelectionLaws boundary v)
    (current : SelectedSpine boundary book.current.session book.current.active)
    (competitors : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (ran : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    {other : Selection.Tip} (eligible : other ∈ Selection.eligible book) :
    (∃ winner : Selection.Tip, Selection.Matches result.book.current.active winner.path) ∧
      (∃ inventory, ImageAccounting boundary result.book.current.active.image inventory) ∧
      (∃ inventory, ImageAccounting boundary other.path.image inventory) := by
  obtain ⟨⟨winner,_,_,agreement⟩,published,retained⟩ :=
    selectedPublication rules current competitors ran success safe
  exact ⟨⟨winner,agreement⟩,published,retained _ eligible⟩

/-- Full-local authorization and strict audit expose the original installed
step without any probabilistic hypothesis. -/
example {p check m session handle q out} (owner : p.batch = some handle)
    {a : Zcash.Runtime.NU8BatchPublication.BatchReadback p session handle q out (some (check,.strict))}
    (ran : Zcash.Runtime.NU8BatchPublication.Reached a)
    (laws : Zcash.Runtime.NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    ReturnedSource (ActionLocal.meaning check p.localSapling m) out ∧ out.batch = [] :=
  strictActionSource owner ran laws prior

section Charged

open Zcash.Runtime.NU8BatchPublication

/-- A refused command keeps exactly the prior inventory, even though its
actual reached calls still debit the same owner's attempt budget. -/
example {d m root p past initial choice authority c xs u s t vs keys inputs out recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Lean.Json))
    (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
    (refused : out.failure ≠ none)
    (incumbent : RetainedOpenings m p past initial choice authority c.active recent live)
    (closed : Closed d path) (frames : VisitFrames (vs ++ switchVisits d log c keys inputs s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last)) :
    Nonempty (RetainedOpenings m p past initial choice authority out.published.active recent live) ∧
    ∃ cs, (d.lock.state u).Charges (d.lock.state t) cs := by
  obtain ⟨inventory,cs,_,charged,_⟩ := chargedRefusal prior log ran refused incumbent closed frames remaining
  exact ⟨inventory,cs,charged⟩

end Charged
