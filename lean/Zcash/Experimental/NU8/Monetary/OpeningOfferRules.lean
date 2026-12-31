module

public import Zcash.Experimental.NU8.Monetary.OpeningOffer
public import Zcash.Experimental.NU8.Monetary.Publication

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical.Monetary (OpeningLookup)
open Acceptance
open Acceptance.LivePath (CheckReturn)
open Parallel.SpendBatch (TranscriptBad)

/-- Conditions for the particular offer supplied by the worker readback.
They supply only operation-indexed extraction, a binding pair and creator
agreement, never a transition to be chosen or an inventory equation. -/
def AcceptedOpeningLaws {m p past initial authority recent live} {choice : OpeningChoices p}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} {q : Scope}
    (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before live)
    (ready : Ready q)
    (read : Acceptance.Fidelity m q.before → (¬ TranscriptBad ready.batch) → ReachedSource m ready) : Prop :=
  ∀ (safe : ¬ TranscriptBad ready.batch),
    let reached := read prior.facts.fidelity safe
    OfferOpenings choice reached.step ∧ PositiveLinks reached.occurrence prior

theorem OpenedReturn.ofReached {m p past initial authority recent live} {choice : OpeningChoices p}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} {q : Scope} {ready : Ready q}
    (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before live)
    (read : Acceptance.Fidelity m q.before → (¬ TranscriptBad ready.batch) → ReachedSource m ready)
    (safe : ¬ TranscriptBad ready.batch)
    (laws : AcceptedOpeningLaws prior ready read) :
    OpenedReturn prior ready := by
  let reached := read prior.facts.fidelity safe
  obtain ⟨openings,links⟩ := laws safe
  exact ⟨_,_,_,_,_,_,_,reached.step,reached.skipped,openings.readback,links⟩

/-- The selected checker is read only at reached returns of this command,
with the incumbent's historical lookup fixed across the actual rewind. -/
def AcceptedCommandOpenings {m p past initial authority recent live} {choice : OpeningChoices p}
    {c : Retained.Controller}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} {check : Retained.Checker IO}
    (_prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (keys : List Retained.Handle) (calls : List (CheckReturn check))
    (read : ∀ {q} {out : Ready q}, Returned (check q) (.ok out) →
      Acceptance.Fidelity m q.before → (¬ TranscriptBad out.batch) → ReachedSource m out) : Prop :=
  OpeningAt (choice := choice) (historic := historic) (authority := authority) (past := past) (initial := initial)
    (CommandSite c keys calls) (fun parent out returned => AcceptedOpeningLaws parent.selected out (read returned))

end Zcash.Experimental.NU8.Monetary
