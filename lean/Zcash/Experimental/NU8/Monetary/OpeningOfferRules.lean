module

public import Zcash.Experimental.NU8.Monetary.OpeningOffer
public import Zcash.Experimental.NU8.Monetary.Publication

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory Occurrence InitialWitness)
open Acceptance (Ready Scope)
open Parallel.SpendBatch (TranscriptBad)

/-- Conditions for the particular offer supplied by the worker readback.
They supply only operation-indexed extraction, a binding pair and creator
agreement, never a transition to be chosen or an inventory equation. -/
def AcceptedOpeningLaws (m : Acceptance.Meaning) (p : Zcash.Pools.Orchard.Statement.Primitives)
    (past : Branch.Path) (initial : Inventory) (choice : OpeningChoices p) (authority : Occurrence → InitialWitness)
    {q : Scope} (ready : Ready q)
    (read : Acceptance.Fidelity m q.before → (¬ TranscriptBad ready.batch) → ReachedSource m ready) : Prop :=
  ∀ {historic recent live}
    (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before live)
    (safe : ¬ TranscriptBad ready.batch),
    let reached := read prior.facts.fidelity safe
    OfferOpenings choice reached.step ∧
      PositiveLinks m past recent choice authority (historic := historic) reached.occurrence

theorem ModernOpenRule.ofReached {m p past initial choice authority q} {ready : Ready q}
    (read : Acceptance.Fidelity m q.before → (¬ TranscriptBad ready.batch) → ReachedSource m ready)
    (safe : ¬ TranscriptBad ready.batch)
    (laws : AcceptedOpeningLaws m p past initial choice authority ready read) :
    ModernOpenRule m p past initial choice authority ready := by
  constructor
  intro historic recent live prior
  let reached := read prior.facts.fidelity safe
  obtain ⟨openings,links⟩ := laws prior safe
  exact ⟨_,_,_,_,_,_,_,reached.step,reached.skipped,openings.readback,links⟩

end Zcash.Experimental.NU8.Monetary
