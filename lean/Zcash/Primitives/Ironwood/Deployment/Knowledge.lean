import Ironwood.Snark.Capstones.Action
import Zcash.Primitives.Ironwood.Deployment

namespace Zcash.Primitives.Ironwood.Deployment

open Zcash Zcash.Snark Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Circuits.Action (actionCircuit actionCircuit_privateWitness_eq actionCircuit_spec_iff
  ActionSpec PrivateWitness)
open ComputedAdaptiveActionStatementFSFamily

variable {b : Input} {h : Supported b} {p : Primitives} {f : Family b}

abbrev pairBound (f : Family b) := Capstone.adaptiveStatement_pairCount_lt b.actions.length f
abbrev output (f : Family b) := f.runOutput (basis b) f.halo2Coins
abbrev outcome (f : Family b) := f.adaptiveStatementKnowledgeOutcome (pairBound f) (basis b) f.halo2Coins
abbrev Witness (f : Family b) := ActionTerminal.ActionBundleWitness (output f).inputs

def privateAt (w : Witness f) (j : Fin b.actions.length) : PrivateWitness :=
  cast actionCircuit_privateWitness_eq (w j).w

theorem specification (linked : Matches h f) (w : Witness f) (j : Fin b.actions.length) :
    ActionSpec (statements h j) (privateAt w j) := by
  have input := congrFun linked.inputs j
  rw [← input]
  apply (actionCircuit_spec_iff _ _).mpr
  simpa only [privateAt, eqRec_eq_cast, cast_cast, cast_eq] using! (w j).satisfied

/-- The same returned private witness, not a second choice for each index.
Equal public rows still have distinct `Fin` indices. -/
structure Extracted (b : Input) (f : Family b) (p : Primitives) (ws : List AuxiliaryInputs) : Prop where
  ordered : OrderedActions (ActionRelation group p .postNu63) b.actions ws
  returned : ∃ w : Witness f, outcome f = some (.inl w) ∧
    ∀ j : Fin b.actions.length, ∃ valid go ak po gn pn,
      ws[j.val]? = some (auxiliary (privateAt w j) valid go ak po gn pn)

/-- Keep the concrete right-hand output when present, as well as the
upstream reduction's classification of the failed witness projection. -/
structure Failure (f : Family b) : Prop where
  returned : (∃ relation, outcome f = some (.inr relation)) ∨ outcome f = none
  event : (basis b, f.halo2Coins) ∈ f.adaptiveStatementKnowledgeFailureEvent (pairBound f)
  causes : (basis b, f.halo2Coins) ∈ f.relationEvent (pairBound f) ∪ f.statisticalSurfaceEvent

structure Exclusions (f : Family b) : Prop where
  relation : (basis b, f.halo2Coins) ∉ f.relationEvent (pairBound f)
  zero : (basis b, f.halo2Coins) ∉ f.zeroEvent
  ipa : (basis b, f.halo2Coins) ∉ f.ipaEvent
  root : (basis b, f.halo2Coins) ∉ f.rootEvent
  semantic : (basis b, f.halo2Coins) ∉ f.semanticEvent

private theorem failed (linked : Matches h f) (ok : b.Accepted postNu63)
    (rest : (∃ relation, outcome f = some (.inr relation)) ∨ outcome f = none) : Failure f := by
  have none : f.adaptiveStatementKnowledgeExtractor (pairBound f) (basis b) f.halo2Coins = Option.none := by
    apply (f.adaptiveStatementKnowledgeExtractor_eq_none_iff _ _ _).mpr
    intro w e
    change outcome f = some (.inl w) at e
    rcases rest with ⟨r, hr⟩ | hn
    · rw [hr] at e
      cases Option.some.inj e
    · rw [hn] at e
      cases e
  have event : (basis b, f.halo2Coins) ∈ f.adaptiveStatementKnowledgeFailureEvent (pairBound f) :=
    ⟨linked.accepts ok, none⟩
  exact ⟨rest, event, f.adaptiveStatementKnowledgeFailureEvent_subset (pairBound f) event⟩

/-- Pointwise result, not a probability assertion about a recorded execution. -/
theorem Matches.alternatives (linked : Matches h f) (ok : b.Accepted postNu63)
    (agree : Compatible p) : (∃ ws, Extracted b f p ws) ∨ Failure f := by
  cases e : outcome f with
  | none => exact Or.inr (failed linked ok (Or.inr e))
  | some result =>
    cases result with
    | inr r => exact Or.inr (failed linked ok (Or.inl ⟨r, e⟩))
    | inl w =>
      obtain ⟨ws, ordered, atEach⟩ := inventory agree h.domain (privateAt w) (specification linked w)
      exact Or.inl ⟨ws, ordered, w, e, atEach⟩

/-- Only under all five exclusions may the existing accounting consumer
use the witness branch without carrying an alternative. -/
theorem Matches.extract (linked : Matches h f) (ok : b.Accepted postNu63)
    (agree : Compatible p) (events : Exclusions f) : ∃ ws, Extracted b f p ws := by
  rcases linked.alternatives ok agree with yes | no
  · exact yes
  have some : (f.adaptiveStatementKnowledgeExtractor (pairBound f) (basis b) f.halo2Coins).isSome := by
    refine f.adaptiveStatementKnowledgeExtractor_isSome_of_no_events (pairBound f)
      (basis b) f.halo2Coins (linked.accepts ok) events.relation events.zero ?_ ?_ ?_
    · with_reducible exact events.ipa
    · with_reducible exact events.root
    · with_reducible exact events.semantic
  have none : f.adaptiveStatementKnowledgeExtractor (pairBound f) (basis b) f.halo2Coins = Option.none :=
    no.event.2
  exact (Option.isSome_iff_ne_none.mp some none).elim

end Zcash.Primitives.Ironwood.Deployment
