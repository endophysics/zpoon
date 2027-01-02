module

public import Zcash.Runtime.Historical.LocalSourceReadHistory
import Zcash.Validation.Historical.ReachableHistoryGeometry

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Network.Historical Zcash.Upgrades.Historical

private theorem inactive_previous {activation : Option Nat} {height : Nat}
    (inactive : sourceActiveAt activation (height + 1) = false) : sourceActiveAt activation height = false := by
  cases activation <;> simp only [sourceActiveAt, decide_eq_false_iff_not] at inactive ⊢
  omega

private theorem active_previous {activation : Option Nat} {height start : Nat}
    (atStart : activation = some start) (before : start ≠ height + 1)
    (active : sourceActiveAt activation (height + 1) = true) : sourceActiveAt activation height = true := by
  simp only [atStart, sourceActiveAt, decide_eq_true_eq] at active ⊢
  omega

private theorem latest_previous {rows : List (Era × Option Nat)} {height start : Nat} {era : Era}
    (latest : rows.foldr (fun entry older => if sourceActiveAt entry.2 (height + 1) then entry.1 else older)
      .sprout = era)
    (known : ∀ row ∈ rows, row.1 = era → row.2 = some start)
    (notGenesis : era ≠ .sprout) (notReset : start ≠ height + 1) :
    rows.foldr (fun entry older => if sourceActiveAt entry.2 height then entry.1 else older) .sprout = era := by
  induction rows with
  | nil => exact False.elim (notGenesis latest.symm)
  | cons row rest ih =>
    simp only [List.foldr_cons] at latest ⊢
    cases on : sourceActiveAt row.2 (height + 1)
    · simp only [on, Bool.false_eq_true, ↓reduceIte] at latest
      simp only [inactive_previous on, Bool.false_eq_true, ↓reduceIte]
      exact ih latest (fun entry mem => known entry (List.mem_cons_of_mem _ mem))
    · have found : row.1 = era := by simpa only [on, ↓reduceIte] using latest
      simp only [active_previous (known row (List.mem_cons_self ..) found) notReset on, ↓reduceIte, found]

private theorem era_previous {consensus : Consensus} {height start : Nat} {era : Era}
    (selected : sourceEraAt consensus (height + 1) = some era)
    (activation : historyActivation consensus.activations era = some start)
    (notGenesis : era ≠ .sprout) (notReset : start ≠ height + 1) :
    sourceEraAt consensus height = some era := by
  cases valid : validActivations consensus.activations
  · simp [sourceEraAt, valid] at selected
  cases nu8 : sourceActiveAt consensus.activations.nu8 (height + 1)
  · cases nu7 : sourceActiveAt consensus.activations.nu7 (height + 1)
    · simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nu8, nu7,
        Option.some.injEq] at selected
      simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        inactive_previous nu8, inactive_previous nu7, Option.some.injEq]
      exact latest_previous selected (by
        intro ⟨entry, first⟩ member same
        dsimp only at same
        subst entry
        cases era <;> simp only [historyActivation, reduceCtorEq] at activation
        all_goals simp at member
        all_goals rw [member]
        all_goals exact activation) notGenesis notReset
    · cases params : consensus.nu7 with
      | none =>
        have same : era = .unsupportedNu7 := by simpa [sourceEraAt, valid, nu8, nu7, params] using selected.symm
        subst era
        simp [historyActivation] at activation
      | some p =>
        cases allowed : validNu7Parameters consensus
        · simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            nu8, nu7, params, allowed, reduceCtorEq] at selected
        · have same : era = .nu7 := by
            simpa only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              nu8, nu7, params, allowed, Option.some.injEq] using selected.symm
          subst era
          have previous := active_previous (show consensus.activations.nu7 = some start from activation) notReset nu7
          simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            inactive_previous nu8, previous, params, allowed]
  · simp [sourceEraAt, valid, nu8] at selected

/-- At the next height, a non-reset epoch starts in the past and must have been
selected by the same source policy at the predecessor. No checked plan or
next-cache capacity is needed for this implication. -/
theorem sourceWindowAt_previous {consensus : Consensus} {height : Nat} {w : Window}
    (selected : sourceWindowAt consensus (height + 1) = some w) (notReset : w.start ≠ height + 1) :
    sourceWindowAt consensus height = some w := by
  cases era : sourceEraAt consensus (height + 1) with
  | none => simp [sourceWindowAt, era] at selected
  | some name =>
    have chosen : window consensus.activations (height + 1) name = some w := by
      simpa only [sourceWindowAt, era, Option.bind_some] using selected
    obtain ⟨format, activation, _, positive, last⟩ := window_some chosen
    have previous := era_previous era activation (by rintro rfl; cases format) notReset
    have old : w.start ≤ height := by omega
    simpa [sourceWindowAt, previous, window, format, activation, positive, old, last] using chosen

end Zcash.Validation.Historical.CheckedHistory

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256 (hash)
open Zcash.Chain.Historical.Branch (Input)
open Zcash.Types (maxBlockBytes)

/-- Derive the entire geometry from an interpreted retained cache and the
original transaction-count limits. The submitted block's contribution is
bounded by original preparation, not by whether its history append succeeds. -/
theorem historyGeometry_of_chronology {parent : State} {input : Input} {blocks : List AcceptedOccurrence}
    (prior : HistoryOf hash blocks parent)
    (limits : ∀ occurrence ∈ blocks, occurrence.block.transactions.length ≤ maxBlockBytes) :
    HistoryGeometry parent input blocks := by
  have cache : ∀ w, sourceWindowAt parent.profile.consensus parent.height = some w →
      ∃ stored leaves, parent.history = some stored ∧
        EpochLeaves w.epoch.format (blocks.drop (w.start - 1)) leaves ∧
        InterpretedCache hash w parent.height leaves stored := by
    intro w atParent
    have interpreted := prior.2.2
    rwa [atParent] at interpreted
  constructor
  · intro w leaves frontier atParent segment tree
    obtain ⟨_, retainedLeaves, _, oldSegment, interpreted⟩ := cache w atParent
    have size := historyCacheLeafBound interpreted
    rw [oldSegment.length_eq, ← segment.length_eq] at size
    exact segment.retainedBagFits (fun o mem => limits o (List.mem_of_mem_drop mem)) (Nat.le_of_lt size) tree
  · intro scope roots w leaves base leaf original atNext segment tree sourceLeaf
    have candidateLimit : scope.prepared.block.transactions.length ≤ maxBlockBytes := by
      rw [original.binding.2.1]
      exact original.admission.shape.2.2.1
    by_cases first : w.start = parent.height + 1
    · simp only [first, ↓reduceIte] at segment
      subst leaves
      exact EpochLeaves.nil.nextFits (by simp) (by decide) tree sourceLeaf candidateLimit
    · simp only [first, ↓reduceIte] at segment
      obtain ⟨_, retainedLeaves, _, oldSegment, interpreted⟩ := cache w (sourceWindowAt_previous atNext first)
      have size := historyCacheLeafBound interpreted
      rw [oldSegment.length_eq, ← segment.length_eq] at size
      exact segment.nextFits (fun o mem => limits o (List.mem_of_mem_drop mem)) size tree sourceLeaf candidateLimit

end Zcash.Runtime.Historical.BranchProbe.LocalSource
