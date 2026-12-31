module

import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8LocalActionSelected
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8CommandTrace
public import Zcash.Runtime.Historical.LocalActionIO

public section

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.NU8BatchPublication
open Zcash.Runtime.Historical
open Zcash.Chain.Historical.Branch (Checked)

/-- The production selector with no Action-local override. Provider options
choose the entered worker arm; this invocation does not require an owner. -/
abbrev nativeSelectionValidators (i : Invocation) (providers : NU8Acceptance.Providers) (book : Selection.Book) :=
  selectedValidators i.old providers i.log i.memo book i.budget

/-- The production selector with the configured joint-local Action checker. -/
abbrev jointSelectionValidators (i : Invocation) (providers : NU8Acceptance.Providers)
    (check : NU8Acceptance.ActionCheck) (book : Selection.Book) :=
  NU8LocalAction.validators i.old providers check i.memo i.log (book.current.generation + i.budget)

theorem nativeSelectionValidators_authorized (i : Invocation) (providers : NU8Acceptance.Providers)
    (book : Selection.Book) :
    nativeSelectionValidators i providers book =
      NU8Selection.authorizedValidators i.old providers none i.log id (fun _ => none) i.memo
        (book.current.generation + i.budget) := by rfl

theorem jointSelectionValidators_authorized (i : Invocation) (providers : NU8Acceptance.Providers)
    (check : NU8Acceptance.ActionCheck) (book : Selection.Book) :
    jointSelectionValidators i providers check book =
      NU8Selection.authorizedValidators i.old providers (some check) i.log id (fun _ => none) i.memo
        (book.current.generation + i.budget) := by rfl

/-- The selected native historical callback differs from the production
comparison only in its modern arm. Recover the actual historical setup. -/
theorem nativeHistoricalEntered {providers : NU8Acceptance.Providers} {i : Invocation} {book : Selection.Book}
    {session c x} {ok : Checked c x}
    (seen : Returned ((nativeSelectionValidators i providers book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo providers.localPedersen action sapling) false none c x) (.ok ok) :=
  NU8PedersenHistorical.selectedAttempt (old := i.old) (p := providers) (memo := i.memo)
    (traces := i.log) (book := book) (budget := i.budget) seen

/-- The joint worker's historical attempt uses precisely its configured
Action checker, local keys, and tree realization. -/
theorem jointHistoricalEntered {providers : NU8Acceptance.Providers} {check : NU8Acceptance.ActionCheck}
    {i : Invocation} {book : Selection.Book} {session c x} {ok : Checked c x}
    (seen : Returned ((jointSelectionValidators i providers check book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo providers.localPedersen action sapling) false
      (some ⟨.fullLocal,check⟩) c x) (.ok ok) :=
  NU8LocalAction.historical_returned (old := i.old) (p := providers) (memo := i.memo)
    (traces := i.log) (limit := book.current.generation + i.budget) seen

theorem nativeModernEntered {providers : NU8Acceptance.Providers} {i : Invocation} {book : Selection.Book}
    {session q out} (seen : Returned ((nativeSelectionValidators i providers book).modern session q) (.ok out)) :
    Returned (selectedAttempt providers session i.log q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := seen
  obtain ⟨u,worker⟩ := selected_modern (old := i.old) (memo := i.memo) (book := book) (budget := i.budget) ran
  exact ⟨s,u,worker⟩

theorem jointModernEntered {providers : NU8Acceptance.Providers} {check : NU8Acceptance.ActionCheck}
    {i : Invocation} {book : Selection.Book} {session q out}
    (seen : Returned ((jointSelectionValidators i providers check book).modern session q) (.ok out)) :
    Returned (NU8LocalAction.selectedActionAttempt providers check session i.log q) (.ok out) :=
  NU8LocalAction.modern_returned (old := i.old) (p := providers) (memo := i.memo)
    (traces := i.log) (limit := book.current.generation + i.budget) seen

end Zcash.Runtime.NU8MonetaryPublication
