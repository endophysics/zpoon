module

import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8LocalActionSelected
public import Zcash.Runtime.NU8CommandTrace
public import Zcash.Runtime.Historical.LocalActionIO

public section

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.NU8BatchPublication
open Zcash.Runtime.Historical
open Zcash.Chain.Historical.Branch (Checked)

/-- The selected native historical callback differs from the production
comparison only in its modern arm. Recover the actual historical setup. -/
theorem nativeHistoricalEntered {d : Deployment} {i : Invocation} {book : Selection.Book} {session c x}
    {ok : Checked c x}
    (seen : Returned ((i.validators d book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := d.providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo d.providers.localPedersen action sapling) false none c x) (.ok ok) :=
  NU8PedersenHistorical.selectedAttempt (old := i.old) (p := d.providers) (memo := i.memo)
    (traces := i.log) (book := book) (budget := i.budget) seen

/-- The joint worker's historical attempt uses precisely its configured
Action checker, local keys, and tree realization. -/
theorem jointHistoricalEntered {d : Deployment} {check : NU8Acceptance.ActionCheck} {i : Invocation}
    {book : Selection.Book} {session c x} {ok : Checked c x}
    (seen : Returned ((i.actionValidators d check book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := d.providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo d.providers.localPedersen action sapling) false
      (some ⟨.fullLocal,check⟩) c x) (.ok ok) :=
  NU8LocalAction.historical_returned (old := i.old) (p := d.providers) (memo := i.memo)
    (traces := i.log) (limit := book.current.generation + i.budget) seen

end Zcash.Runtime.NU8MonetaryPublication
