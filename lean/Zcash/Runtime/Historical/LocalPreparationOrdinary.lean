module

public import Zcash.Runtime.Historical.LocalPreparationTransaction
public import Zcash.Runtime.Historical.LocalPreparationOrdinaryContext
import Zcash.Validation.Historical.StateInvariant

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical

/-- A transaction-local failure is not a failure against accumulated state.
In particular transaction-local uniqueness failures and pool insertion
conflicts remain distinct even though both use `.duplicateNullifier`. -/
inductive OrdinaryStepFault (state : State) (selected : Policy) (height time : Nat)
    (fold : Fold) (tx : Transaction) : RejectReason → Prop where
  | transaction {reason} : TransactionFault state.profile.consensus selected height time tx reason →
      OrdinaryStepFault state selected height time fold tx reason
  | contextual {reason} : transactionChecks state.profile.consensus selected height time tx = .ok () →
      OrdinaryContextFault state height fold tx reason → OrdinaryStepFault state selected height time fold tx reason

/-- `earlier.length` is the failed transaction's ordinary ordinal (add one
for the whole block's ordinal). The transaction list is split at the actual
failed step, with the exact fold reached by its successful prefix. -/
inductive OrdinaryFault (state : State) (selected : Policy) (height time : Nat) (fold : Fold)
    (txs : List Transaction) : RejectReason → Prop where
  | atOccurrence {reason} (earlier : List Transaction) (tx : Transaction) (suffix : List Transaction) (reached : Fold) :
      txs = earlier ++ tx :: suffix →
      applyOrdinaries state selected height time fold earlier = .ok reached →
      OrdinaryStepFault state selected height time reached tx reason → OrdinaryFault state selected height time fold txs reason

private theorem ordinaryStepFault {state selected height time fold tx reason}
    (failed : applyOrdinary state selected height time fold tx = .error reason) :
    OrdinaryStepFault state selected height time fold tx reason := by
  cases checked : transactionChecks state.profile.consensus selected height time tx with
  | error bad =>
    have eq : bad = reason := by simpa [applyOrdinary, checked, bind, Except.bind] using failed
    subst reason
    exact .transaction (transactionFault checked)
  | ok checkedUnit =>
    cases checkedUnit
    exact .contextual checked (ordinaryContextFault checked failed)

theorem ordinaryFault {state selected height time fold txs reason}
    (failed : applyOrdinaries state selected height time fold txs = .error reason) :
    OrdinaryFault state selected height time fold txs reason := by
  induction txs generalizing fold with
  | nil => cases failed
  | cons tx rest ih =>
    cases attempted : applyOrdinary state selected height time fold tx with
    | error bad =>
      have eq : bad = reason := by simpa [applyOrdinaries, attempted, bind, Except.bind] using failed
      subst reason
      exact .atOccurrence [] tx rest fold rfl rfl (ordinaryStepFault attempted)
    | ok next =>
      have later : applyOrdinaries state selected height time next rest = .error reason := by
        simpa [applyOrdinaries, attempted, bind, Except.bind] using failed
      obtain ⟨earlier, subject, suffix, reached, rfl, passed, step⟩ := ih later
      exact .atOccurrence (tx :: earlier) subject suffix reached rfl
        (by simpa [applyOrdinaries, attempted, bind, Except.bind] using passed) step

/-- With the starting fold invariant and exact era policy, the retained
successful prefix also has the independent ordered source interpretation. -/
theorem OrdinaryFault.sourceOccurrence {state era height time fold txs reason}
    (fault : OrdinaryFault state (policy state.profile.consensus height era) height time fold txs reason)
    (initial : FoldInvariant state.profile height fold) :
    ∃ earlier tx suffix reached, txs = earlier ++ tx :: suffix ∧
      SourceOrdinaries state height fold earlier reached ∧ FoldInvariant state.profile height reached ∧
      OrdinaryStepFault state (policy state.profile.consensus height era) height time reached tx reason := by
  obtain ⟨earlier, tx, suffix, reached, split, passed, step⟩ := fault
  obtain ⟨source, invariant⟩ := applyOrdinaries_success_source_and_invariant _ _ _ _ _ _ _ initial passed
  exact ⟨earlier, tx, suffix, reached, split, source, invariant, step⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
