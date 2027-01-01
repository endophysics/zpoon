module

public import Zcash.Chain.Historical.PublicReserve
public import Zcash.Validation.Historical.MixedBlockValidationSpec

@[expose] public section

namespace Zcash.Chain.Historical

open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical

/-- The selected deferred coordinate guard tests the final net balance, not
an intermediate predecessor debit. This states only the deferred guard, not
the other coinbase, receipt, or installed pool-vector checks. -/
theorem deferredNetGuard_agreement (consensus : Consensus) (reserve payout contribution : Int) :
    (SourceMoney consensus (reserve + (contribution - payout)) ↔
      payout ≤ reserve ∧ SourceMoney consensus ((reserve - payout) + contribution)) ↔
    (payout ≤ reserve ∨ ¬ SourceMoney consensus (reserve + (contribution - payout))) := by
  have equal : (reserve - payout) + contribution = reserve + (contribution - payout) := by omega
  rw [equal]
  constructor
  · intro agrees
    by_cases ok : SourceMoney consensus (reserve + (contribution - payout))
    · exact Or.inl (agrees.mp ok).1
    · exact Or.inr ok
  · intro agrees
    constructor
    · intro ok
      exact ⟨agrees.resolve_right (fun no => no ok), ok⟩
    · exact And.right

/-- The actual installed value is the checked signed net delta from the
candidate's accounting, for any supplied parent. No ancestry or `D ≥ L`
is inferred from this result. The deferred range check is unconditional;
installed-vector checks retain their own deployment scope. -/
structure InstalledDeferred (before : State) (prepared : Prepared) (after : State) : Prop where
  sameProfile : after.profile = before.profile
  subsidy : prepared.totalSubsidy =
    sourceTotalBlockSubsidy before.profile.consensus (before.height + 1) before.nsmValueBalance
  net : after.deferredValueBalance = before.deferredValueBalance +
    (sourceDeferredContribution before.profile.consensus (before.height + 1) prepared.totalSubsidy -
      sourceDeferredDisbursement before.profile.consensus (before.height + 1))
  money : SourceMoney before.profile.consensus after.deferredValueBalance
  pools : SourceInstalledPoolAmounts prepared

private theorem installedDeferred_of_rules {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {completion : Completion} {after : State}
    (binding : PreparationBinding before block prepared)
    (admission : SourceBlockAdmission before block receivedAt prepared.era prepared.feeTotal
      prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance)
    (rules : SourceCompletionRules prepared completion after) :
    InstalledDeferred before prepared after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _, _, money, pools, _⟩ := rules
  obtain ⟨profile, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferred, _⟩ := effects
  have net : after.deferredValueBalance = before.deferredValueBalance + prepared.deferredNetChange := by
    simpa only [binding.1] using deferred
  exact ⟨by simpa only [binding.1] using profile, admission.totalSubsidy_eq,
    by rw [net, admission.deferredNetChange_eq, sourceDeferredNetChange],
    by simpa only [binding.1, ← net] using money, pools⟩

/-- Ordinary completion and the local-mode finisher both use `acceptPrepared`.
This corollary binds its result to a successful contextual preparation. -/
theorem acceptPrepared_installedDeferred {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {completion : Completion} {after : State}
    (ready : prepareBlock before block receivedAt = .ok prepared)
    (accepted : acceptPrepared prepared completion = .ok after) :
    InstalledDeferred before prepared after :=
  installedDeferred_of_rules (prepareBlock_success_binding _ _ _ _ ready)
    (prepareBlock_success_admission _ _ _ _ ready) (acceptPrepared_success_completion_rules _ _ _ accepted)

/-- The public reserve antecedents apply to the real parent and its fixed
schedule, not to an arbitrary configured snapshot with the same height. On
that domain the intermediate balance is zero, the installed value is the
same as debit-first, and the original ZIP debit predicate holds. -/
structure PublicNu61Installed (before : State) (prepared : Prepared) (after : State) : Prop where
  installed : InstalledDeferred before prepared after
  preDebit : SourceDeferredPreDebit prepared
  reserve_eq_payout : before.deferredValueBalance =
    sourceDeferredDisbursement before.profile.consensus (before.height + 1)
  debitFirst : after.deferredValueBalance =
    (before.deferredValueBalance - sourceDeferredDisbursement before.profile.consensus (before.height + 1)) +
      sourceDeferredContribution before.profile.consensus (before.height + 1) prepared.totalSubsidy

theorem SourceAcceptedHistory.publicNu61Installed {before : State} {prepared : Prepared} {after : State}
    (primitives : HistoricalPrimitives) (network : Zcash.Network.Network)
    (schedule : PublicNu61ReserveSchedule network before.profile.consensus)
    (history : SourceAcceptedHistory primitives before)
    (predecessor : before.height + 1 = publicNu61Activation network)
    (parent : prepared.before = before) (installed : InstalledDeferred before prepared after) :
    PublicNu61Installed before prepared after := by
  have reserve : before.deferredValueBalance =
      sourceDeferredDisbursement before.profile.consensus (before.height + 1) := by
    rw [predecessor, publicNu61Payout schedule]
    exact SourceAcceptedHistory.publicNu61PredecessorReserve primitives before network schedule history predecessor
  have maxNonnegative : 0 ≤ before.profile.consensus.subsidy.maxMoney :=
    Int.le_trans installed.money.1 installed.money.2
  refine ⟨installed, ⟨0, ?_, ?_⟩, reserve, ?_⟩
  · simpa only [SourceMoney, parent] using And.intro (Int.le_refl 0) maxNonnegative
  · simpa only [parent, Int.add_zero] using reserve
  · rw [installed.net]
    omega

/-- Installation at the original-byte mixed caller. The completion rules
are the actual finisher's output: the selected receipt mode cannot supply an
independent monetary result or change the public schedule during installation. -/
theorem mixed_installedDeferred {sha blake before cursor receivedAt} {result : MixedBlockValidation.Accepted}
    (ready : MixedBlockValidation.PreparedSource sha blake before cursor receivedAt result.checked.scope)
    (completed : SourceCompletionRules result.prepared result.completion result.after) :
    InstalledDeferred before result.prepared result.after :=
  installedDeferred_of_rules ready.binding ready.admission completed

/-- Public agreement at the same mixed checked-and-installed endpoint used
for sequential and retained replacement, including local receipt modes.
Use `SourceWith`'s preparation and completion projections at a retained edge;
the interpreted public prefix must be established for that edge's own parent. -/
theorem mixed_publicNu61Installed {sha blake before cursor receivedAt} {result : MixedBlockValidation.Accepted}
    (ready : MixedBlockValidation.PreparedSource sha blake before cursor receivedAt result.checked.scope)
    (completed : SourceCompletionRules result.prepared result.completion result.after)
    (primitives : HistoricalPrimitives) (network : Zcash.Network.Network)
    (schedule : PublicNu61ReserveSchedule network before.profile.consensus)
    (history : InterpretedExecutionHistory primitives before)
    (predecessor : before.height + 1 = publicNu61Activation network) :
    PublicNu61Installed before result.prepared result.after :=
  SourceAcceptedHistory.publicNu61Installed primitives network schedule
    (interpretedExecutionHistory_sound primitives before history).2.1 predecessor ready.binding.1
    (mixed_installedDeferred ready completed)

end Zcash.Chain.Historical
