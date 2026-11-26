import Zcash.Accounting.Historical.PublicReserve
import Zcash.Chain.Historical.LedgerProofs

namespace Zcash.Chain.Historical

open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical

private theorem scheduledTotal_next (amountAt : Nat → Int) (height : Nat) :
    scheduledTotal amountAt (height + 1) = scheduledTotal amountAt height + amountAt (height + 1) := by
  simp [scheduledTotal, List.range_succ, List.map_append, List.sum_append]

private theorem scheduledTotal_congr (left right : Nat → Int) (height : Nat)
    (equal : ∀ h, 0 < h → h ≤ height → left h = right h) :
    scheduledTotal left height = scheduledTotal right height := by
  induction height with
  | zero => rfl
  | succ height ih =>
      rw [scheduledTotal_next, scheduledTotal_next,
        ih (fun h positive bound => equal h positive (by omega)), equal (height + 1) (by omega) (by omega)]

private def windowAmount (start stop : Nat) (share : Int) (height : Nat) : Int :=
  if start ≤ height ∧ height < stop then share else 0

private theorem scheduledTotal_window (start stop : Nat) (share : Int) (height : Nat)
    (positive : 0 < start) (ordered : start ≤ stop) :
    scheduledTotal (windowAmount start stop share) height = (↑(min (height + 1) stop - start) : Int) * share := by
  induction height with
  | zero =>
      have empty : min 1 stop - start = 0 := by omega
      simp [scheduledTotal, empty]
  | succ height ih =>
      rw [scheduledTotal_next, ih]
      by_cases inside : start ≤ height + 1 ∧ height + 1 < stop
      · have grows : min (height + 1 + 1) stop - start = min (height + 1) stop - start + 1 := by omega
        simp [windowAmount, inside, grows, Int.natCast_add, Int.add_mul]
      · have constant : min (height + 1 + 1) stop - start = min (height + 1) stop - start := by omega
        simp [windowAmount, inside, constant]

private theorem payoutValue_sum (values : List LockboxDisbursement) (total : Int) :
    values.foldl (fun amount item => amount + item.value) total = total + (values.map (·.value)).sum := by
  induction values generalizing total with
  | nil => simp
  | cons item rest ih => simp [ih, Int.add_assoc]

/-- On an interpreted, genesis-derived history with the public funding schedule,
all positive heights before NU6.1 accrue exactly the fixed source reserve.
The Testnet funding gap is included in the recurrence with zero net change. -/
theorem publicNu61PredecessorReserve (primitives : HistoricalPrimitives) (state : State)
    (network : Zcash.Network.Network)
    (schedule : PublicNu61ReserveSchedule network state.profile.consensus)
    (observed : InterpretedExecutionHistory primitives state)
    (predecessor : state.height + 1 = publicNu61Activation network) :
    state.deferredValueBalance = 7875000000000 := by
  let consensus := state.profile.consensus
  let start := publicNu61AccrualStart network
  let stop := publicNu61AccrualEnd network
  have positive : 0 < start := by cases network <;> decide
  have ordered : start ≤ stop := by cases network <;> decide
  have beforePayout (height : Nat) (bound : height ≤ state.height) :
      sourceDeferredNetChange consensus height = windowAmount start stop 18750000 height := by
    have before : height < publicNu61Activation network := by omega
    have notActivation : publicNu61Activation network ≠ height := by omega
    have noPayout : sourceDeferredDisbursement consensus height = 0 := by
      simp [sourceDeferredDisbursement, sourceScheduledLockboxDisbursements, schedule.nu6_1, notActivation,
        consensus]
    rw [sourceDeferredNetChange, noPayout, Int.sub_zero, publicNu61PreActivationContribution schedule height before]
    rfl
  have recurrence := (interpretedExecutionHistory_monetary_sound primitives state observed).2.1
  change state.deferredValueBalance = scheduledTotal (sourceDeferredNetChange consensus) state.height at recurrence
  rw [recurrence, scheduledTotal_congr _ (windowAmount start stop 18750000) _ (fun h _ bound => beforePayout h bound),
    scheduledTotal_window start stop 18750000 state.height positive ordered, predecessor]
  cases network <;> decide

/-- The ZIP 271 intermediate balance after debiting the full public payout is
nonnegative on the specified predecessor histories. There the debit-first
result equals the pinned operational result; this implication does not extend
to arbitrary configured parent balances. -/
theorem publicNu61DebitPermitted (primitives : HistoricalPrimitives) (state : State)
    (network : Zcash.Network.Network)
    (schedule : PublicNu61ReserveSchedule network state.profile.consensus)
    (observed : InterpretedExecutionHistory primitives state)
    (predecessor : state.height + 1 = publicNu61Activation network) :
    let consensus := state.profile.consensus
    let height := state.height + 1
    let payout := sourceDeferredDisbursement consensus height
    state.deferredValueBalance = payout ∧
      0 ≤ state.deferredValueBalance - payout ∧
      state.deferredValueBalance + sourceDeferredNetChange consensus height =
        (state.deferredValueBalance - payout) + sourceDeferredContribution consensus height := by
  dsimp only
  have nu6 : sourceActiveAt state.profile.consensus.activations.nu6 (publicNu61Activation network) = true := by
    rw [schedule.nu6]
    cases network <;> decide
  have payout : sourceDeferredDisbursement state.profile.consensus (state.height + 1) = 7875000000000 := by
    rw [predecessor]
    simp only [sourceDeferredDisbursement, nu6, Bool.not_true, Bool.false_eq_true, ite_false,
      sourceScheduledLockboxDisbursements, schedule.nu6_1, ite_true, payoutValue_sum, schedule.payoutAmounts]
    decide
  have reserve := publicNu61PredecessorReserve primitives state network schedule observed predecessor
  rw [sourceDeferredNetChange, payout, reserve]
  exact ⟨rfl, by decide, by omega⟩

end Zcash.Chain.Historical
