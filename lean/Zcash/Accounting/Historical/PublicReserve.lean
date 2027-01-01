module

public import Zcash.Accounting.Historical.Spec
public import Zcash.Network.Public

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Accounting.Historical
open Zcash.Network.Historical

/-- ZIP 214 Revision 1 ends after 420,000 blocks. Testnet retains the
reserve during the gap between the end of this window and NU6.1. -/
def publicNu61AccrualStart (network : Zcash.Network.Network) : Nat :=
  (Zcash.Network.activationHeight network .nu6).toNat

def publicNu61AccrualEnd : Zcash.Network.Network → Nat
  | .mainnet => 3146400
  | .testnet => 3396000

def publicNu61Activation (network : Zcash.Network.Network) : Nat :=
  (Zcash.Network.activationHeight network .nu6_1).toNat

def publicNu61Revision2End : Zcash.Network.Network → Nat
  | .mainnet => 4406400
  | .testnet => 4476000

def publicNu7Activation (network : Zcash.Network.Network) : Nat :=
  (Zcash.Network.activationHeight network .nu7).toNat

def publicNu7FundingEnd : Zcash.Network.Network → Nat
  | .mainnet => 6_132_390
  | .testnet => 4_497_948

theorem publicNu61Activation_beforeNu7 (network : Zcash.Network.Network) :
    publicNu61Activation network < publicNu7Activation network := by
  cases network <;> decide

def deferredStream (start stop : Nat) : FundingStream :=
  ⟨3, start, stop, 12, 100, #[.deferred]⟩

def mayDefer (stream : FundingStream) : Bool :=
  stream.recipients.any FundingRecipient.isDeferred

private theorem mayDefer_eq (stream : FundingStream) :
    mayDefer stream = true ↔ FundingRecipient.deferred ∈ stream.recipients := by
  rw [mayDefer, Array.any_eq_true']
  constructor
  · rintro ⟨recipient, mem, isDeferred⟩
    cases recipient <;> simp_all [FundingRecipient.isDeferred]
  · intro mem
    exact ⟨.deferred, mem, rfl⟩

/-- The profile projection needed for the reserve proof. The funding selector
sees the two typed deferred schedules, not a supplied contribution or reserve.
Public address, script, and provider identity bindings are checked separately. -/
structure PublicNu61ReserveSchedule (network : Zcash.Network.Network) (consensus : Consensus) : Prop where
  blossom : consensus.activations.blossom = some (Zcash.Network.activationHeight network .blossom).toNat
  canopy : consensus.activations.canopy = some (Zcash.Network.activationHeight network .canopy).toNat
  nu6 : consensus.activations.nu6 = some (publicNu61AccrualStart network)
  nu6_1 : consensus.activations.nu6_1 = some (publicNu61Activation network)
  nu7 : consensus.activations.nu7 = some (publicNu7Activation network)
  slowStart : consensus.subsidy.slowStartInterval = 20000
  postBlossomHalving : consensus.subsidy.postBlossomHalvingInterval = 1680000
  maxSubsidy : consensus.subsidy.maxSubsidy = 1250000000
  streams : consensus.subsidy.fundingStreams.toList.filter mayDefer =
    [deferredStream (publicNu61AccrualStart network) (publicNu61AccrualEnd network),
      deferredStream (publicNu61Activation network)
        (if consensus.nu7.isSome then publicNu7FundingEnd network else publicNu61Revision2End network)]
  payoutAmounts : consensus.subsidy.lockboxDisbursements.toList.map (·.value) =
    List.replicate 10 787500000000

/-- Audit the actual profile's reserve schedule, independently of its name
or the supplied parent's balance. This is a public characterisation check,
not a new admission requirement for configured deployments. -/
def checkPublicNu61ReserveSchedule (network : Zcash.Network.Network) (consensus : Consensus) : Bool :=
  decide (
    consensus.activations.blossom = some (Zcash.Network.activationHeight network .blossom).toNat ∧
    consensus.activations.canopy = some (Zcash.Network.activationHeight network .canopy).toNat ∧
    consensus.activations.nu6 = some (publicNu61AccrualStart network) ∧
    consensus.activations.nu6_1 = some (publicNu61Activation network) ∧
    consensus.activations.nu7 = some (publicNu7Activation network) ∧
    consensus.subsidy.slowStartInterval = 20000 ∧
    consensus.subsidy.postBlossomHalvingInterval = 1680000 ∧
    consensus.subsidy.maxSubsidy = 1250000000 ∧
    consensus.subsidy.fundingStreams.toList.filter mayDefer =
      [deferredStream (publicNu61AccrualStart network) (publicNu61AccrualEnd network),
        deferredStream (publicNu61Activation network)
          (if consensus.nu7.isSome then publicNu7FundingEnd network else publicNu61Revision2End network)] ∧
    consensus.subsidy.lockboxDisbursements.toList.map (·.value) = List.replicate 10 787500000000)

theorem checkPublicNu61ReserveSchedule_iff (network : Zcash.Network.Network) (consensus : Consensus) :
    checkPublicNu61ReserveSchedule network consensus = true ↔ PublicNu61ReserveSchedule network consensus := by
  rw [checkPublicNu61ReserveSchedule, decide_eq_true_eq]
  constructor <;> rintro ⟨blossom, canopy, nu6, nu61, nu7, slow, interval, subsidy, streams, payments⟩ <;>
    exact ⟨blossom, canopy, nu6, nu61, nu7, slow, interval, subsidy, streams, payments⟩

private def obligationDeferredValue (obligation : FundingObligation) : Int :=
  if obligation.recipient.isDeferred then obligation.value else 0

private def selectedDeferredValue (consensus : Consensus) (height : Nat) (stream : FundingStream) : Int :=
  ((sourceFundingObligation consensus height (sourceBlockSubsidy consensus height) stream).map
    obligationDeferredValue).getD 0

private theorem foldDeferredObligations (consensus : Consensus) (height : Nat)
    (streams : List FundingStream) (initial : List FundingObligation) (amount : Int) :
    (streams.foldl (fun obligations stream =>
      match sourceFundingObligation consensus height (sourceBlockSubsidy consensus height) stream with
      | none => obligations
      | some obligation => obligation :: obligations) initial).foldl
      (fun total obligation => match obligation.recipient with
        | .direct _ => total
        | .deferred => total + obligation.value) amount =
    initial.foldl (fun total obligation => match obligation.recipient with
      | .direct _ => total
      | .deferred => total + obligation.value)
      (amount + (streams.map (selectedDeferredValue consensus height)).sum) := by
  induction streams generalizing initial amount with
  | nil => simp
  | cons stream rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases selected : sourceFundingObligation consensus height (sourceBlockSubsidy consensus height) stream with
    | none => simp [selectedDeferredValue, selected, ih]
    | some obligation =>
      rw [ih]
      cases recipient : obligation.recipient <;>
        simp [selectedDeferredValue, selected, obligationDeferredValue, recipient,
          FundingRecipient.isDeferred, Int.add_left_comm, Int.add_comm]

private theorem noDeferredRecipient (consensus : Consensus) (height : Nat) (stream : FundingStream)
    (absent : FundingRecipient.deferred ∉ stream.recipients) :
    selectedDeferredValue consensus height stream = 0 := by
  have missing (index : Nat) : stream.recipients[index]? ≠ some .deferred :=
    fun found => absent (Array.mem_of_getElem? found)
  unfold selectedDeferredValue sourceFundingObligation
  split
  · rfl
  · unfold sourceFundingRecipientAt
    cases first : stream.recipients[0]? with
    | some receiver =>
      cases receiver with
      | deferred => exact False.elim (missing 0 first)
      | direct _ =>
        cases next : stream.recipients[sourceFundingPeriodIndex consensus stream height]? with
        | none => rfl
        | some receiver =>
          cases receiver with
          | deferred => exact False.elim (missing _ next)
          | direct _ => rfl
    | none =>
      cases next : stream.recipients[sourceFundingPeriodIndex consensus stream height]? with
      | none => rfl
      | some receiver =>
        cases receiver with
        | deferred => exact False.elim (missing _ next)
        | direct _ => rfl

private theorem filterDeferredValues (consensus : Consensus) (height : Nat) (streams : List FundingStream) :
    ((streams.filter mayDefer).map (selectedDeferredValue consensus height)).sum =
      (streams.map (selectedDeferredValue consensus height)).sum := by
  induction streams with
  | nil => rfl
  | cons stream rest ih =>
    cases test : mayDefer stream with
    | true => simp [test, ih]
    | false =>
      have absent : FundingRecipient.deferred ∉ stream.recipients := by
        intro mem
        have eq := (mayDefer_eq stream).2 mem
        simp [test] at eq
      simp [test, ih, noDeferredRecipient consensus height stream absent]

private theorem publicNu61AccrualLowerBounds (network : Zcash.Network.Network) (height : Nat)
    (start : publicNu61AccrualStart network ≤ height) :
    (Zcash.Network.activationHeight network .blossom).toNat ≤ height ∧
      (Zcash.Network.activationHeight network .canopy).toNat ≤ height ∧ 20000 ≤ height := by
  cases network <;>
    simp [publicNu61AccrualStart, Zcash.Network.activationHeight, UInt32.toNat_ofNat] at start ⊢ <;> omega

private theorem windowSubsidy {network : Zcash.Network.Network} {consensus : Consensus}
    (schedule : PublicNu61ReserveSchedule network consensus) (height : Nat)
    (start : publicNu61AccrualStart network ≤ height) (stop : height < publicNu61AccrualEnd network) :
    sourceBlockSubsidy consensus height = 156250000 := by
  obtain ⟨blossom, _, afterSlowStart⟩ := publicNu61AccrualLowerBounds network height start
  have endBeforeActivation : publicNu61AccrualEnd network ≤ publicNu61Activation network := by
    cases network <;> decide
  have beforeNu7 : ¬ publicNu7Activation network ≤ height := by
    have := publicNu61Activation_beforeNu7 network
    omega
  have post : sourceActiveAt consensus.activations.blossom height = true := by
    simp [schedule.blossom, sourceActiveAt, blossom]
  have halving : sourceHalving consensus height = 2 := by
    unfold sourceHalving
    dsimp only
    rw [post]
    cases parameters : consensus.nu7 <;>
      cases network <;>
      simp [schedule.slowStart, schedule.blossom, schedule.postBlossomHalving, schedule.nu7,
        beforeNu7, Zcash.Network.activationHeight, publicNu61AccrualStart, publicNu61AccrualEnd,
        UInt32.toNat_ofNat] at start stop ⊢ <;> omega
  cases parameters : consensus.nu7 <;>
    simp [sourceBlockSubsidy, schedule.slowStart, schedule.maxSubsidy, post, halving,
      schedule.nu7, parameters, beforeNu7, Nat.not_lt.mpr afterSlowStart,
      show ¬ height < 20000 / 2 by omega]

/-- All pre-activation positive heights contribute exactly the independently
selected 12% share in the first window, and nothing during the Testnet gap. -/
theorem publicNu61PreActivationContribution {network : Zcash.Network.Network} {consensus : Consensus}
    (schedule : PublicNu61ReserveSchedule network consensus) (height : Nat)
    (before : height < publicNu61Activation network) :
    sourceDeferredContribution consensus height (sourceBlockSubsidy consensus height) =
      if publicNu61AccrualStart network ≤ height ∧ height < publicNu61AccrualEnd network then 18750000 else 0 := by
  by_cases start : publicNu61AccrualStart network ≤ height
  · have nu6 : sourceActiveAt consensus.activations.nu6 height = true := by
      simp [sourceActiveAt, schedule.nu6, start]
    have canopy : sourceActiveAt consensus.activations.canopy height = true := by
      simp [schedule.canopy, sourceActiveAt, (publicNu61AccrualLowerBounds network height start).2.1]
    have notRestarted := Nat.not_le.mpr before
    simp only [sourceDeferredContribution, nu6, Bool.not_true, Bool.false_eq_true, ite_false,
      sourceActiveFundingObligations]
    have folded := foldDeferredObligations consensus height consensus.subsidy.fundingStreams.toList [] 0
    simp only [List.foldl_nil, Int.zero_add] at folded
    refine folded.trans ?_
    rw [← filterDeferredValues, schedule.streams]
    by_cases stop : height < publicNu61AccrualEnd network
    · simp [selectedDeferredValue, sourceFundingObligation, sourceFundingRecipientAt,
        obligationDeferredValue, FundingRecipient.isDeferred, sourceFundingShare, deferredStream,
        canopy, start, stop, notRestarted, windowSubsidy schedule height start stop]
    · simp [selectedDeferredValue, sourceFundingObligation, deferredStream, canopy, start, stop, notRestarted]
  · simp [sourceDeferredContribution, sourceActiveAt, schedule.nu6, start]

end Zcash.Validation.Historical
