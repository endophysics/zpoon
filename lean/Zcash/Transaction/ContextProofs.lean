module

public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.Repeat
public import Lean.Elab.Tactic.Split
public import Init.Data.SInt.Lemmas
public import Zcash.Transaction.ContextExec

@[expose] public section

namespace Zcash.Transaction.Context

open Zcash.Network

private theorem upgrade_ite_eq (condition : Prop) [Decidable condition]
    (yes no wanted : Upgrade) :
    (if condition then yes else no) = wanted ↔
      (condition ∧ yes = wanted) ∨ (¬condition ∧ no = wanted) := by
  by_cases holds : condition <;> simp [holds]


/-- The executable schedule selects exactly the independently stated activation interval. -/
theorem selectUpgrade_spec (network : Network) (height : UInt32) (upgrade : Upgrade) :
    selectUpgrade network height = upgrade ↔ UpgradeInterval network height upgrade := by
  cases network <;> cases upgrade <;>
    simp only [selectUpgrade, UpgradeInterval, upgrade_ite_eq]
  all_goals simp [activationHeight] <;> omega

private theorem checkLockTiming_accept_iff (input : TimingInput) :
    checkLockTiming input = .accept ↔ LockTimeAccepted input := by
  unfold checkLockTiming LockTimeAccepted
  by_cases enabled : LockTimeEnabled input
  · by_cases heightLock : input.lockTime.toNat < 500000000
    · by_cases heightSupplied : TimingHeightSupplied input
      · by_cases passed : input.lockTime.toNat < input.height.toNat <;>
          simp [enabled, heightLock, heightSupplied, passed] <;> omega
      · simp [enabled, heightLock, heightSupplied] <;> omega
    · by_cases timeSupplied : TimingBlockTimeSupplied input
      · by_cases passed : input.lockTime.toNat < input.blockTime.toNat <;>
          simp [enabled, heightLock, timeSupplied, passed] <;> omega
      · simp [enabled, heightLock, timeSupplied] <;> omega
  · simp [enabled]

private theorem checkCoinbaseExpiryTiming_accept_iff (input : TimingInput) :
    checkCoinbaseExpiryTiming input = .accept ↔ CoinbaseExpiryAccepted input := by
  unfold checkCoinbaseExpiryTiming CoinbaseExpiryAccepted
  by_cases networkSupplied : TimingNetworkSupplied input
  · cases network : networkOfRaw input.network with
    | none => simp [networkSupplied]
    | some selectedNetwork =>
        by_cases heightSupplied : TimingHeightSupplied input
        · by_cases beforeNu5 :
            (selectUpgrade selectedNetwork input.height).code.toNat < Upgrade.nu5.code.toNat
          <;> simp [networkSupplied, heightSupplied, beforeNu5]
        · simp [networkSupplied, heightSupplied]
  · simp [networkSupplied]

private theorem checkNonCoinbaseExpiryTiming_accept_iff (input : TimingInput) :
    checkNonCoinbaseExpiryTiming input = .accept ↔ NonCoinbaseExpiryAccepted input := by
  unfold checkNonCoinbaseExpiryTiming NonCoinbaseExpiryAccepted
  by_cases supported : SupportedTimingVersion input.version
  · by_cases heightSupplied : TimingHeightSupplied input
    · by_cases zeroExpiry : input.expiry.toNat = 0
      · simp [supported, heightSupplied, zeroExpiry]
      · by_cases withinRange :
          input.expiry.toNat ≤ 499999999 ∧ input.height.toNat ≤ input.expiry.toNat
        <;> simp [supported, heightSupplied, zeroExpiry, withinRange]
    · simp [supported, heightSupplied]
  · simp [supported]

private theorem checkModernTransactionTiming_accept_iff (input : TimingInput) :
    checkModernTransactionTiming input = .accept ↔ ModernTransactionAccepted input := by
  unfold checkModernTransactionTiming ModernTransactionAccepted
  by_cases networkSupplied : TimingNetworkSupplied input
  · cases network : networkOfRaw input.network with
    | none => simp [networkSupplied]
    | some selectedNetwork =>
        by_cases heightSupplied : TimingHeightSupplied input
        · let upgrade := selectUpgrade selectedNetwork input.height
          by_cases canopyOrLater : UpgradeAtLeast upgrade .canopy
          · by_cases versionAllowed : ModernVersionAllowed upgrade input.version
            · by_cases olderVersion : input.version.toNat < 5
              · simp [networkSupplied, heightSupplied, upgrade, canopyOrLater,
                  versionAllowed, olderVersion]
              · by_cases matchingBranch : branchId upgrade = some input.branch
                <;> simp [networkSupplied, heightSupplied, upgrade, canopyOrLater,
                  versionAllowed, olderVersion, matchingBranch]
            · simp [networkSupplied, heightSupplied, upgrade, canopyOrLater,
                versionAllowed]
          · simp [networkSupplied, heightSupplied, upgrade, canopyOrLater]
        · simp [networkSupplied, heightSupplied]
  · simp [networkSupplied]

private theorem checkTimingDispatch_accept_iff (input : TimingInput) :
    checkTimingDispatch input = .accept ↔
      ((input.mode.toNat = 0 ∧ LockTimeAccepted input) ∨
       (input.mode.toNat = 1 ∧ CoinbaseExpiryAccepted input) ∨
       (input.mode.toNat = 2 ∧ NonCoinbaseExpiryAccepted input) ∨
       (input.mode.toNat = 3 ∧ ModernTransactionAccepted input)) := by
  unfold checkTimingDispatch
  by_cases mode0 : input.mode.toNat = 0
  · simp [mode0, checkLockTiming_accept_iff]
  · by_cases mode1 : input.mode.toNat = 1
    · simp [mode1, checkCoinbaseExpiryTiming_accept_iff]
    · by_cases mode2 : input.mode.toNat = 2
      · simp [mode2, checkNonCoinbaseExpiryTiming_accept_iff]
      · by_cases mode3 : input.mode.toNat = 3
        · simp [mode3, checkModernTransactionTiming_accept_iff]
        · simp [mode0, mode1, mode2, mode3]

private theorem checkTimingNormalized_accept_iff (input : TimingInput) :
    checkTimingNormalized input = .accept ↔
      SupportedTimingMode input.mode ∧ SupportedTimingVersion input.version ∧
        ValidEmbeddedTimingBranch input ∧
          ((input.mode.toNat = 0 ∧ LockTimeAccepted input) ∨
           (input.mode.toNat = 1 ∧ CoinbaseExpiryAccepted input) ∨
           (input.mode.toNat = 2 ∧ NonCoinbaseExpiryAccepted input) ∨
           (input.mode.toNat = 3 ∧ ModernTransactionAccepted input)) := by
  unfold checkTimingNormalized
  by_cases supportedMode : SupportedTimingMode input.mode
  · by_cases supportedVersion : SupportedTimingVersion input.version
    · by_cases embeddedBranch : ValidEmbeddedTimingBranch input
      · simp [supportedMode, supportedVersion, embeddedBranch,
          checkTimingDispatch_accept_iff]
      · simp [supportedMode, supportedVersion, embeddedBranch]
    · simp [supportedMode, supportedVersion]
  · simp [supportedMode]


/-- Acceptance is exactly the independent timing predicate. -/
theorem checkTiming_accept_iff (input : TimingInput) :
    checkTiming input = .accept ↔ TimingAccepted input := by
  unfold checkTiming TimingAccepted
  by_cases flagsValid : ValidTimingFlags input
  · by_cases heightSupplied : TimingHeightSupplied input
    · by_cases heightValid : ValidContextHeight input.height
      · simp [flagsValid, heightSupplied, heightValid, checkTimingNormalized_accept_iff]
      · simp [flagsValid, heightSupplied, heightValid]
    · simp [flagsValid, heightSupplied, checkTimingNormalized_accept_iff]
  · simp [flagsValid]

/-- An active timestamp lock without a supplied block time is incomplete rather than rejected. -/
theorem checkTiming_missing_time (input : TimingInput)
    (flagsValid : ValidTimingFlags input)
    (supportedVersion : SupportedTimingVersion input.version)
    (embeddedBranch : ValidEmbeddedTimingBranch input)
    (heightValid : TimingHeightSupplied input → ValidContextHeight input.height)
    (lockMode : input.mode.toNat = 0)
    (active : LockTimeEnabled input)
    (timestampLock : 500000000 ≤ input.lockTime.toNat)
    (timeMissing : ¬ TimingBlockTimeSupplied input) :
    checkTiming input = .incompleteContext := by
  by_cases heightSupplied : TimingHeightSupplied input
  · have validHeight : ValidContextHeight input.height := heightValid heightSupplied
    simp [checkTiming, flagsValid, supportedVersion, embeddedBranch, heightSupplied,
      validHeight, checkTimingNormalized, checkTimingDispatch, checkLockTiming,
      SupportedTimingMode, lockMode, active, Nat.not_lt_of_ge timestampLock, timeMissing]
  · simp [checkTiming, flagsValid, supportedVersion, embeddedBranch, heightSupplied,
      checkTimingNormalized, checkTimingDispatch, checkLockTiming, SupportedTimingMode,
      lockMode, active, Nat.not_lt_of_ge timestampLock, timeMissing]

/-- An unsupported supplied network precedes missing required height in both networked modes. -/
theorem checkTiming_unsupported_network_precedes_missing_height :
    checkTiming {
      mode := 1, network := 2, flags := 1, height := 0, blockTime := 0,
      version := 4, branch := 0, lockTime := 0, expiry := 0, sequences := []
    } = .unsupported ∧
    checkTiming {
      mode := 3, network := 2, flags := 1, height := 0, blockTime := 0,
      version := 4, branch := 0, lockTime := 0, expiry := 0, sequences := []
    } = .unsupported := by
  decide

/-- The configured mainnet NU7 activation switches exactly at its pinned height. -/
theorem selectUpgrade_mainnet_nu7_boundary :
    selectUpgrade .mainnet 3543404 = .nu6_3 ∧
      selectUpgrade .mainnet 3543405 = .nu7 := by
  decide

/-- Height lock-time finality is strict at equality. -/
theorem checkTiming_height_lock_strict :
    checkTiming {
      mode := 0, network := 0, flags := 2, height := 5, blockTime := 0,
      version := 4, branch := 0, lockTime := 5, expiry := 0, sequences := [0]
    } = .reject ∧
    checkTiming {
      mode := 0, network := 0, flags := 2, height := 6, blockTime := 0,
      version := 4, branch := 0, lockTime := 5, expiry := 0, sequences := [0]
    } = .accept := by
  simp [checkTiming, ValidTimingFlags, TimingHeightSupplied, ValidContextHeight,
    checkTimingNormalized, SupportedTimingMode, SupportedTimingVersion, ValidEmbeddedTimingBranch,
    checkTimingDispatch, checkLockTiming, LockTimeEnabled]

end Zcash.Transaction.Context
