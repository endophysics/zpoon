module

public import Zcash.Transaction.ContextSpec

@[expose] public section

namespace Zcash.Transaction.Context

open Zcash.Network

def checkLockTiming (input : TimingInput) : CheckOutcome :=
  if LockTimeEnabled input then
    if input.lockTime.toNat < 500000000 then
      if TimingHeightSupplied input then
        if input.lockTime.toNat < input.height.toNat then .accept else .reject
      else
        .incompleteContext
    else if TimingBlockTimeSupplied input then
      if input.lockTime.toNat < input.blockTime.toNat then .accept else .reject
    else
      .incompleteContext
  else
    .accept

def checkCoinbaseExpiryTiming (input : TimingInput) : CheckOutcome :=
  if TimingNetworkSupplied input then
    match networkOfRaw input.network with
    | none => .unsupported
    | some network =>
        if TimingHeightSupplied input then
          if (selectUpgrade network input.height).code.toNat < Upgrade.nu5.code.toNat then
            if input.expiry.toNat ≤ 499999999 then .accept else .reject
          else
            if input.expiry = input.height then .accept else .reject
        else
          .incompleteContext
  else
    .incompleteContext

def checkNonCoinbaseExpiryTiming (input : TimingInput) : CheckOutcome :=
  if SupportedTimingVersion input.version then
    if TimingHeightSupplied input then
      if input.expiry.toNat = 0 then
        .accept
      else if input.expiry.toNat ≤ 499999999 ∧ input.height.toNat ≤ input.expiry.toNat then
        .accept
      else
        .reject
    else
      .incompleteContext
  else
    .unsupported

def checkModernTransactionTiming (input : TimingInput) : CheckOutcome :=
  if TimingNetworkSupplied input then
    match networkOfRaw input.network with
    | none => .unsupported
    | some network =>
        if TimingHeightSupplied input then
          let upgrade := selectUpgrade network input.height
          if UpgradeAtLeast upgrade .canopy then
            if ModernVersionAllowed upgrade input.version then
              if input.version.toNat < 5 then
                .accept
              else if branchId upgrade = some input.branch then
                .accept
              else
                .reject
            else
              .reject
          else
            .unsupported
        else
          .incompleteContext
  else
    .incompleteContext

def checkTimingDispatch (input : TimingInput) : CheckOutcome :=
  if input.mode.toNat = 0 then checkLockTiming input
  else if input.mode.toNat = 1 then checkCoinbaseExpiryTiming input
  else if input.mode.toNat = 2 then checkNonCoinbaseExpiryTiming input
  else if input.mode.toNat = 3 then checkModernTransactionTiming input
  else .unsupported

def checkTimingNormalized (input : TimingInput) : CheckOutcome :=
  if SupportedTimingMode input.mode then
    if SupportedTimingVersion input.version then
      if ValidEmbeddedTimingBranch input then checkTimingDispatch input else .reject
    else
      .unsupported
  else
    .unsupported


/- Contextual timing classification is operation-scoped: shared syntax and supplied
height normalization precede the existing mode-specific context order. -/

/-- Total contextual timing dispatcher with explicit missing-context outcomes. -/
def checkTiming (input : TimingInput) : CheckOutcome :=
  if ValidTimingFlags input then
    if TimingHeightSupplied input then
      if ValidContextHeight input.height then checkTimingNormalized input else .reject
    else
      checkTimingNormalized input
  else
    .reject

end Zcash.Transaction.Context
