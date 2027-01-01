module

public import Zcash.Experimental.NU8.Fees.BatchExec
public import Zcash.Transaction.Digest.V7.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Transaction.Digest.V7

deriving instance Repr for Zcash.Transaction.V7.Envelope.Key
deriving instance Repr for SourceError
deriving instance DecidableEq, Repr for Error

inductive FrameError where
  | budget | selection | framing | branch
  | modern (cause : Error)
  deriving DecidableEq, Repr

inductive InputRule where
  | null | missing | kind | immature
  deriving DecidableEq, Repr

inductive TransactionRule where
  | branch | duplicate | overwrite | shape | coinbaseSpend
  deriving DecidableEq, Repr

inductive EconomicRule where
  | legacyPrevious | legacyAmounts | zip219 | registry | fee | removal | balance | shielded
  | bundleRange | direction | delta | coinbasePayload
  deriving DecidableEq, Repr

/-- Rule failures on original candidate data. The slots are zero-based in the
original transaction list and in that transaction's ordered resolver vectors. -/
inductive ResolverRule where
  | transaction (ordinal : Nat) (cause : TransactionRule)
  | input (ordinal index : Nat) (cause : InputRule)
  | output (ordinal : Nat) (index : Option Nat)
  | economics (ordinal : Nat) (cause : EconomicRule)
  | coinbase (ordinal : Nat) (cause : Fees.CoinbaseRule)
  | empty | reserve | pools
  deriving DecidableEq, Repr

/-- Re-reading malformed bytes, associating a supplied cut, and checking
candidate rules are separate operations even when they share one resolver. -/
inductive ResolverError where
  | rule (cause : ResolverRule)
  | frame (ordinal : Nat) (cause : FrameError)
  | signing (ordinal : Nat) (cause : SignError)
  | funding (cause : Fees.FundingError)
  | parent | epoch | fundingSubsidy
  | order (expected actual : Nat)
  deriving DecidableEq, Repr

def ResolverRule.code : ResolverRule → String
  | .transaction _ .branch => "resolution-branch"
  | .transaction _ .duplicate => "duplicate"
  | .transaction _ .overwrite => "creator-overwrite"
  | .transaction _ .shape => "coinbase-shape"
  | .transaction _ .coinbaseSpend => "coinbase-spend"
  | .input _ _ .null => "null-input"
  | .input _ _ .missing => "missing-input"
  | .input _ _ .kind => "input-kind"
  | .input _ _ .immature => "immature-coinbase"
  | .output .. => "output-domain"
  | .economics _ .legacyPrevious => "legacy-previous"
  | .economics _ .legacyAmounts => "legacy-amounts"
  | .economics _ .zip219 => "zip219"
  | .economics _ .registry => "bundle-registry"
  | .economics _ .fee => "transaction-fee"
  | .economics _ .removal => "voluntary-removal"
  | .economics _ .balance => "transaction-balance"
  | .economics _ .shielded => "shielded-linkage"
  | .economics _ .bundleRange => "bundle-range"
  | .economics _ .direction => "bundle-direction"
  | .economics _ .delta => "transparent-delta"
  | .economics _ .coinbasePayload | .coinbase _ .payload => "coinbase-payload"
  | .coinbase _ .legacyClaim => "legacy-claim"
  | .coinbase _ .height => "coinbase-height"
  | .coinbase _ .subsidy => "subsidy"
  | .coinbase _ .deposits => "coinbase-deposits"
  | .coinbase _ .collection => "coinbase-fee-collection"
  | .coinbase _ .delta => "coinbase-delta"
  | .coinbase _ .claimRange => "coinbase-claim-range"
  | .empty => "resolution-empty"
  | .reserve => "reserve-balance"
  | .pools => "pool-balance"

def ResolverRule.occurrence : ResolverRule → Option Nat
  | .transaction tx _ | .input tx .. | .output tx _ | .economics tx _ | .coinbase tx _ => some tx
  | .empty | .reserve | .pools => none

def ResolverRule.site : ResolverRule → Option Nat
  | .input _ i _ => some i
  | .output _ i => i
  | _ => none

/-- Display-only compatibility for the existing positional probes. -/
def ResolverRule.diagnostic : ResolverRule → String
  | .transaction _ .branch => "branch"
  | .transaction _ .duplicate => "duplicate"
  | .transaction _ .overwrite => "overwrite"
  | .transaction _ .shape | .empty => "shape"
  | .transaction _ .coinbaseSpend => "coinbaseSpend"
  | .input _ _ .null => "null"
  | .input _ _ .missing => "missing"
  | .input _ _ .kind => "kind"
  | .input _ _ .immature => "immature"
  | .output .. => "output"
  | .economics _ .legacyPrevious => "previous"
  | .economics _ .legacyAmounts => "legacyAmounts"
  | .economics _ .zip219 => "zip219"
  | .economics _ .registry => "registry"
  | .economics _ .fee => "fee"
  | .economics _ .removal => "removal"
  | .economics _ .balance => "balance"
  | .economics _ .shielded => "shielded"
  | .economics _ .bundleRange => "bundleRange"
  | .economics _ .direction => "direction"
  | .economics _ .delta => "delta"
  | .economics _ .coinbasePayload => "coinbasePayload"
  | .coinbase _ cause => cause.diagnostic
  | .reserve => "reserve"
  | .pools => "pools"

private def signDiagnostic : SignError → String
  | .coins => "coins" | .site => "site" | .metadata => "metadata"
  | .overflow => "overflow" | .suffix => "suffix"

@[no_expose] def FrameError.diagnostic : FrameError → String
  | .budget | .modern (.source .budget) | .modern (.provider .budget)
  | .modern (.provider (.batch .inputLimit)) => "budget"
  | .framing | .modern (.source .envelope) => "framing"
  | .modern (.source (.unsupported _)) => "unsupported"
  | .modern (.source .payload) => "payload"
  | .selection => "selection"
  | .branch | .modern .branch => "branch"
  | .modern (.signing cause) => signDiagnostic cause
  | .modern (.provider .transport) => "transport"
  | .modern (.provider (.batch .wrongCardinality)) => "wrongCardinality"
  | .modern (.provider (.batch .requestMismatch)) => "requestMismatch"
  | .modern (.provider (.batch .digestWidth)) => "digestWidth"

/-- The positional coin and policy probes still expose a display string. -/
@[no_expose] def ResolverError.diagnostic : ResolverError → String
  | .rule cause => cause.diagnostic
  | .frame _ cause => cause.diagnostic
  | .signing _ cause => signDiagnostic cause
  | .funding cause => cause.diagnostic
  | .parent => "parent"
  | .epoch => "epoch"
  | .fundingSubsidy => "funding"
  | .order .. => "ordinal"

end Zcash.Experimental.NU8.Coins
