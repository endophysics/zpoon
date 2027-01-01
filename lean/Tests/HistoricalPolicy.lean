module

import Tests.HistoricalLegacyDifficulty
import Zcash.Validation.Historical.Exec
import Zcash.Accounting.Historical.Spec
import Zcash.Validation.Historical.V4SignatureDigestExec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Primitives.Sha256.Exec
import Zcash.Primitives.Blake2b256.Exec
meta import Tests.HistoricalLegacyDifficulty
meta import Zcash.Validation.Historical.Exec
meta import Zcash.Accounting.Historical.Spec
meta import Zcash.Validation.Historical.V4SignatureDigestExec
meta import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Primitives.Blake2b256.Exec

namespace Tests.HistoricalPolicy

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical Zcash.Commitments.Historical
open Zcash.Primitives.Historical (Block Job Receipt JobKind)
open Zcash.Pools.Orchard.Historical (Bundle emptyRoot)
open Tests.HistoricalLegacyDifficulty (expectedLegacyBits)

private def recipientScript : ByteArray := ⟨#[0x51]⟩

/-- Small deployment for policy tests, not a public profile or a native proof fixture. -/
private def deployment : Profile :=
  ⟨"selection-test", String.ofList (List.replicate 64 'a'),
   ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
    ⟨some 3, some 5, some 7, some 9, some 11, some 13, some 17, some 23, some 29, some 35, some 41, none⟩,
    ⟨48, 5, 1000, 17, 16, 32, 150, 75, false, some 0⟩,
    ⟨2100000000000000, 1250000000, 0, 144, 288, 100, false,
      #[⟨"", ByteArray.empty⟩], 144,
      #[(⟨0, 11, 13, 7, 100, #[.direct ⟨.transparent, "ecc", recipientScript⟩]⟩ : FundingStream),
        ⟨1, 11, 13, 5, 100, #[.direct ⟨.transparent, "zf", recipientScript⟩]⟩,
        ⟨2, 11, 13, 8, 100, #[.direct ⟨.transparent, "mg", recipientScript⟩]⟩], #[]⟩,
    ⟨0, none, 0, false, none⟩, some 26, none, none⟩, false⟩

private def rulesAt (height : Nat) : Option Policy :=
  match selectPolicy deployment ⟨⟨height - 1⟩, height⟩ with
  | .selected rules => some rules
  | _ => none

private def selection (height : Nat) : Option (Era × Bool) :=
  (rulesAt height).map fun rules => (rules.era, rules.history.reset)

#guard ([2,3,4,5,6,7,8,9,10,11,12,13,14,16].map selection) == [
  some (.sprout, false), some (.overwinter, false), some (.overwinter, false),
  some (.sapling, false), some (.sapling, false), some (.blossom, false), some (.blossom, false),
  some (.heartwood, true), some (.heartwood, false), some (.canopy, true), some (.canopy, false),
  some (.nu5, true), some (.nu5, false), some (.nu5, false)]
#guard [17,18,22].map selection == [some (.nu6, true), some (.nu6, false), some (.nu6, false)]
#guard [23,24,28].map selection == [some (.nu6_1, true), some (.nu6_1, false), some (.nu6_1, false)]
#guard [29,30,34].map selection == [some (.nu6_2, true), some (.nu6_2, false), some (.nu6_2, false)]
#guard [35,36,40].map selection == [some (.nu6_3, true), some (.nu6_3, false), some (.nu6_3, false)]
#guard selectPolicy deployment ⟨⟨40⟩, 41⟩ == .unsupportedNu7
#guard (rulesAt 29).any fun rules =>
  rules.orchardCircuit == some .fixedPostNu62 && rules.orchardCanonicalProofs && rules.history.reset
#guard (rulesAt 35).any fun rules =>
  rules.format == .nu6_3 && rules.orchard && rules.ironwood &&
    rules.orchardCircuit == some .postNu63 && rules.orchardCanonicalProofs && rules.history.reset
#guard selectPolicy deployment ⟨⟨9⟩, 11⟩ == .unresolvedCandidate
#guard !(validActivations { deployment.consensus.activations with canopy := some 9 })
#guard !(validActivations { deployment.consensus.activations with sapling := none })
#guard !(validActivations { deployment.consensus.activations with nu6 := none })

private def publicDeployment (network : Zcash.Network.Network) : Profile :=
  let h (upgrade : Zcash.Network.Upgrade) := some (Zcash.Network.activationHeight network upgrade).toNat
  { deployment with consensus := { deployment.consensus with
      activations := ⟨h .overwinter, h .sapling, h .blossom, h .heartwood, h .canopy, h .nu5,
        h .nu6, h .nu6_1, h .nu6_2, h .nu6_3, h .nu7, none⟩,
      orchardRestrictionStart := some (Zcash.Network.temporaryOrchardRestrictionHeight network).toNat } }

private def publicEra (network : Zcash.Network.Network) (height : Nat) : Option Era :=
  eraAt (publicDeployment network).consensus height

#guard [1687103,1687104,1687105,2726399,2726400,2726401].map (publicEra .mainnet) ==
  [some .canopy, some .nu5, some .nu5, some .nu5, some .nu6, some .nu6]
#guard [1842419,1842420,1842421,2975999,2976000,2976001].map (publicEra .testnet) ==
  [some .canopy, some .nu5, some .nu5, some .nu5, some .nu6, some .nu6]
#guard [3146399,3146400,3146401,3364599,3364600,3428142,3428143,3543404,3543405,3543406].map
  (publicEra .mainnet) == [some .nu6, some .nu6_1, some .nu6_1, some .nu6_1, some .nu6_2,
    some .nu6_2, some .nu6_3, some .nu6_3, some .unsupportedNu7, some .unsupportedNu7]
#guard [3536499,3536500,3536501,4051999,4052000,4133999,4134000,4465025,4465026,4465027].map
  (publicEra .testnet) == [some .nu6, some .nu6_1, some .nu6_1, some .nu6_1, some .nu6_2,
    some .nu6_2, some .nu6_3, some .nu6_3, some .unsupportedNu7, some .unsupportedNu7]

-- Cross the actual public activation coordinates, with no heights duplicated
-- from the registry. A containing block selects the new V4 signing branch.
private def v4PublicBranch (network : Zcash.Network.Network) (upgrade : Zcash.Network.Upgrade) : Bool :=
  let height := (Zcash.Network.activationHeight network upgrade).toNat
  let toBranch := fun era => UInt32.ofNat (branchId era)
  let selected := (publicEra network height).map toBranch
  selected == Zcash.Network.branchId upgrade &&
    (publicEra network (height - 1)).map toBranch != selected

#guard ([.mainnet, .testnet] : List Zcash.Network.Network).all fun network =>
  ([.sapling, .blossom, .heartwood, .canopy, .nu5, .nu6, .nu6_1, .nu6_2, .nu6_3] :
    List Zcash.Network.Upgrade).all (v4PublicBranch network)
#guard [3363425,3363426,3364599,3364600].map
  (orchardActionsDisabled (publicDeployment .mainnet).consensus) == [false,true,true,false]
#guard [4048499,4048500,4051999,4052000].map
  (orchardActionsDisabled (publicDeployment .testnet).consensus) == [false,true,true,false]

-- Public monetary coordinates at the height after activation; no parent or block is supplied.
private def mainnetClaimAmounts : Consensus :=
  let base := (publicDeployment .mainnet).consensus
  { base with subsidy := { base.subsidy with
      slowStartInterval := 20_000
      preBlossomHalvingInterval := 840_000
      postBlossomHalvingInterval := 1_680_000
      fundingPeriodLength := 35_000
      fundingStreams := #[⟨3, 3_146_400, 4_406_400, 12, 100, #[.deferred]⟩] } }

private def equalOverflowHeight : Nat := 3_146_401
private def equalOverflowCoinbase : Int := 2_100_000_000_000_000
private def equalOverflowFees : Int := 2_099_999_862_500_000

#guard sourceBlockSubsidy mainnetClaimAmounts equalOverflowHeight == 156_250_000
#guard checkedDeferredNetChange (rewardsAt mainnetClaimAmounts equalOverflowHeight)
  mainnetClaimAmounts equalOverflowHeight 156_250_000 == some 18_750_000
#guard checkedSignedAdd mainnetClaimAmounts equalOverflowCoinbase 18_750_000 == none
#guard checkedAdd mainnetClaimAmounts 156_250_000 equalOverflowFees == none

example :
    SourceCoinbaseClaim mainnetClaimAmounts equalOverflowHeight equalOverflowCoinbase equalOverflowFees 0 ∧
    ¬ SourceCheckedCoinbaseClaim mainnetClaimAmounts equalOverflowHeight equalOverflowCoinbase equalOverflowFees 0 ∧
    checkedCoinbaseClaimAndDelta (rewardsAt mainnetClaimAmounts equalOverflowHeight)
      mainnetClaimAmounts equalOverflowHeight equalOverflowCoinbase equalOverflowFees 0 = none := by
  refine ⟨by unfold SourceCoinbaseClaim; decide, ?_, by decide⟩
  intro accepted
  have maxBound := accepted.claimedBound.2
  change 2_100_000_018_750_000 ≤ 2_100_000_000_000_000 at maxBound
  omega

private def tx (version : Int) (group expiry rawSize : Nat) : Transaction :=
  ⟨1, version, version ≥ 3, group, expiry, rawSize, 0,
   [⟨⟨4, 0⟩, 0xffffffff, ByteArray.empty⟩], [⟨0, ByteArray.empty⟩], by decide,
   [], 0, [], [], none, none, none, none⟩

private def v3 := tx 3 0x03c48270 4 100
private def v4 := tx 4 0x892f2085 0 100
private def v5 : Transaction := { tx 5 0x26a7270a 0 100 with consensusBranchId := some (branchId .nu5), authDigest := some 9 }

private def checks (height : Nat) (transaction : Transaction) : Except RejectReason Unit :=
  match rulesAt height with
  | none => .error .profile
  | some selected => transactionChecks deployment.consensus selected height 900 transaction

private def rejection (result : Except RejectReason Unit) : Option RejectReason :=
  match result with
  | .ok () => none
  | .error reason => some reason

#guard (checks 2 (tx 2 0 0 100)).toOption.isSome
#guard rejection (checks 2 v3) == some .transactionVersion
#guard rejection (checks 3 (tx 3 0 4 100)) == some .transactionVersion
#guard (checks 4 v3).toOption.isSome
#guard rejection (checks 4 { v3 with expiryHeight := 3 }) == some .timing
#guard rejection (checks 4 { v3 with rawSize := Zcash.Types.maxTransactionBytes + 1 }) == some .transactionShape
#guard (checks 5 { v4 with rawSize := Zcash.Types.maxTransactionBytes + 1 }).toOption.isSome
#guard rejection (checks 5 { v4 with expiryHeight := 500_000_000 }) == some .timing
#guard (checks 5 v4).toOption.isSome
#guard rejection (checks 5 { v4 with saplingBalance := 1 }) == some .amount
#guard rejection (checks 12 v5) == some .transactionVersion
#guard (checks 13 v4).toOption.isSome && (checks 13 v5).toOption.isSome
#guard rejection (checks 13 { v5 with consensusBranchId := some (branchId .canopy) }) == some .transactionVersion
#guard rejection (checks 13 { v5 with versionGroupId := 0x892f2085 }) == some .transactionVersion
#guard rejection (checks 13 { v5 with version := 6 }) == some .transactionVersion
#guard (checks 17 v4).toOption.isSome
#guard (checks 17 { v5 with consensusBranchId := some (branchId .nu6) }).toOption.isSome
#guard rejection (checks 17 v5) == some .transactionVersion

private def deposit : Zcash.Pools.Sprout.JoinSplit := ⟨1, 0, 0, (21, 22), (31, 32)⟩
#guard (checks 10 { v4 with joinSplits := [deposit] }).toOption.isSome
#guard rejection (checks 11 { v4 with joinSplits := [deposit] }) == some .amount
#guard (checks 13 { v4 with joinSplits := [{ deposit with vpubOld := 0, vpubNew := 1 }] }).toOption.isSome
#guard rejection (checks 13 { v4 with joinSplits := [deposit] }) == some .amount
#guard rejection (checks 13 { v5 with joinSplits := [deposit] }) == some .transactionVersion

private def outputOnly : Bundle :=
  ⟨false, true, -1, emptyRoot, [⟨71, 72⟩], 4992, false⟩

-- Disabling spends does not exempt the encoded action nullifiers from
-- freshness checks, and does not make a shielded-only deposit have inputs.
#guard rejection (checks 13 { v5 with inputs := [], orchard := some outputOnly }) == some .transactionShape
#guard (checks 13 { v5 with orchard := some outputOnly }).toOption.isSome
#guard rejection (checks 13 { v5 with orchard := some { outputOnly with enableOutputs := false } }) ==
  some .amount
#guard rejection (checks 13 { v5 with orchard := some { outputOnly with valueBalance :=
  -deployment.consensus.subsidy.maxMoney - 1 } }) == some .amount

private def v5Nu61 := { v5 with consensusBranchId := some (branchId .nu6_1) }

private def v5Nu62 := { v5 with consensusBranchId := some (branchId .nu6_2) }
private def twoActionOutputOnly : Bundle :=
  ⟨false, true, -1, emptyRoot, [⟨71, 72⟩, ⟨73, 74⟩], 7264, false⟩

-- NU6.2 selects the fixed circuit interval and applies the formula to the
-- actual proof-byte field, not enabled spend/output counts. Historical padded
-- encodings remain admitted at their historical height.
#guard (checks 25 { v5Nu61 with orchard := some { outputOnly with proofLength := 4993 } }).toOption.isSome
#guard (checks 29 { v5Nu62 with orchard := none }).toOption.isSome
#guard (checks 29 { v5Nu62 with orchard := some outputOnly }).toOption.isSome
#guard rejection (checks 29 { v5Nu62 with version := 6 }) == some .transactionVersion
#guard rejection (checks 29 { v5Nu62 with orchard := some { outputOnly with proofLength := 4991 } }) ==
  some .orchardProofLength
#guard rejection (checks 29 { v5Nu62 with orchard := some { outputOnly with proofLength := 4993 } }) ==
  some .orchardProofLength
#guard (checks 29 { v5Nu62 with orchard := some twoActionOutputOnly }).toOption.isSome
#guard (checks 29 { v5Nu62 with orchard := some { twoActionOutputOnly with
  enableSpends := true, enableOutputs := false } }).toOption.isSome

-- Projection checks only: these are not native proof or block-acceptance witnesses.
private def v6BothPools : Transaction :=
  { v5 with
    version := 6
    versionGroupId := 0xd884b698
    consensusBranchId := some 0x37a5165b
    orchard := some { outputOnly with valueBalance := 0 }
    ironwood := some { twoActionOutputOnly with enableSpends := true, enableCrossAddress := true } }

#guard validTransactionFormat .nu6_3 true v6BothPools
#guard !(validTransactionFormat .nu5 true v6BothPools)
#guard !(validTransactionFormat .nu6_3 true { v6BothPools with versionGroupId := 0x26a7270a })
#guard validBranch 0x37a5165b v6BothPools
#guard !(validBranch 0x37a5165b { v6BothPools with version := 5 })
#guard !(validBranch 0x37a5165b { v6BothPools with version := 4 })
#guard !(validBranch 0x5437f330 v6BothPools)
#guard !(validBranch 0x37a5165b { v6BothPools with authDigest := none })
-- The same byte string is deliberately present in both pools.
#guard uniqueNullifiers true v6BothPools
#guard !(uniqueNullifiers true { v6BothPools with
  ironwood := some { twoActionOutputOnly with actions := [⟨71, 72⟩, ⟨71, 74⟩] } })

/-! Framed original-byte presence controls. The proof, action and signature
bytes are deliberately not authenticated: this exercises wire selection,
original projection and contextual transaction checks, not block acceptance. -/

private def fillPresence (count : Nat) (byte : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count byte)

private def actionPresenceBytes (flags : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fillPresence 820 0 ++ ByteArray.mk #[flags] ++ fillPresence 40 0 ++
    ByteArray.mk #[0xfd, 0x80, 0x13] ++ fillPresence (4992 + 64 + 64) 0

private def modernPresenceBytes (v6 : Bool) (branch : Nat) (flags : UInt8) : ByteArray :=
  (if v6 then ByteArray.mk #[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8]
    else ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26]) ++
    ByteArray.mk (#[0, 8, 16, 24].map fun shift => UInt8.ofNat (branch >>> shift)) ++
    fillPresence 12 0 ++ (if v6 then ByteArray.mk #[0] else ByteArray.empty) ++ actionPresenceBytes flags

private def mixedPresenceChecks (profile : Profile) (height : Nat) (v5Flags v6Flags : UInt8) :
    Option (Option RejectReason × Option RejectReason) := do
  let .selected selected := selectPolicy profile ⟨⟨height - 1⟩, height⟩ | none
  let branch := branchId selected.era
  let bytes := fillPresence 141 0 ++ ByteArray.mk #[2] ++
    modernPresenceBytes false branch v5Flags ++ modernPresenceBytes true branch v6Flags
  let block ← (MixedBlockProjection.decodeExact Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash ⟨bytes, 0, bytes.size⟩).toOption
  let check := transactionChecks profile.consensus selected height 900
  match block.block.transactions with
  | [v5, v6] => some (rejection (check v5), rejection (check v6))
  | _ => none

private def presenceNu7Profile : Profile :=
  { deployment with consensus := { deployment.consensus with
      activations := { deployment.consensus.activations with nu7 := some 42 }
      subsidy := { deployment.consensus.subsidy with fundingPeriodLength := 6 }
      nu7 := some ⟨0, 44⟩ } }

-- Only V5 Orchard and V6 Ironwood can contribute presence in this mixed
-- frame. Toggle each bit separately to refuse the corresponding side even
-- though the transaction and its action remain parsable.
#guard mixedPresenceChecks deployment 34 3 3 == some (none, some .transactionVersion)
#guard mixedPresenceChecks deployment 35 3 3 == some (none, none)
#guard mixedPresenceChecks deployment 35 2 1 == some (some .transactionShape, some .transactionShape)
#guard mixedPresenceChecks deployment 35 1 2 == some (some .transactionShape, some .transactionShape)
#guard mixedPresenceChecks presenceNu7Profile 42 3 3 == some (none, none)
#guard mixedPresenceChecks presenceNu7Profile 42 2 1 == some (some .transactionShape, some .transactionShape)

#guard rejection (checks 23 { v5 with consensusBranchId := some (branchId .nu6) }) == some .transactionVersion
#guard (checks 25 { v5Nu61 with orchard := some outputOnly }).toOption.isSome
#guard rejection (checks 26 { v5Nu61 with orchard := some outputOnly }) == some .orchardRestricted
#guard (checks 26 v4).toOption.isSome && (checks 26 v5Nu61).toOption.isSome

-- Each source component is in range; an intermediate output total is not.
-- The unrelated positive Sapling balance cannot cancel the overflow.
#guard (transactionValueOut deployment.consensus { v5 with
  outputs := [⟨deployment.consensus.subsidy.maxMoney, recipientScript⟩],
  saplingBalance := 1, saplingCommitments := [55], orchard := some outputOnly }).isNone
#guard (match addOrchardNullifiers ∅ (some outputOnly) >>= fun once =>
    addOrchardNullifiers once (some outputOnly) with
  | .error .duplicateNullifier => true | _ => false)

private def emptyBlock : Block := ⟨0, 9, 0, 4, 900, 0x0203e800, 0, 0, 100, []⟩

private def history (branch : Nat) (root : Hash32) : History :=
  ⟨branch, 1, 1, root, #[⟨0, ⟨(List.replicate 180 0).toArray⟩⟩]⟩

private def prior : History := history (branchId .heartwood) 77
private def nextEpoch : History := history (branchId .canopy) 81

private def parent (height : Nat) (epoch : Option History := none) : State :=
  { genesisState deployment emptyBlock 0 with height := height - 1, tip := 1, headers := #[], history := epoch }

private def workKinds (height : Nat) : List JobKind :=
  (rulesAt height).map (fun rules =>
    (buildJobs (parent height) { emptyBlock with transactions := [{ v4 with joinSplits := [deposit] }] }
      rules [[]]).map (·.kind)) |>.getD []

#guard (workKinds 4).contains .phgr && !(workKinds 4).contains .saplingAppend
#guard (workKinds 5).contains .sproutGroth16 && (workKinds 5).contains .saplingAppend
#guard !(workKinds 8).contains .historyAppend && (workKinds 9).contains .historyAppend

private def sampledBits (height : Nat) (freeze : Bool := false) : Option Nat := do
  let selected ← rulesAt height
  let pow := { deployment.consensus.pow with noRetargeting := freeze, powLimit := 262144 }
  let headers := (List.range 24).toArray.map fun i => HeaderRecord.mk 0 (50 * i + 1) 0x0300ffff 1
  expectedLegacyBits pow selected.spacing (height - 1) headers (1151 + 600)

-- A +600s delay crosses only the post-Blossom six-spacing exception.
#guard (sampledBits 6).isSome && sampledBits 6 != some 0x03040000
#guard sampledBits 7 == some 0x03040000
#guard sampledBits 7 true == some 0x0300ffff

private def reward (height : Nat) : Option Int :=
  (rulesAt height).map fun selected => blockSubsidy selected.rewards.emission deployment.consensus.subsidy height

#guard reward 6 == some 1250000000
#guard reward 7 == some 625000000

private def coinbase (height : Nat) (script : ByteArray) (notes : List Hash32) : Transaction :=
  { v4 with
    inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff,
      if height ≤ 16 then ⟨#[UInt8.ofNat (0x50 + height), 0x00]⟩
      else ⟨#[0x01, UInt8.ofNat height, 0x00]⟩⟩]
    outputs := if height = 11 || height = 12 then
      [⟨43750000, script⟩, ⟨31250000, script⟩, ⟨50000000, script⟩] else [⟨125000000, script⟩]
    outputsBounded := by
      split
      · change 3 ≤ UInt32.size; decide
      · change 1 ≤ UInt32.size; decide
    saplingCommitments := notes }

#guard match (workerPrepare (.ready (parent 41) none)
    { emptyBlock with transactions := [coinbase 28 recipientScript []] } 900).2 with
  | .unsupported .nu7 => true
  | _ => false
#guard (checks 29 { coinbase 29 recipientScript [] with
  version := 5, versionGroupId := 0x26a7270a, expiryHeight := 29,
  consensusBranchId := some (branchId .nu6_2), authDigest := some 9,
  orchard := some outputOnly }).toOption.isSome

#guard (checks 13 { coinbase 13 recipientScript [] with expiryHeight := 13 }).toOption.isSome
#guard (checks 13 { coinbase 13 recipientScript [] with
  version := 5, versionGroupId := 0x26a7270a, expiryHeight := 13,
  consensusBranchId := some (branchId .nu5), authDigest := some 9 }).toOption.isSome
#guard rejection (checks 13 (coinbase 13 recipientScript [])) == some .timing

private def candidate (height : Nat) (headerRoot : Hash32) (script : ByteArray) (notes : List Hash32 := []) : Block :=
  { emptyBlock with parentHash := 1, commitment := headerRoot, transactions := [coinbase height script notes] }

private def timingParent : State :=
  let s := parent 9
  let c := s.profile.consensus
  { s with profile := { s.profile with consensus :=
    { c with exceptions := { c.exceptions with localFutureSeconds := 10 } } } }

private def medianLimitedParent : State :=
  let s := parent 9
  let c := s.profile.consensus
  { s with profile := { s.profile with consensus :=
    { c with exceptions := { c.exceptions with mtpFutureFirstHeight := some 0, mtpFutureSeconds := 100 } } } }

private def headerFailure (s : State) (b : Block) (now : Nat) : Option RuleError :=
  match headerChecks s b now with
  | .error e => some e
  | .ok () => none

-- The same block becomes eligible at the allowance boundary without changing its source.
#guard headerFailure timingParent (candidate 9 0 recipientScript) 889 == some .localFuture
#guard headerFailure timingParent (candidate 9 0 recipientScript) 890 == none
#guard headerFailure (parent 9) (candidate 9 0 recipientScript) 899 == some .localFuture
#guard headerFailure (parent 9) (candidate 9 0 recipientScript) 900 == none
#guard (match workerPrepare (.ready (parent 9) none) (candidate 9 0 recipientScript) 899 with
  | (.ready unchanged none, .operational "local-future") =>
    unchanged.height == (parent 9).height && unchanged.tip == (parent 9).tip
  | _ => false)
-- Median-time and difficulty failures remain permanent once their guard is reached.
#guard headerFailure (parent 9) { candidate 9 0 recipientScript with time := 0 } 0 ==
  some (.rejected .prepare .headerTime)
#guard headerFailure medianLimitedParent (candidate 9 0 recipientScript) 0 ==
  some (.rejected .prepare .headerTime)
#guard headerFailure medianLimitedParent (candidate 9 0 recipientScript) 900 ==
  some (.rejected .prepare .headerTime)
#guard headerFailure (parent 9) { candidate 9 0 recipientScript with nBits := 0 } 900 ==
  some (.rejected .prepare .difficulty)

#guard (prepareBlock (parent 8) (candidate 8 0 ByteArray.empty [44]) 900).toOption.isNone
#guard ((prepareBlock (parent 9) (candidate 9 0 ByteArray.empty [44]) 900).toOption.map fun p =>
  p.jobs.any fun job => job.kind == .coinbaseRecovery) == some true
#guard (match prepareBlock (parent 9) (candidate 9 0 recipientScript) 900 with
  | .error (.rejected .prepare .founders) => true | _ => false)

private def complete (height : Nat) (commitment : Hash32) (epoch : Option History) (result : History)
    (script : ByteArray) (output : Option RecoveredOutput := none) : Except RejectReason State := do
  let before := parent height epoch
  let prepared ← (prepareBlock before (candidate height commitment script) 900).mapError (fun _ => .headerTime)
  let completion : Completion := {
    sigops := 0, sprout := before.sprout.current, sapling := before.sapling.current,
    orchard := before.orchard.current, trace := [], history := some result, recovered := output.toList }
  acceptPrepared prepared completion

private def handoffResult (commitment : Hash32) (postSwitch : History) (script : ByteArray) : Except RejectReason State :=
  complete 11 commitment (some prior) postSwitch script

-- Heartwood starts with a zero header commitment, while Canopy uses the old root
-- and schedules a fresh append rather than giving the provider the old epoch.
#guard (complete 9 0 none prior ByteArray.empty).toOption.isSome
#guard (match complete 9 prior.root none prior ByteArray.empty with
  | .error .commitment => true | _ => false)
#guard ((prepareBlock (parent 11 (some prior)) (candidate 11 prior.root recipientScript) 900).toOption.bind fun p =>
    p.jobs.find? (·.kind == .historyAppend)).map (·.history) == some none
#guard ((prepareBlock (parent 12 (some nextEpoch)) (candidate 12 nextEpoch.root recipientScript) 900).toOption.bind fun p =>
    p.jobs.find? (·.kind == .historyAppend)).map (·.history) == some (some nextEpoch)
#guard ((handoffResult prior.root nextEpoch recipientScript).toOption.bind (·.history)) == some nextEpoch
#guard (match handoffResult nextEpoch.root prior recipientScript with | .error .commitment => true | _ => false)
#guard (match handoffResult prior.root prior recipientScript with | .error .history => true | _ => false)
#guard (match handoffResult prior.root nextEpoch ByteArray.empty with | .error .funding => true | _ => false)

-- Off-chain recovery evidence cannot substitute the wrong plaintext revision.
#guard (match complete 11 prior.root (some prior) nextEpoch recipientScript (some ⟨0, ByteArray.empty, 0, 1⟩) with
  | .error .coinbase => true | _ => false)
#guard (complete 11 prior.root (some prior) nextEpoch recipientScript (some ⟨0, ByteArray.empty, 0, 2⟩)).toOption.isSome

private def nu5Block : Block :=
  { candidate 13 91 recipientScript with transactions :=
    [{ coinbase 13 recipientScript [] with expiryHeight := 13 }] }

private def nu5Prepared : Except RuleError Prepared :=
  prepareBlock (parent 13 (some nextEpoch)) nu5Block 900

-- A valid result carries the old epoch for the commitment but no old epoch
-- into the NU5 append. The two contexts must never be interchangeable.
#guard (nu5Prepared.toOption.bind fun p => p.jobs.find? (·.kind == .historyAuthCommitment)).map
  (·.history) == some (some nextEpoch)
#guard (nu5Prepared.toOption.bind fun p => p.jobs.find? (·.kind == .historyAppend)).map (·.history) ==
  some none

-- This interpretation exposes only the input fields of the final request. It
-- checks concrete ordered UTXO resolution; the separate gate checks BLAKE2b.
private def zip243Coordinates : Zcash.Primitives.Blake2b256.Interpretation := fun person bytes =>
  let coordinate (index : Fin 32) : UInt8 :=
    match index.val with
    | 0 => person.val[12]!
    | 1 => bytes[216]!
    | 2 => bytes[220]!
    | 3 => bytes[257]!
    | 4 => bytes[260]!
    | _ => 0
  ⟨⟨Array.ofFn coordinate⟩, by simp [ByteArray.size]⟩

private def v4SigningSource : ByteArray :=
  ⟨#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89, 2]⟩ ++
  ⟨Array.replicate 32 0x11⟩ ++ ⟨#[1, 0, 0, 0, 0, 0x21, 0, 0, 0]⟩ ++
  ⟨Array.replicate 32 0x22⟩ ++ ⟨#[2, 0, 0, 0, 0, 0x32, 0, 0, 0]⟩ ++
  ⟨Array.replicate 20 0⟩

private def v4SigningContexts : Bool :=
  match nu5Prepared, Zcash.Transaction.V4.decodeExact ⟨v4SigningSource, 0, v4SigningSource.size⟩ with
  | .ok prepared, .ok view =>
    match view.inputs with
    | [a, b] =>
      let aOut := a.previousOutput
      let bOut := b.previousOutput
      let dto := { v4 with inputs := [⟨aOut, 0x21, ByteArray.empty⟩, ⟨bOut, 0x32, ByteArray.empty⟩] }
      let both := (∅ : UtxoTable).insert bOut ⟨bOut, ⟨43, recipientScript⟩, 0, false, 4⟩
      let both := both.insert aOut ⟨aOut, ⟨31, recipientScript⟩, 0, false, 4⟩
      let selected index table :=
        V4SignatureDigest.transparentDigestAtSpend zip243Coordinates view prepared 0x83 index
          ⟨#[0x53, 0xab, 0x65]⟩ deployment.consensus 13 dto table
      let fields index := (selected index both).toOption.map (fun d => d.val.extract 0 5)
      fields 0 == some ⟨#[0xb4, 0x83, 0x11, 0x53, 31]⟩ &&
        fields 1 == some ⟨#[0xb4, 0x83, 0x22, 0x53, 43]⟩ &&
        (match selected 1 (both.erase bOut) with | .error (.spend .missingUtxo) => true | _ => false)
    | _ => false
  | _, _ => false

#guard v4SigningContexts

private def authReceipt (job : Job) : Receipt :=
  { job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [],
    proofs := 0, spendSignatures := 0, bindingSignatures := 0, blockCommitment := some 91 }

-- Mutations of each binding/result field must fail the same authorization
-- receipt check. These data test the checker, not the native hash algorithm.
#guard (nu5Prepared.toOption.any fun p =>
  (p.jobs.find? (·.kind == .historyAuthCommitment)).any fun job =>
    let current := authReceipt job
    successfulReceiptFor p job current &&
      !successfulReceiptFor p job { current with job := { job with history := none } } &&
      !successfulReceiptFor p job { current with job := { job with txIndex := 1 } } &&
      !successfulReceiptFor p job { current with job := { job with rawSha256 := 31 } } &&
      !successfulReceiptFor p job { current with blockCommitment := none } &&
      !successfulReceiptFor p job { current with orchardRoot := some 27 })

#guard (nu5Prepared.toOption.any fun p =>
  expectedCommitment p 0 (some nu5Block.commitment) &&
    !expectedCommitment p 0 (some nextEpoch.root) &&
    !expectedCommitment p 0 none)

private def nu5Epoch : History :=
  ⟨branchId .nu5, 1, 1, 55, #[⟨0, ⟨(List.replicate 253 0).toArray⟩⟩]⟩

#guard wellFormed { nu5Epoch with branchId := 0x4dec4df0 }
#guard !(wellFormed { prior with branchId := 0x4dec4df0 })

#guard (nu5Prepared.toOption.any fun p =>
  expectedHistory p nu5Epoch && !expectedHistory p nextEpoch &&
    !expectedHistory p { nu5Epoch with peaks := nextEpoch.peaks })

-- Missing coverage must leave the active parent and pending candidate unchanged.
#guard (nu5Prepared.toOption.any fun prepared =>
  let before := prepared.before
  match workerFinalize (.ready before (some prepared)) [] with
  | (.ready unchanged (some pending), .operational _) =>
    unchanged.tip == before.tip && unchanged.height == before.height && pending.block.hash == prepared.block.hash
  | _ => false)

end Tests.HistoricalPolicy
