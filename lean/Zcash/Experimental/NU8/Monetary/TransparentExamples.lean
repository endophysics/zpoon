module

import Zcash.Experimental.NU8.Monetary.Embedding
import Zcash.Experimental.NU8.Monetary.Economics

namespace Zcash.Experimental.NU8.Monetary.TransparentExamples
open Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Accounting.Historical
open Zcash.Accounting.PoolEffects

private def skipped : Coins.Payload := .legacy ⟨7, ⟨#[0x6a,0x51]⟩⟩
private def legacy : Coins.Payload := .legacy ⟨11, ⟨#[0x51,0x6a]⟩⟩
private def pq : Coins.Payload := .pq ⟨13, 0, 1, 21⟩

-- A repeated skipped amount is counted twice. OP_RETURN in the second
-- byte does not exclude the legacy entry, and the PQ coin keeps slot 3.
example (f : Coins.Frame) :
    let source := [skipped,legacy,skipped,pq]
    let installed := Coins.install 42 {f with txid := 9} 0 source ∅
    skippedPayloadValue source = 14 ∧
      installed.toOption.map (fun t =>
        (typedEntriesValue (Acceptance.retainedEntries t),
          t.toList.map fun e => (e.1.index, e.2.payload.kind))) =
        some (24, [(1,.legacy),(3,.pq)]) := by
  exact ⟨rfl,rfl⟩

private def earlyCoin : Utxo := ⟨⟨7,4⟩, ⟨11, ByteArray.empty⟩, 40, true, 5⟩
private def laterCoin : Utxo := ⟨⟨8,2⟩, ⟨13, ByteArray.empty⟩, 41, false, 6⟩

-- Lift the actual historical keys, version, coinbase flag and height, even
-- for the recent coinbase output. The public balance is deliberately distinct.
example (base : State) :
    let table := (∅ : UtxoTable).insert laterCoin.point laterCoin
    let old := {base with
      utxos := table.insert earlyCoin.point earlyCoin
      transparentValueBalance := 38}
    let before := Acceptance.embed old
    typedCoinValue before = 24 ∧ transparentDiscrepancy before = 14 ∧
      before.entries = [(earlyCoin.point, Coins.embedLegacy earlyCoin),
        (laterCoin.point, Coins.embedLegacy laterCoin)] := by
  exact ⟨rfl,rfl,rfl⟩

private def atHeight (base : State) (height : Nat) (reserve : Int) : State :=
  let co := {base.profile.consensus with
    nu7 := some ⟨43, 117⟩
    activations := {base.profile.consensus.activations with nu7 := some 101, nu8 := some 125}}
  {base with
    height := height
    nsmValueBalance := reserve
    deferredValueBalance := 7
    profile := {base.profile with consensus := co}}

-- The arbitrary historical cut at the NU7 logical predecessor is not yet a
-- stored seed. The NU8 predecessor inherits the later reserve after spending
-- part of that seed, and opens only the separate FDLDF coordinate at zero.
example (base : State) :
    let logical := atHeight base 100 0
    let atSeed := atHeight base 101 43
    let atNu8 := atHeight base 124 31
    logical.logicalNsmValueBalance = 43 ∧ logical.nsmValueBalance = 0 ∧
      storedNsmSeedCredit logical.profile.consensus logical.height = 0 ∧
      storedNsmSeedCredit atSeed.profile.consensus atSeed.height = 43 ∧
      storedNsmSeedCredit atNu8.profile.consensus atNu8.height = 43 ∧
      storedNsmSeedCredit atNu8.profile.consensus (atNu8.height + 1) = 43 ∧
      (Acceptance.embed atNu8).reserve = 31 ∧
      sourceNsmLogicalParentReserve atNu8.profile.consensus (atNu8.height + 1) 31 = 31 ∧
      (Acceptance.embed atNu8).deferredValueBalance = 7 ∧ (Acceptance.embed atNu8).fdldf = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def coinbaseContribution (sample : Coins.EconomicRow) (paid : Int) : Coins.EconomicRow :=
  let flows := {Contributions.empty with transparent := ⟨0, paid⟩}
  {sample with detail := .old ⟨5, true, 0, flows⟩, flows := flows}

-- Both lockboxes are independent credits and count towards the exact claim.
-- Sending one unit less to the miner would produce one unit of claim loss.
example (p : Coins.EconomicProposal) (sample : Coins.EconomicRow) :
    let settled := {p with
      funding := {p.funding with deposits := Economics.deposits 7 11}
      change := {p.change with subsidy := 30, base := {p.change.base with minerFees := 2}}
      rows := [coinbaseContribution sample 14]}
    Fees.credit settled.funding.deposits 0 = 7 ∧ Fees.credit settled.funding.deposits 1 = 11 ∧
      claimLoss settled = 0 ∧ claimLoss {settled with rows := [coinbaseContribution sample 13]} = 1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Zcash.Experimental.NU8.Monetary.TransparentExamples
