module

import all Zcash.Header.Historical.WindowAgreement
import all Zcash.Experimental.NU8.Fees.GrossDomain
import Tests.HistoricalDifficultyMutationFixtures
import Zcash.Experimental.NU8.Fees.BatchExec

#check Zcash.Header.Historical.nu7_full_window
#print axioms Zcash.Header.Historical.nu7_full_window
#check Zcash.Experimental.NU8.Fees.ordinary_gross_of_funded
#print axioms Zcash.Experimental.NU8.Fees.ordinary_gross_of_funded

namespace Tests.ModernConformance
open Zcash.Header.Historical Tests.HistoricalDifficultyMutationFixtures

private def atBoundary : DifficultyContext :=
  ⟨112, List.replicate 113 olderHeader, 120_000⟩
private def beforeBoundary : DifficultyContext :=
  ⟨111, List.replicate 112 olderHeader, 120_000⟩
private def shortBoundary : DifficultyContext :=
  ⟨112, List.replicate 112 olderHeader, 120_000⟩

example : sourceNu7ActiveAt (nu7DifficultyConsensus 113) (atBoundary.parentHeight + 1) = true := by decide
example : atBoundary.WellSized := by unfold DifficultyContext.WellSized; decide
example : 113 ≤ atBoundary.parentHeight + 1 := by decide

example :
    atBoundary.ancestors.length =
      averagingWindowAt (nu7DifficultyConsensus 113) (atBoundary.parentHeight + 1) + medianTimeWindow ∧
    (SourceDifficultyLimit (nu7DifficultyConsensus 113) atBoundary ↔
      (nu7DifficultyConsensus 113).pow.noRetargeting = true ∨
        SourceMinimumDifficultyGap (nu7DifficultyConsensus 113) atBoundary) :=
  nu7_full_window _ _ (by decide) (by decide) (by unfold DifficultyContext.WellSized; decide)

example : beforeBoundary.WellSized ∧ ¬ 113 ≤ beforeBoundary.parentHeight + 1 := by
  unfold DifficultyContext.WellSized; decide
example : ¬ shortBoundary.WellSized := by unfold DifficultyContext.WellSized; decide
example : sourceNu7ActiveAt (nu7DifficultyConsensus 114) (atBoundary.parentHeight + 1) = false := by decide

open Zcash.Experimental.NU8.Fees Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical

-- One structurally encoded Sapling spend, with a two-unit release paying a
-- one-unit fee and one-unit removal. This is not an authorization claim.
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def raw : ByteArray :=
  ⟨#[7,0,0,128,32,163,135,135,91,22,165,55,0,0,0,0,
      3,2,0,2,0,0,0,0,0,0,0,5,0,255,255,255,255,255,255,255,255,
      6,0,255,255,255,255,255,255,255,255,1,2,0,98,1]⟩ ++
    zeros 96 ++ ⟨#[0,1,2,0,253,100,1]⟩ ++ zeros 224 ++
    ⟨#[1,0]⟩ ++ zeros 64 ++ ⟨#[1,0]⟩ ++ zeros 64

private def input : Input := ⟨1, ⟨raw, 0, raw.size⟩, []⟩
private def funded : Balances := ⟨⟨0,0,2,0,0⟩,0,0⟩
private def unfunded : Balances := ⟨⟨0,0,0,0,0⟩,0,0⟩

private def parsedGood : Except String Detail → Prop
  | .ok (.modern v p _) => isCB7 v = false ∧ ownedBalance p.sapling = 2 ∧
      InRange difficultyConsensus (funded.physical.add (flows7 p).deltas) ∧
      ¬ InRange difficultyConsensus (unfunded.physical.add (flows7 p).deltas)
  | _ => False

private instance (r : Except String Detail) : Decidable (parsedGood r) := by
  cases r with
  | error e => exact isFalse id
  | ok d =>
    cases d with
    | old l => exact isFalse id
    | modern v p e =>
      unfold parsedGood InRange SourceMoney
      infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem funded_sapling_witness : ∃ v p e,
    Readback difficultyConsensus 113 input (.modern v p e) ∧ isCB7 v = false ∧
    ownedBalance p.sapling = 2 ∧ IssuedRange difficultyConsensus funded ∧
    InRange difficultyConsensus (funded.physical.add (flows7 p).deltas) ∧
    ¬ InRange difficultyConsensus (unfunded.physical.add (flows7 p).deltas) ∧
    SourceMoney difficultyConsensus (gross Flow.release (.modern v p e)) ∧
    SourceMoney difficultyConsensus (gross Flow.deposit (.modern v p e)) := by
  let result := readDetail difficultyConsensus 113 input
  have found : ∃ v p e, result = .ok (.modern v p e) ∧ isCB7 v = false ∧
      ownedBalance p.sapling = 2 ∧
      InRange difficultyConsensus (funded.physical.add (flows7 p).deltas) ∧
      ¬ InRange difficultyConsensus (unfunded.physical.add (flows7 p).deltas) := by
    unfold result
    generalize h : readDetail difficultyConsensus 113 input = r
    have good : parsedGood r := by
      rw [← h]
      decide +kernel
    cases r with
    | error err => exact False.elim good
    | ok detail =>
      cases detail with
      | old l => exact False.elim good
      | modern v p e => exact ⟨v,p,e,rfl,good⟩
  obtain ⟨v,p,e,parsed,ordinary,balance,after,underflow⟩ := found
  have wire : Readback difficultyConsensus 113 input (.modern v p e) :=
    (readDetail_iff ..).mp parsed
  have parent : IssuedRange difficultyConsensus funded := by
    unfold IssuedRange InRange SourceMoney Balances.issued funded
    decide
  exact ⟨v,p,e,wire,ordinary,balance,parent,after,underflow,
    ordinary_gross_of_funded wire ordinary parent after⟩

#print axioms funded_sapling_witness

end Tests.ModernConformance
