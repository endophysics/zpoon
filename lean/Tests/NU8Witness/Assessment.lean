module

public import Tests.NU8Witness.Resolution

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical
open Zcash.Accounting.Historical Zcash.Accounting.PoolEffects

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coinbaseAmounts (b : Bool) :
    Coins.RowSource profile.consensus (cbResolved b) (economicRow (cbResolved b) true) := by
  have amounts : Fees.LegacyAmounts profile.consensus (.v5 (V5Projection.fields (cb b))) [] 0 := by
    cases b <;> exact ⟨rfl,rfl,rfl,reward,rfl,rfl,rfl⟩
  have allowed : Zip219.Permitted true (Coins.legacyFacts (.v5 (V5Projection.fields (cb b)))) := by
    cases b <;> exact fun _ => ⟨Int.le_refl _, fun _ => rfl⟩
  cases b
  · exact .old (r := cbResolved false) (ps := []) rfl trivial amounts allowed
  · exact .old (r := cbResolved true) (ps := []) rfl trivial amounts allowed

private theorem spendAmounts :
    Coins.RowSource profile.consensus spendResolved (economicRow spendResolved false) := by
  let prev : Fees.Previous := ⟨donor.point.hash.toWireBytes,0,7,ByteArray.mk #[81],490⟩
  refine .old (r := spendResolved) (b := .v5 (V5Projection.fields spend)) (ps := [prev]) (fee := 0)
    rfl ⟨⟨⟨7,ByteArray.mk #[81]⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,trivial⟩ ?_ ?_
  · exact ⟨7,0,7,7,rfl,rfl,rfl,rfl,by decide,rfl,by unfold SourceMoney; decide⟩
  · exact fun _ => ⟨by decide, fun h => nomatch h⟩

private theorem installed (b : Bool) :
    Coins.EconomicSettlement profile.consensus (economics b).parent.balances
      (economics b).funding (economics b).rows (economics b).after := by
  have signed : SourceSignedPoolAmounts profile.consensus (-reward) 0 0 0 0 := by
    unfold SourceSignedPoolAmounts SourceSignedMoney
    decide +kernel
  cases b <;>
    refine ⟨?_,⟨⟨reward,0,0,0,0⟩,?_,rfl⟩,rfl,rfl,rfl,?_⟩
  all_goals
    first
    | exact .next signed (.nil _)
    | exact .next signed (.next signed (.nil _))
    | unfold Fees.IssuedRange Fees.InRange SourceMoney
      decide +kernel

private theorem reserveAmounts (b : Bool) :
    Fees.ReserveSource profile.consensus (height b) 0 0 0 (economics b).change := by
  have deploy : Fees.ReserveDeployment profile.consensus (height b) := by
    cases b <;> decide
  have enabled : NsmReissuanceDomain (nsmFractionNumerator profile.consensus)
      (sourceNsmReissuanceActive profile.consensus (height b)) := by
    cases b <;> decide
  have money : NsmMoneyRange profile.consensus.subsidy.maxMoney 0 := by decide
  have signed : NsmSignedRange profile.consensus.subsidy.maxMoney 0 := by decide
  have rewardRange : NsmMoneyRange profile.consensus.subsidy.maxMoney reward := by decide
  have scheduled : reward = sourceBlockSubsidy profile.consensus (height b) := by cases b <;> rfl
  refine ⟨deploy,⟨?_,?_⟩,scheduled,rewardRange,rfl,rewardRange,by decide,rfl,signed,money⟩
  · simp only [NsmCheckedTrace, nsmAdditionalSubsidy_zero_reserve, nsmMinerFees,
      show nsmFeeContribution 0 = 0 from rfl, Int.sub_zero, Int.add_zero]
    exact ⟨by decide,enabled,money,money,money,signed,signed,signed,money,money,signed,signed,
      signed,signed,signed,money⟩
  · simp [economics, sourceNsmChange, nsmAdditionalSubsidy_zero_reserve,
      show nsmFeeContribution 0 = 0 from rfl]

private theorem entitled (b : Bool) :
    Fees.LegacyTerms profile.consensus (height b) reward (economics b).funding (economics b).change := by
  cases b <;> (unfold Fees.LegacyTerms SourceMoney SourceSignedMoney; decide +kernel)

/-- Linear settlement of the two original blocks from their source operands,
not an arithmetic checker result or a prepared candidate. -/
theorem assessment (book : Book) (b : Bool) :
    let q := Authorization.normalize (resolutionRequest (job book b) (flight b) (block b))
    Coins.AssessmentSource (flight b).context.profile q.parent.economics
      (proposal b).economics.funding (proposal b).rows (proposal b).economics := by
  have settle := installed b
  cases b
  · exact ⟨rfl,rfl,.cons (coinbaseAmounts false) .nil,_,[],rfl,reserveAmounts false,rfl,entitled false,settle⟩
  · exact ⟨rfl,rfl,.cons (coinbaseAmounts true) (.cons spendAmounts .nil),_,[_],rfl,
      reserveAmounts true,rfl,entitled true,settle⟩

end Tests.NU8Witness
