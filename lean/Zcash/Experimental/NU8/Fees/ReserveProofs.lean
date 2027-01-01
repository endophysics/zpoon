module

public import Zcash.Experimental.NU8.Fees.ReserveExec
public import Zcash.Accounting.Historical.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Network.Historical Zcash.Accounting.Historical Zcash.Validation.Historical

theorem reserve_iff (co : Consensus) (height : Nat) (parent fees voluntary : Int) (r : Reserve) :
    reserve co height parent fees voluntary = some r ↔
      ReserveSource co height parent fees voluntary r := by
  unfold reserve ReserveSource
  cases h : checkedNsmTransition co.subsidy.maxMoney fees parent (nsmFractionNumerator co)
      (sourceNsmReissuanceActive co height) with
  | none =>
    have missing : ∀ b, ¬ SourceNsmTransition co.subsidy.maxMoney fees parent
        (nsmFractionNumerator co) (sourceNsmReissuanceActive co height) b := by
      intro b source
      have := (checkedNsmTransition_iff_source _ _ _ _ _ b).mpr source
      rw [h] at this
      contradiction
    simp [missing]
  | some b =>
    have source : SourceNsmTransition co.subsidy.maxMoney fees parent (nsmFractionNumerator co)
        (sourceNsmReissuanceActive co height) b :=
      (checkedNsmTransition_iff_source _ _ _ _ _ b).mp h
    have unique : ∀ b', SourceNsmTransition co.subsidy.maxMoney fees parent
        (nsmFractionNumerator co) (sourceNsmReissuanceActive co height) b' → b' = b := by
      intro b' hb
      have eq := (checkedNsmTransition_iff_source _ _ _ _ _ b').mpr hb
      rw [h] at eq
      exact (Option.some.inj eq).symm
    cases r with
    | mk scheduled subsidy base child =>
      simp only
      constructor
      · intro accepted
        split at accepted
        · simp_all
        · simp only [bind, Option.bind_some] at accepted
          split at accepted
          · simp_all
            rcases accepted with ⟨hs, hsub, hb, hc⟩
            subst b
            subst subsidy
            subst child
            simp_all
          · simp_all
      · rintro ⟨dep, hb, hs, hsr, hsub, hsubr, hu, hc, hcs, hcr⟩
        have : base = b := unique base hb
        subst base
        subst scheduled
        subst subsidy
        subst child
        simp [dep, hsr, hsubr, hu, hcs, hcr]

theorem ReserveSource.equations {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    r.subsidy = r.scheduled + r.base.additionalSubsidy ∧
    r.base.minerFees = fees - r.base.feeContribution ∧
    r.child = parent - r.base.additionalSubsidy + r.base.feeContribution + voluntary := by
  rcases a with ⟨_, ⟨_, base⟩, _, _, subsidy, _, _, child, _, _⟩
  rw [base] at subsidy child ⊢
  simp only [sourceNsmChange] at subsidy child ⊢
  exact ⟨subsidy, trivial, child⟩

/-- The extra total is bounded by the checked final reserve, not by an
additional independently imposed aggregate-removal rule. -/
theorem ReserveSource.voluntary_bound {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    voluntary ≤ co.subsidy.maxMoney := by
  rcases a with ⟨_, ⟨trace, base⟩, _, _, _, _, _, child, _, finalRange⟩
  have baseRange := trace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [base] at child
  simp only [sourceNsmChange] at child
  unfold NsmMoneyRange at baseRange finalRange
  omega

/-- Removing no value recovers the inherited checked reserve successor. -/
theorem ReserveSource.zero_reduction {co height parent fees r}
    (a : ReserveSource co height parent fees 0 r) : r.child = r.base.childReserve := by
  rcases a with ⟨_, _, _, _, _, _, _, child, _, _⟩
  simpa using child

/-- Neither current fees nor current voluntary removals select the payout. -/
theorem ReserveSource.additional_independent
    {co height parent fees₁ fees₂ voluntary₁ voluntary₂ r₁ r₂}
    (a : ReserveSource co height parent fees₁ voluntary₁ r₁)
    (b : ReserveSource co height parent fees₂ voluntary₂ r₂) :
    r₁.base.additionalSubsidy = r₂.base.additionalSubsidy := by
  rcases a with ⟨_, ⟨_, ha⟩, _⟩
  rcases b with ⟨_, ⟨_, hb⟩, _⟩
  rw [ha, hb]
  rfl

/-- The selected payout cannot exceed the already-materialized parent. -/
theorem ReserveSource.payout_bounds {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    0 ≤ r.base.additionalSubsidy ∧ r.base.additionalSubsidy ≤ parent := by
  rcases a with ⟨_, ⟨trace, base⟩, _⟩
  have parentNonnegative := trace.2.2.2.1.1
  have coefficient := trace.1.2
  rw [base]
  simp only [sourceNsmChange]
  refine ⟨nsmAdditionalSubsidy_nonnegative _ _ _ parentNonnegative, ?_⟩
  cases h : sourceNsmReissuanceActive co height with
  | false => simp [nsmAdditionalSubsidy, parentNonnegative]
  | true => exact nsmAdditionalSubsidy_le_parentReserve _ _ parentNonnegative coefficient

/-- A valid actual block reward establishes the fee-independent basis used
to select subsidy and funding before processing any transaction. -/
theorem ReserveSource.zeroFees {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    ∃ basis, ReserveSource co height parent 0 0 basis := by
  let m := co.subsidy.maxMoney
  let n := nsmFractionNumerator co
  let reissue := sourceNsmReissuanceActive co height
  let basis := sourceNsmChange 0 parent n reissue
  have bounds := a.payout_bounds
  obtain ⟨deployment,⟨trace,base⟩,scheduled,scheduledRange,subsidy,subsidyRange,_⟩ := a
  obtain ⟨params,active,_,parentMoney,_,_,_,_,_,additional,parentSigned,additionalSigned,debit,_,_,_⟩ :=
    trace
  have zeroMoney : NsmMoneyRange m 0 := ⟨Int.le_refl _,params.1⟩
  have zeroSigned : NsmSignedRange m 0 := by
    have max := params.1
    unfold NsmSignedRange
    omega
  have debitMoney : NsmMoneyRange m (parent - nsmAdditionalSubsidy parent n reissue) := by
    obtain ⟨nonnegative,leParent⟩ := bounds
    rw [base] at nonnegative leParent
    change 0 ≤ nsmAdditionalSubsidy parent n reissue at nonnegative
    change nsmAdditionalSubsidy parent n reissue ≤ parent at leParent
    obtain ⟨_,parentBound⟩ := parentMoney
    exact ⟨by omega,by omega⟩
  have child : basis.childReserve = parent - nsmAdditionalSubsidy parent n reissue := by
    simp [basis, sourceNsmChange, nsmFeeContribution]
  have zeroTrace : NsmCheckedTrace m 0 parent n reissue := by
    unfold NsmCheckedTrace
    simp only [show nsmFeeContribution 0 = 0 from rfl, show nsmMinerFees 0 = 0 from rfl, Int.add_zero]
    exact ⟨params,active,zeroMoney,parentMoney,zeroMoney,zeroSigned,zeroSigned,zeroSigned,
      zeroMoney,additional,parentSigned,additionalSigned,debit,zeroSigned,debit,debitMoney⟩
  refine ⟨⟨r.scheduled,r.subsidy,basis,basis.childReserve⟩,deployment,⟨zeroTrace,rfl⟩,
    scheduled,scheduledRange,?_,subsidyRange,Int.le_refl _,(Int.add_zero _).symm,?_,?_⟩
  · simpa only [basis, base, sourceNsmChange] using subsidy
  · simpa only [child] using debit
  · simpa only [child] using debitMoney

/-- Past the activation boundary the inherited interpretation does not inject
the activation seed a second time. -/
theorem ReserveSource.no_reseed {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    sourceNsmLogicalParentReserve co height parent = parent := by
  have dep := a.1
  unfold ReserveDeployment at dep
  unfold sourceNsmLogicalParentReserve
  cases hn : co.nu7 with
  | none => rfl
  | some params =>
    cases ha : co.activations.nu7 with
    | none => rfl
    | some activation =>
      simp only [hn, ha] at dep ⊢
      have ne : height ≠ activation := by omega
      simp [ne]

/-- The selected total is the inherited scheduled-plus-parent subsidy. -/
theorem ReserveSource.subsidy_agreement {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    r.subsidy = sourceTotalBlockSubsidy co height parent := by
  have dep := a.1
  have noSeed := a.no_reseed
  rcases a with ⟨_, ⟨_, base⟩, scheduled, _, subsidy, _⟩
  rw [subsidy, scheduled, base]
  unfold sourceTotalBlockSubsidy sourceAdditionalBlockSubsidy
  cases hn : co.nu7 with
  | none =>
    unfold ReserveDeployment at dep
    simp [hn] at dep
  | some params =>
    simp [noSeed, sourceNsmChange]

/-- The complete inherited NSM change is retained. -/
theorem ReserveSource.inherited_transition {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    checkedNsmTransition co.subsidy.maxMoney fees parent (nsmFractionNumerator co)
      (sourceNsmReissuanceActive co height) = some r.base :=
  (checkedNsmTransition_iff_source _ _ _ _ _ _).mpr a.2.1

/-- The wrapper agrees with the full historical checked reward computation. -/
theorem ReserveSource.inherited {co height parent fees voluntary r}
    (a : ReserveSource co height parent fees voluntary r) :
    checkedNsmAccounting (Zcash.Upgrades.Historical.rewardsAt co height) co height fees parent =
      some (r.subsidy, r.base) := by
  have dep := a.1
  have base := a.inherited_transition
  have scheduled := a.2.2.1
  have scheduledRange := a.2.2.2.1
  have total := a.2.2.2.2.1
  have totalRange := a.2.2.2.2.2.1
  have additionalRange := a.2.1.1.2.2.2.2.2.2.2.2.2.1
  unfold ReserveDeployment at dep
  cases hn : co.nu7 with
  | none => simp [hn] at dep
  | some params =>
    cases ha : co.activations.nu7 with
    | none => simp [hn, ha] at dep
    | some activation =>
      simp only [hn, ha] at dep
      have valid := dep.1
      have after := dep.2
      have reissue := nsm_reissuance_active_matches_source co height
      have scheduleEq := source_block_subsidy_matches co height
      have scheduleValid :
          nsmScheduleValid (Zcash.Upgrades.Historical.rewardsAt co height) co = true := by
        simp only [nsmScheduleValid, Zcash.Upgrades.Historical.rewardsAt, emissionAt,
          hn, ha, Option.isSome_some, ite_true, beq_self_eq_true, Bool.and_true, valid]
      have ne : height ≠ activation := by omega
      have additionalBase : NsmMoneyRange co.subsidy.maxMoney r.base.additionalSubsidy := by
        rw [a.2.1.2]
        exact additionalRange
      unfold checkedNsmAccounting
      simp only [scheduleValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn, ha,
        Nat.not_lt.mpr (Nat.le_of_lt after), ne]
      unfold checkedNsmResult
      rw [reissue, base, ← scheduleEq, ← scheduled]
      simp only [bind, Option.bind_some]
      unfold checkedAdd moneyRange
      rw [← total]
      simp [NsmMoneyRange] at scheduledRange additionalBase totalRange
      simp [scheduledRange, additionalBase, totalRange]

end Zcash.Experimental.NU8.Fees
