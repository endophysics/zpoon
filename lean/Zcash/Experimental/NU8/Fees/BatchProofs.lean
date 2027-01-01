module

public import Zcash.Experimental.NU8.Fees.BatchExec
public import Zcash.Experimental.NU8.Fees.LegacyProofs
public import Zcash.Experimental.NU8.Fees.ModernProofs
public import Zcash.Experimental.NU8.Fees.ReserveProofs
public import Zcash.Experimental.NU8.Zip219.BatchProofs
public import Zcash.Transaction.V7.Coinbase.Proofs
public import Zcash.Accounting.Historical.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical Zcash.Upgrades.Historical

private theorem step_ok (x : Except ε α) (f : α → Except ε β) (z : β) :
    (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x <;> simp [bind, Except.bind]

private theorem enforce_ok (p : Prop) [Decidable p] (e : ε) (u : Unit) :
    enforce p e = .ok u ↔ p := by cases u; by_cases h : p <;> simp [enforce,h]

private theorem need_ok (e : ε) (x : Option α) (y : α) :
    need e x = .ok y ↔ x = some y := by cases x <;> simp [need]

theorem mapError_success (x : Except ε α) (f : ε → δ) (a : α) :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

private theorem money_iff (co : Consensus) (x : Int) : moneyRange co x = true ↔ SourceMoney co x := by
  simp [moneyRange, SourceMoney]

private theorem modernAt_iff (c : Cursor) : modernAt c = true ↔ ModernAt c := by
  simp only [ModernAt, ← readLE_iff, modernAt]
  cases readLE 4 c with
  | error => simp [Except.toOption]
  | ok pair => rcases pair with ⟨w,n⟩; simp [Except.toOption]

theorem economic_iff (m v e) : economic m v = .ok e ↔ Economic m v e := by
  unfold economic Economic
  cases (v.join 1).effect with
  | none => cases e <;> simp
  | some pair =>
    rcases pair with ⟨i,l⟩
    cases e <;> simp [step_ok, need_ok, Coinbase.decode_iff, pure, Except.pure]

theorem readDetail_iff (co h x d) : readDetail co h x = .ok d ↔ Readback co h x d := by
  unfold readDetail
  split <;> rename_i tag <;> cases d <;>
    simp [step_ok, enforce_ok, need_ok, declare7_iff, bind7_iff, economic_iff, legacy_iff,
      Zip219.inspectOne_iff, Readback, ← modernAt_iff, tag, pure, Except.pure, and_assoc]
  · constructor
    · rintro ⟨_,a,b,_,c,_,d,rfl,rfl,rfl⟩; exact ⟨a,b,c,d⟩
    · rintro ⟨a,b,c,d⟩; exact ⟨_,a,b,_,c,_,d,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨_,a,w,b,c,rfl⟩; exact ⟨a,w,b,c⟩
    · rintro ⟨a,w,b,c⟩; exact ⟨_,a,w,b,c,rfl⟩

theorem inspect_iff (co h i x r) : inspect co h i x = .ok r ↔ At co h i x r := by
  rcases r with ⟨y,d⟩
  simp [inspect, step_ok, enforce_ok, readDetail_iff, At, pure, Except.pure]
  grind

theorem readRows_iff (co h i xs rs) : readRows co h i xs = .ok rs ↔ Ordered co h i xs rs := by
  induction xs generalizing i rs with
  | nil =>
    constructor
    · intro a; cases a; exact .nil _
    · intro a; cases a; rfl
  | cons x xs ih =>
    have step : readRows co h i (x :: xs) = (do
        let r ← inspect co h i x
        let rs ← readRows co h (i+1) xs
        return r :: rs) := by simp [readRows,List.zipIdx_cons,List.mapM_cons]
    simp only [step, step_ok, inspect_iff, ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨r,a,rest,b,rfl⟩; exact .cons a b
    · intro a; cases a with | cons a b => exact ⟨_,a,_,b,rfl⟩

theorem prepare_iff (co h xs t) : prepare co h xs = .ok t ↔ Ordered co h 0 xs t.rows := by
  simp only [prepare, step_ok, readRows_iff]
  constructor
  · rintro ⟨rs,a,v⟩
    cases rs with
    | nil => contradiction
    | cons r rs => cases v; exact a
  · rcases t with ⟨r,rs⟩; exact fun h => ⟨_, h, rfl⟩

theorem pools_iff (co b) : poolsOk co b = true ↔ InRange co b := by
  simp [poolsOk, InRange, money_iff, and_assoc]

private theorem issued_iff (co b) : issuedOk co b = true ↔ IssuedRange co b := by
  simp [issuedOk, IssuedRange, pools_iff, money_iff, and_assoc]

theorem blockDeltas_iff (co) (change : α → Deltas) (b rs last) :
    blockDeltas co change b rs = some last ↔ SignedSteps co b (rs.map change) last := by
  induction rs generalizing b with
  | nil =>
    constructor
    · intro e; cases e; exact .nil _
    · intro s; cases s; rfl
  | cons x xs ih =>
    simp only [blockDeltas, List.map_cons]
    constructor
    · split
      · rename_i h
        exact fun rest => .next ((sourceSignedPoolAmounts_neg_iff ..).mpr
          ((signedPoolAmounts_source ..).mp h)) ((ih _).mp rest)
      · intro e; contradiction
    · intro s
      cases s with
      | next h rest =>
        rw [ite_eq_left ((signedPoolAmounts_source ..).mpr ((sourceSignedPoolAmounts_neg_iff ..).mp h))]
        exact (ih _).mpr rest

theorem poolLoop_iff (co) (change : α → Deltas) (b rs last) :
    poolLoop co change b rs = some last ↔ Installed co b (rs.map change) last := by
  simp only [poolLoop, Option.map_eq_some_iff, blockDeltas_iff, Installed]

theorem Installed.sum {co before changes after} (h : Installed co before changes after) :
    after = before.add (Deltas.sum changes) := by
  have aux {d ds last} (steps : SignedSteps co d ds last) : last = d.add (Deltas.sum ds) := by
    induction steps with
    | nil => exact (Deltas.add_zero _).symm
    | next _ _ ih => rw [ih, Deltas.add_assoc]; rfl
  obtain ⟨d,steps,rfl⟩ := h
  rw [aux steps, Deltas.zero_add]

theorem settleBy_iff (co b f) (change : α → Deltas) (rs : List α) (out : Balances) :
    settleBy co b f change rs = some out ↔
      IssuedRange co b ∧ poolLoop co change b.physical rs = some out.physical ∧
      out.deferred = b.deferred + credit f.deposits 0 ∧
      out.fdldf = b.fdldf + credit f.deposits 1 ∧
      f.total = credit f.deposits 0 + credit f.deposits 1 ∧ IssuedRange co out := by
  unfold settleBy
  dsimp only
  by_cases a : issuedOk co b = true
  · simp only [a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨p,steps,accepted⟩
      split at accepted
      · rename_i h; cases accepted
        exact ⟨(issued_iff ..).mp a,steps,rfl,rfl,h.1,(issued_iff ..).mp h.2⟩
      · contradiction
    · rcases out with ⟨p,d,o⟩
      rintro ⟨_,steps,hd,ho,exactD,finalRange⟩
      change d = _ at hd; change o = _ at ho
      subst d; subst o
      exact ⟨p,steps,ite_eq_left ⟨exactD,(issued_iff ..).mpr finalRange⟩⟩
  · simp [← issued_iff, a]

theorem settle_iff (co b f rs out) : settle co b f rs = some out ↔ Settlement co b f rs out := by
  simp only [settle, settleBy_iff, poolLoop_iff, Settlement, PoolSteps]

/-- The selected legacy domain is past the activation disbursement. Obtain the
same checked claim without replacing the inherited schedule by supplied deposits. -/
theorem oldClaim_iff {co h parent fees u r} (a : ReserveSource co h parent fees u r)
    (value : Int) (f : Funding) :
    oldClaim co h parent fees value f r = true ↔ LegacyTerms co h value f r := by
  let rules := rewardsAt co h
  let d := sourceDeferredContribution co h r.subsidy
  let n := Economics.sourceFuture co h r.subsidy
  have schedule : scheduledLockboxDisbursements co h = sourceScheduledLockboxDisbursements co h := rfl
  by_cases exactRule : rules.exactCoinbase = true
  · by_cases empty : scheduledLockboxDisbursements co h = []
    · have contribution : deferredContribution rules co h r.subsidy = d := rfl
      have choice : deferredNetChange rules co h r.subsidy = d := by
        simp [deferredNetChange, deferredDisbursement, empty, exactRule, contribution]
      have subRange : moneyRange co r.subsidy = true := (money_iff ..).mpr a.2.2.2.2.2.1
      have minerRange : moneyRange co r.base.minerFees = true := by
        apply (money_iff ..).mpr
        rw [a.2.1.2]; exact a.2.1.1.2.2.2.2.2.2.2.2.1
      have deferred : checkedDeferredNetChange rules co h r.subsidy =
          if signedMoneyRange co d then some d else none := by
        simp [checkedDeferredNetChange, contribution, exactRule, empty, checkedSubtractLockboxDisbursements]
      have claim : coinbaseClaim rules co h r.subsidy (value+n) r.base.minerFees =
          decide (value + n + d = r.subsidy + r.base.minerFees) := by
        simp [coinbaseClaim,exactRule,choice]
      have inherited := a.inherited
      dsimp only [rules] at deferred claim
      unfold oldClaim LegacyTerms
      have exact' : (rewardsAt co h).exactCoinbase = true := exactRule
      have act' : sourceActiveAt co.activations.nu6 h = true := exactRule
      have support : SourceMoney co d → signedMoneyRange co d = true := by
        simp [SourceMoney,signedMoneyRange]; omega
      simp only [Economics.future_eq, show Economics.sourceFuture co h r.subsidy = n from rfl,
        act', ← schedule, exact', empty, checkedCoinbaseClaimAndDelta, inherited,
        bind, Option.bind, deferred, claim, List.isEmpty_nil, Bool.true_and, true_and,
        checkedSignedAdd, checkedAdd, subRange, minerRange]
      by_cases ds : signedMoneyRange co d = true
      · simp only [ds, Bool.and_true, ↓reduceIte]
        by_cases sv : signedMoneyRange co (value+n) = true <;>
          by_cases sa : signedMoneyRange co (value+n+d) = true <;>
          by_cases sm : moneyRange co (r.subsidy+r.base.minerFees) = true <;>
          simp [sv,sa,sm,← money_iff, show ∀ v, SourceSignedMoney co v ↔ signedMoneyRange co v = true
            from fun v => by simp [SourceSignedMoney,signedMoneyRange],
            show sourceDeferredContribution co h r.subsidy = d from rfl, and_comm,
            and_left_comm, and_assoc]
      · have bad : ¬ SourceMoney co (sourceDeferredContribution co h r.subsidy) := mt support ds
        simp [ds,bad]
    · have notEmpty : (scheduledLockboxDisbursements co h).isEmpty = false := by
        cases e : scheduledLockboxDisbursements co h <;> simp_all
      simp [oldClaim, LegacyTerms, ← schedule, empty, notEmpty]
  · have no : (rewardsAt co h).exactCoinbase = false := Bool.eq_false_iff.mpr exactRule
    have off : sourceActiveAt co.activations.nu6 h = false := no
    simp [oldClaim, LegacyTerms, no, off]

theorem LegacyTerms.claim {co h value f r} (terms : LegacyTerms co h value f r) :
    value + f.total = r.subsidy + r.base.minerFees := by
  obtain ⟨_,_,_,_,_,ds,_,_,_,_,eq⟩ := terms
  unfold Funding.total
  rw [ds]
  unfold Economics.deposits
  split <;> split <;> simp only [List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] <;> omega

theorem entitlement_iff {co h parent fees u r} (a : ReserveSource co h parent fees u r)
    (f : Funding) (d : Detail) :
    entitlement co h parent fees f r d = .ok () ↔ Entitled co h f fees r d := by
  cases d with
  | old l => exact (enforce_ok ..).trans (oldClaim_iff a _ _)
  | modern v p b => cases b <;>
    simp [entitlement, Entitled, step_ok, enforce_ok, money_iff]

theorem selectFunding_iff (p k scope f) : selectFunding p k scope = .ok f ↔
    Zip219.Context p k.candidate true ∧ Selected p k ∧ scope = .feesAndFields f ∧ f.cut = k := by
  rw [← Zip219.resolve_iff]
  unfold selectFunding
  cases Zip219.resolve p k.candidate with
  | error e => cases e <;> simp
  | ok active => cases active <;> cases scope <;> simp <;> split <;> grind

theorem analyze_iff (p base scope xs q) : analyze p base scope xs = .ok q ↔ Component p base scope xs q := by
  simp only [analyze, step_ok, mapError_success, selectFunding_iff, prepare_iff, need_ok, reserve_iff,
    enforce_ok, settle_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨f,⟨ct,se,sc,k⟩,t,ordered,r,a,_,sub,⟨⟩,claim,out,settled,rfl⟩
    exact ⟨ct,se,sc,k,rfl,ordered,a,sub,(entitlement_iff a ..).mp claim,settled⟩
  · rcases q with ⟨base',f,t,r,out⟩
    rintro ⟨ct,se,sc,k,eq,ordered,a,sub,claim,settled⟩
    change base' = base at eq; subst base'
    exact ⟨f,⟨ct,se,sc,k⟩,t,ordered,r,a,(),sub,(),(entitlement_iff a ..).mpr claim,out,settled,rfl⟩

theorem submit_iff (p base scope xs q) : (submit p base scope xs).2 = .ok q ↔
    Component p base scope xs q := analyze_iff ..

theorem failure_preserves {p base scope xs e} (failure : (submit p base scope xs).2 = .error e)
    (next : Scope) (ys : List Input) :
    submit p base scope xs = (base, .error e) ∧
    submit p (submit p base scope xs).1 next ys = submit p base next ys := by
  exact ⟨Prod.ext rfl failure, rfl⟩

end Zcash.Experimental.NU8.Fees
