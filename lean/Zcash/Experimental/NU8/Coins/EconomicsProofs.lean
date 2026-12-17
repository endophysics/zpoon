module

public import Zcash.Experimental.NU8.Coins.EconomicsExec
public import Zcash.Experimental.NU8.Fees.BatchProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical Zcash.Transaction.V7 Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical

theorem previousCoins_iff (cs : List Coin) (ps : List Fees.Previous) :
    PreviousCoins cs ps ↔ previous cs = ps ∧ ps.length = cs.length := by
  induction cs generalizing ps with
  | nil => cases ps <;> simp [PreviousCoins, previous]
  | cons c cs ih =>
    cases payload : c.payload with
    | legacy o =>
      cases ps with
      | nil => simp [PreviousCoins, previous, payload]
      | cons p ps =>
        simp only [previous, List.filterMap_cons, payload]
        change ((∃ out, c.payload = .legacy out ∧ _ ) ∧ PreviousCoins cs ps) ↔
          (⟨c.point.hash.toWireBytes,c.point.index.toNat,o.value,o.scriptPubKey,c.created⟩ ::
            previous cs = p :: ps) ∧ (p :: ps).length = (c :: cs).length
        simp only [List.cons.injEq, List.length_cons, Nat.succ.injEq]
        rw [ih]
        constructor
        · rintro ⟨⟨out,eq,tx,idx,val,script,created⟩,rest,len⟩
          rw [payload] at eq
          cases eq
          cases p
          simp_all
        · rintro ⟨⟨same,rest⟩,len⟩
          cases p
          simp only [Fees.Previous.mk.injEq] at same
          obtain ⟨tx,idx,val,script,created⟩ := same
          exact ⟨⟨o,payload,tx.symm,idx.symm,val.symm,script.symm,created.symm⟩,rest,len⟩
    | pq o =>
      cases ps with
      | nil =>
        simp only [PreviousCoins, previous, List.filterMap_cons, payload, false_iff]
        change ¬ (previous cs = [] ∧ 0 = (c :: cs).length)
        simp
      | cons p ps =>
        simp only [previous, List.filterMap_cons, payload]
        change ((∃ out, c.payload = .legacy out ∧ _) ∧ PreviousCoins cs ps) ↔
          previous cs = p :: ps ∧ (p :: ps).length = (c :: cs).length
        constructor
        · rintro ⟨⟨out,eq,_⟩,_⟩
          rw [payload] at eq
          cases eq
        · rintro ⟨eq,len⟩
          have bound : (previous cs).length ≤ cs.length := List.length_filterMap_le ..
          have sizes := congrArg List.length eq
          simp only [List.length_cons] at len sizes
          omega

theorem previousCoins_values {cs : List Coin} {ps : List Fees.Previous}
    (h : PreviousCoins cs ps) :
    ps.map Fees.Previous.value = cs.map (fun c => c.payload.value) := by
  induction cs generalizing ps with
  | nil =>
    cases ps <;> simp_all [PreviousCoins]
  | cons c cs ih =>
    cases ps with
    | nil => simp [PreviousCoins] at h
    | cons p ps =>
      obtain ⟨⟨o,payload,_,_,value,_,_⟩,rest⟩ := h
      simp only [List.map_cons]
      rw [ih rest, value, payload]
      rfl

theorem legacy_readback_flow {co r b l flows}
    (body : r.frame.body = .old b)
    (h : EconomicReadback co r (.old l) flows) :
    flows.transparent = r.flow := by
  simp only [EconomicReadback, body] at h
  obtain ⟨ps,prev,_,_,_,flow,eq,_⟩ := h
  rw [eq,flow]
  have values := previousCoins_values prev
  simp only [Fees.LegacyBody.flows, Resolved.flow, Frame.outputs, body, List.map_map]
  simp only [values, Payload.value]
  cases b <;> rfl

/-- On the original parent-only legacy domain the stronger resolved readback
also satisfies the retained fee API, with no altered origin heights. -/
theorem legacy_readback_subset {co height r b l flows}
    (body : r.frame.body = .old b)
    (read : EconomicReadback co r (.old l) flows)
    (source : Fees.LegacyExact r.frame.request.source b)
    (matchParent : b.coinbase = true ∨
      Fees.PreviousMatches height b.inputs (previous r.spent))
    (unique : b.coinbase = true ∨
      (b.inputs.map Zcash.Validation.Historical.TxInput.point).Nodup) :
    Fees.LegacySource co height r.frame.request.source (previous r.spent) l := by
  simp only [EconomicReadback, body] at read
  obtain ⟨ps,prev,amounts,version,cb,flows,_,_⟩ := read
  obtain ⟨eq,_⟩ := (previousCoins_iff ..).mp prev
  subst ps
  exact ⟨b,source,matchParent,unique,amounts,version,cb,flows⟩

/-- The accounting readback retains both gross quantities even when they cancel. -/
theorem modern_readback_flow {co r e p cb flows v roots}
    (body : r.frame.body = .modern v roots)
    (h : EconomicReadback co r (.modern e p cb) flows) :
    flows.transparent.release = (r.spent.map fun c => c.payload.value).sum ∧
    flows.transparent.deposit = (r.frame.outputs.map Payload.value).sum ∧
    Fees.delta e 0 = flows.transparent.release - flows.transparent.deposit := by
  simp only [EconomicReadback, body] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,delta,_,flow⟩ := h
  rw [flow]
  exact ⟨rfl,rfl,delta⟩

theorem EconomicReadback.transparent {co r d flows} (h : EconomicReadback co r d flows) :
    flows.transparent = r.flow := by
  cases body : r.frame.body with
  | old b =>
    cases d with
    | old l => exact legacy_readback_flow body h
    | modern e p cb => simp [EconomicReadback, body] at h
  | modern v roots =>
    cases d with
    | old l => simp [EconomicReadback, body] at h
    | modern e p cb =>
      have ⟨ins,outs,_⟩ := modern_readback_flow body h
      cases hf : flows.transparent with
      | mk a b =>
        cases hr : r.flow with
        | mk c d =>
          simp only [hf] at ins outs
          have cin : (r.spent.map fun c => c.payload.value).sum = c := by
            simpa [Resolved.flow] using congrArg Flow.release hr
          have cout : (r.frame.outputs.map Payload.value).sum = d := by
            simpa [Resolved.flow] using congrArg Flow.deposit hr
          rw [cin] at ins
          rw [cout] at outs
          cases ins
          cases outs
          rfl

/-- The installed transparent pool moves in the opposite direction to the
serialized balancing value, without replacing gross flow by a net flow. -/
theorem modern_readback_delta {co r e p cb flows v roots}
    (body : r.frame.body = .modern v roots)
    (h : EconomicReadback co r (.modern e p cb) flows) :
    flows.deltas.transparent = -Fees.delta e 0 := by
  have t := modern_readback_flow body h
  simp only [Contributions.deltas, Coordinates.map, Flow.delta]
  omega

/-- A row accepted by the independent relation is associated with its exact
resolved occurrence and retains both gross-range checks. -/
theorem economicRows_head {co r rs x xs} (h : EconomicRows co (r :: rs) (x :: xs)) :
    x.resolved = r ∧ EconomicReadback co r x.detail x.flows ∧
    SourceMoney co (x.gross Flow.release) ∧ SourceMoney co (x.gross Flow.deposit) := by
  cases h with | cons a b c d _ => exact ⟨a,b,c,d⟩

/-- Settlement accounts for each physical row in order, rather than only
checking the net sum after cancellation. -/
theorem poolSteps_total {co b rs last} (h : EconomicPoolSteps co b rs last) :
    last.total = b.total + ((rs.map fun r => r.flows.deltas.total).sum) := by
  induction h with
  | nil => simp
  | next _ _ ih =>
    simp only [List.map_cons, List.sum_cons, Deltas.add_total] at ih ⊢
    omega

/-- An economic settlement changes issued supply by physical flow plus the
explicit, independently supplied deferred credits. -/
theorem settlement_transfer {co b f rs out} (h : EconomicSettlement co b f rs out) :
    out.issued - b.issued =
      (rs.map fun r => r.flows.deltas.total).sum + f.total := by
  obtain ⟨_,steps,hd,hf,credits,_⟩ := h
  have physical := poolSteps_total steps
  simp only [Fees.Balances.issued]
  rw [physical, hd, hf, credits]
  omega

theorem settlementRows_iff (co : Consensus) (b : Deltas) (rs : List EconomicRow) (out : Deltas) :
    Fees.poolLoop co EconomicRow.physical b rs = some out ↔ EconomicPoolSteps co b rs out := by
  induction rs generalizing b with
  | nil => constructor <;> intro h <;> cases h <;> constructor
  | cons r rs ih =>
    simp only [Fees.poolLoop]
    constructor
    · split
      · rename_i h; exact fun tail => .next ((Fees.pools_iff ..).mp h) ((ih _).mp tail)
      · intro h; contradiction
    · intro h
      cases h with
      | next range tail =>
        have fits : Fees.poolsOk co (b.add r.physical) = true := (Fees.pools_iff ..).mpr range
        rw [ite_eq_left fits]
        exact (ih _).mpr tail

theorem economicSettle_iff (co b f rs out) :
    Fees.settleBy co b f EconomicRow.physical rs = some out ↔ EconomicSettlement co b f rs out := by
  simp only [Fees.settleBy_iff, EconomicSettlement, settlementRows_iff]

private theorem step_ok (x : Except String α) (f : α → Except String β) (z : β) :
    (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x <;> simp [bind, Except.bind]

private theorem enforce_ok (p : Prop) [Decidable p] (e : String) (u : Unit) :
    Fees.enforce p e = .ok u ↔ p := by
  cases u
  by_cases h : p <;> simp [Fees.enforce,h]

private theorem need_ok (e : String) (x : Option α) (y : α) :
    Fees.need e x = .ok y ↔ x = some y := by
  cases x <;> simp [Fees.need]

theorem legacyAmounts_iff (co : Consensus) (b : Fees.LegacyBody)
    (ps : List Fees.Previous) (l : Fees.Legacy) :
    legacyAmounts co b ps = .ok l ↔ Fees.LegacyAmounts co b ps l.fee ∧
      l.version = b.version ∧ l.coinbase = b.coinbase ∧ l.flows = b.flows ps := by
  cases l with
  | mk version coinbase fee flows =>
    cases cb : b.coinbase with
    | false =>
      cases tiEq : sourceSumMoney co (ps.map Fees.Previous.value) with
      | none => simp [legacyAmounts, Fees.LegacyAmounts, cb, tiEq]
      | some ti =>
        cases siEq : Fees.legacyShieldedIn co b with
        | none => simp [legacyAmounts, Fees.LegacyAmounts, cb, tiEq, siEq]
        | some si =>
          cases voEq : Fees.legacyValueOut co b with
          | none => simp [legacyAmounts, Fees.LegacyAmounts, cb, tiEq, siEq, voEq]
          | some vo =>
            cases viEq : sourceCheckedAdd co ti si with
            | none => simp [legacyAmounts, Fees.LegacyAmounts, cb, tiEq, siEq, voEq, viEq]
            | some vi =>
              simp [legacyAmounts, Fees.LegacyAmounts, cb, tiEq, siEq, voEq, viEq, SourceMoney,
                and_assoc, and_left_comm, and_comm]
              split <;> simp_all [pure, Except.pure] <;> grind
    | true =>
      by_cases good : ps = [] ∧ b.noCoinbaseSpends = true
      · cases q : Fees.legacyCoinbaseValue co b <;>
        cases vo : Fees.legacyValueOut co b <;>
        cases si : Fees.legacyShieldedIn co b <;>
        simp [legacyAmounts, Fees.LegacyAmounts, cb, good, q, vo, si, Fees.enforce,
          bind, Except.bind, pure, Except.pure, and_assoc, and_left_comm, and_comm] <;>
          simp only [eq_comm, implies_true]
      · simp [legacyAmounts, Fees.LegacyAmounts, cb, good, Fees.enforce, bind, Except.bind]
        simp_all

theorem legacyResolved_iff (co : Consensus) (b : Fees.LegacyBody)
    (cs : List Coin) (l : Fees.Legacy) :
    legacyResolved co b cs = .ok l ↔ ∃ ps, PreviousCoins cs ps ∧
      Fees.LegacyAmounts co b ps l.fee ∧ l.version = b.version ∧
      l.coinbase = b.coinbase ∧ l.flows = b.flows ps := by
  simp only [legacyResolved, step_ok, enforce_ok, legacyAmounts_iff]
  constructor
  · rintro ⟨_,len,amounts,version,cb,flows⟩
    exact ⟨previous cs, (previousCoins_iff ..).mpr ⟨rfl,len⟩, amounts,version,cb,flows⟩
  · rintro ⟨ps,prev,amounts,version,cb,flows⟩
    obtain ⟨eq,len⟩ := (previousCoins_iff ..).mp prev
    subst ps
    exact ⟨(),len,amounts,version,cb,flows⟩

/-- The resolved legacy adapter is extensionally the retained parent-only
adapter when their actual previous outputs and old-domain premises coincide. -/
theorem legacyResolved_subset_iff (co : Consensus) (height : Nat) (b : Fees.LegacyBody)
    (cs : List Coin) (ps : List Fees.Previous) (l : Fees.Legacy)
    (prev : PreviousCoins cs ps)
    (matching : b.coinbase = true ∨ Fees.PreviousMatches height b.inputs ps)
    (unique : b.coinbase = true ∨
      (b.inputs.map Zcash.Validation.Historical.TxInput.point).Nodup) :
    legacyResolved co b cs = .ok l ↔ Fees.legacyBody co height b ps = .ok l := by
  rw [legacyResolved_iff, Fees.legacyBody_iff]
  obtain ⟨eq,len⟩ := (previousCoins_iff ..).mp prev
  constructor
  · rintro ⟨other,otherPrev,amounts,version,cb,flows⟩
    have same := ((previousCoins_iff ..).mp otherPrev).1
    have : other = ps := same.symm.trans eq
    subst other
    rw [eq] at amounts flows
    exact ⟨matching,unique,amounts,version,cb,flows⟩
  · rintro ⟨_,_,amounts,version,cb,flows⟩
    exact ⟨ps,prev,amounts,version,cb,flows⟩

theorem economicDetail_iff (co : Consensus) (r : Resolved) (d : Fees.Detail) :
    economicDetail co r = .ok d ↔ EconomicReadback co r d
      (match r.frame.body with
       | .old _ => d.flows
       | .modern v _ => modernFlows r v.shielded) := by
  cases body : r.frame.body with
  | old b =>
    cases d with
    | old l =>
      simp only [economicDetail, body, EconomicReadback, step_ok, legacyResolved_iff,
        enforce_ok, pure, Except.pure, Except.ok.injEq,
        Fees.Detail.flows]
      grind
    | modern e p cb =>
      simp [economicDetail, body, EconomicReadback, step_ok, pure, Except.pure]
  | modern v roots =>
    cases d with
    | old l =>
      cases hc : v.coinbase <;>
        simp [economicDetail, body, hc, step_ok, enforce_ok, EconomicReadback, pure, Except.pure]
    | modern e p cb =>
      cases hc : v.coinbase <;>
        simp only [economicDetail, body, hc, step_ok, enforce_ok, pure, Except.pure,
          Except.ok.injEq, EconomicReadback, modernFlows, Fees.checkFee7_iff,
          Fees.checkRemoval7_iff, Option.mem_def]
      all_goals grind

theorem economicRow_iff (co : Consensus) (r : Resolved) (x : EconomicRow) :
    economicRow co r = .ok x ↔ x.resolved = r ∧ EconomicReadback co r x.detail x.flows ∧
      SourceMoney co (x.gross Flow.release) ∧ SourceMoney co (x.gross Flow.deposit) := by
  rcases x with ⟨rx,d,flows⟩
  simp only [economicRow, step_ok, enforce_ok, pure, Except.pure, Except.ok.injEq,
    EconomicRow.mk.injEq, Bool.and_eq_true]
  simp only [economicDetail_iff]
  have money (i : Int) : moneyRange co i = true ↔ SourceMoney co i := by
    simp [moneyRange, SourceMoney]
  simp only [money]
  constructor
  · rintro ⟨detail,read,_,⟨ins,outs⟩,eqr,eqd,eqf⟩
    subst rx
    subst d
    subst flows
    exact ⟨rfl,read,ins,outs⟩
  · rintro ⟨eqr,read,ins,outs⟩
    subst rx
    cases body : r.frame.body with
    | old b =>
      cases d <;> simp only [EconomicReadback, body] at read
      case old l =>
        obtain ⟨ps,prev,amounts,version,cb,eq,flow,zip⟩ := read
        subst flows
        refine ⟨.old l, ?_, (),⟨ins,outs⟩,rfl,rfl,rfl⟩
        simp only [EconomicReadback, body, Fees.Detail.flows]
        exact ⟨ps,prev,amounts,version,cb,eq,True.intro,zip⟩
    | modern v roots =>
      cases d <;> simp only [EconomicReadback, body] at read
      case modern e p cb =>
        obtain ⟨eqe,eqp,eqc,reg,fee,rem,bal,linked,zip,range,dir,one,two,delta,shape,flow⟩ := read
        subst p
        subst flows
        refine ⟨.modern e v.shielded cb, ?_, (),⟨ins,outs⟩,rfl,rfl,rfl⟩
        simp only [EconomicReadback, body]
        exact ⟨eqe,True.intro,eqc,reg,fee,rem,bal,linked,zip,range,dir,one,two,delta,shape,rfl⟩

theorem economicRows_iff (co : Consensus) (rs : List Resolved) (xs : List EconomicRow) :
    rs.mapM (economicRow co) = .ok xs ↔ EconomicRows co rs xs := by
  induction rs generalizing xs with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons r rs ih =>
    simp only [List.mapM_cons, step_ok, economicRow_iff, ih,
      pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨x,⟨same,read,ins,outs⟩,rest,tail,rfl⟩
      exact .cons same read ins outs tail
    · intro h
      cases h with
      | cons same read ins outs tail =>
        exact ⟨_,⟨same,read,ins,outs⟩,_,tail,rfl⟩

/-- Successful assessment uses the inherited reserve and checked settlement
relations with the exact returned economic rows. -/
theorem assess_settlement {p base f rs q} (h : assess p base f rs = .ok q) :
    q.parent = base ∧ q.funding = f ∧
    ∃ first ordinary, q.rows = first :: ordinary ∧
      Fees.ReserveSource p.consensus base.cut.height base.reserve
        ((ordinary.map EconomicRow.paid).sum) q.removals q.change ∧
      f.subsidy = q.change.subsidy ∧
      Fees.Entitled p.consensus base.cut.height f ((ordinary.map EconomicRow.paid).sum)
        q.change first.detail ∧ EconomicSettlement p.consensus base.balances f q.rows q.after := by
  simp only [assess, step_ok] at h
  obtain ⟨rows, _, rest⟩ := h
  cases rows with
  | nil => simp at rest
  | cons first ordinary =>
    simp only [step_ok, need_ok, Fees.reserve_iff, enforce_ok, economicSettle_iff,
      pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨change, reserve, _, subsidy, _, claim, after, settled, eq⟩ := rest
    cases eq
    refine ⟨rfl,rfl,first,ordinary,rfl,?_,subsidy,?_,settled⟩
    · exact reserve
    · exact (Fees.entitlement_iff reserve ..).mp claim

theorem assess_issued_transfer {p base f rs q} (h : assess p base f rs = .ok q) :
    q.after.issued - base.balances.issued =
      (q.rows.map fun r => r.flows.deltas.total).sum + f.total := by
  obtain ⟨_,_,first,ordinary,rows,_,_,_,settled⟩ := assess_settlement h
  exact settlement_transfer settled

theorem assess_rows {p base f rs q} (h : assess p base f rs = .ok q) :
    rs.mapM (economicRow p.consensus) = .ok q.rows := by
  simp only [assess, step_ok] at h
  obtain ⟨rows, read, rest⟩ := h
  cases rows with
  | nil => simp at rest
  | cons first ordinary =>
    simp only [step_ok, need_ok, enforce_ok, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨change, _, _, _, _, _, after, _, eq⟩ := rest
    cases eq
    exact read

theorem assess_iff (p : Profile) (base : Fees.Parent) (f : Fees.Funding)
    (rs : List Resolved) (q : EconomicProposal) :
    assess p base f rs = .ok q ↔ Assessed p base f rs q := by
  constructor
  · intro h
    obtain ⟨parent,funding,first,ordinary,rows,reserve,subsidy,claim,settled⟩ :=
      assess_settlement h
    exact ⟨parent,funding,(economicRows_iff ..).mp (assess_rows h),
      first,ordinary,rows,reserve,subsidy,claim,settled⟩
  · rcases q with ⟨parent,funding,rows,change,after⟩
    rintro ⟨eqp,eqf,ordered,first,ordinary,eqrows,reserve,subsidy,claim,settled⟩
    dsimp only [EconomicProposal.removals] at *
    subst parent
    subst funding
    subst rows
    simp only [assess, step_ok, economicRows_iff]
    refine ⟨first :: ordinary, ordered, ?_⟩
    simp only [step_ok, need_ok, Fees.reserve_iff, enforce_ok, economicSettle_iff,
      pure, Except.pure, Except.ok.injEq]
    exact ⟨change, reserve, (),subsidy,
      (), (Fees.entitlement_iff reserve ..).mpr claim, after, settled,rfl⟩

/-- Each modern readback preserves the physical transparent transfer, even
for a zero-net, nonzero-gross transaction. -/
theorem modern_equal_gross {co r e p cb flows v roots}
    (body : r.frame.body = .modern v roots)
    (h : EconomicReadback co r (.modern e p cb) flows)
    (net : Fees.delta e 0 = 0) :
    flows.transparent.release = flows.transparent.deposit := by
  have t := modern_readback_flow body h
  omega

end Zcash.Experimental.NU8.Coins
