module

public import Zcash.Experimental.NU8.Coins.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical Zcash.Accounting.PoolEffects Zcash.Validation.Historical
open Zcash.Transaction.Digest.V7

/-- The arithmetic uses the ordered wire delta map at this occurrence, not
an assumed net from a caller. The physical transfer has the opposite sign. -/
theorem modern_balance {co p x r v roots e proj cb flows}
    (src : Original p x r.frame) (body : r.frame.body = .modern v roots)
    (read : EconomicReadback co r (.modern e proj cb) flows) :
    flows.deltas.total = Fees.delta e 1 + Fees.delta e 5 + Fees.delta e 6 := by
  obtain ⟨out,computed,view,_,_⟩ := src.modern body
  have wire : Source x.source v := by simpa [rootsQuery,view] using computed.ready.original
  simp only [EconomicReadback,body] at read
  obtain ⟨rfl,_,_,reg,fee,removal,bal,linked,_,_,_,_,_,delta,_,flow⟩ := read
  have decl : Fees.Declared7 co.subsidy.maxMoney x.source v.envelope :=
    ⟨wire.envelope,reg,fee,removal,bal⟩
  have sum := Fees.map_balance7 decl
  obtain ⟨_,sap,orch,iron⟩ := linked
  rw [flow]
  simp only [Fees.flows7, Contributions.deltas, Coordinates.map, Deltas.total, Flow.ofBalance_delta]
  rw [sap,orch,iron]
  unfold Flow.delta
  omega

private theorem ordinary_effect {co p x r d flows}
    (src : Original p x r.frame) (read : EconomicReadback co r d flows)
    (ordinary : r.frame.coinbase = false) :
    flows.deltas.total = -(d.paid + d.voluntary) := by
  cases body : r.frame.body with
  | old b =>
    cases d <;> simp only [EconomicReadback,body] at read
    case old l =>
      obtain ⟨ps,_,amounts,_,_,legacy,flow,_⟩ := read
      rw [flow,legacy]
      simpa [Fees.Detail.paid,Fees.Detail.voluntary] using
        amounts.cancel (by simpa [Frame.coinbase,body] using ordinary)
  | modern v roots =>
    cases d with
    | old => simp [EconomicReadback,body] at read
    | modern e proj cb =>
      have sum := modern_balance src body read
      simp only [EconomicReadback,body] at read
      obtain ⟨rfl,_,_,reg,_⟩ := read
      have flag : Fees.isCB7 v.envelope = false := by simpa [Frame.coinbase,body] using ordinary
      have absent := reg.2.2.2.2 flag
      simp only [Fees.Detail.paid,Fees.Detail.voluntary,flag,Bool.false_eq_true,↓reduceIte]
      omega

private theorem ordinary_sum {co p h parent i seen t xs rs u es}
    (walked : Walk co h (Original p) parent i seen t xs rs u)
    (rows : EconomicRows co rs es) (positive : 0 < i) :
    (es.map fun e => e.flows.deltas.total).sum =
      -((es.map EconomicRow.paid).sum + (es.map EconomicRow.voluntary).sum) := by
  induction walked generalizing es with
  | nil => cases rows; simp
  | @cons i seen t x xs r rs mid next u _ src _ _ _ shape _ _ _ _ _ ih =>
    cases rows with
    | cons _ read _ _ tail =>
      have ordinary : r.frame.coinbase = false := by simp [shape.1,Nat.ne_of_gt positive]
      have head := ordinary_effect src read ordinary
      have rest := ih tail (by omega)
      simp only [List.map_cons,List.sum_cons,head,rest]
      simp only [EconomicRow.paid, EconomicRow.voluntary] at rest ⊢
      omega

private theorem coinbase_effect {co p x r d flows h f fees reserve parent voluntary}
    (src : Original p x r.frame) (read : EconomicReadback co r d flows)
    (claim : Fees.Entitled co h f fees reserve d)
    (reward : Fees.ReserveSource co h parent fees voluntary reserve) :
    flows.deltas.total = reserve.subsidy - f.total - reserve.base.feeContribution + fees - d.voluntary := by
  cases d with
  | old l =>
    cases body : r.frame.body <;> simp only [EconomicReadback,body] at read
    case old =>
      obtain ⟨_,_,_,_,_,_,flow,_⟩ := read
      obtain ⟨_,_,_,_,deposits,_,_,_,eq⟩ := claim
      have total : f.total = sourceDeferredContribution co h reserve.subsidy := by
        unfold Fees.Funding.total; rw [deposits]; split <;> simp_all
      have splitFees := reward.equations.2.1
      rw [flow]; simp only [Fees.Detail.voluntary]; omega
  | modern v proj cb =>
    cases body : r.frame.body with
    | old => simp [EconomicReadback,body] at read
    | modern =>
      have sum := modern_balance src body read
      cases cb with
      | none => exact False.elim claim
      | some b =>
        obtain ⟨_,_,_,collected,subsidy,_⟩ := claim
        simp only [Fees.Detail.voluntary]; omega

/-- Gross fees are summed only over the ordinary suffix. Voluntary removals
include the first row. No assumed sum or balance of the live UTXO table. -/
theorem public_accounting {p q out} (ok : (submit p q).2 = .ok out) :
    let base := q.parent.economics
    let e := out.economics
    Fees.ReserveSource p.consensus base.cut.height base.reserve e.fees e.removals e.change ∧
    e.after.physical.total - base.balances.physical.total =
      e.change.subsidy - e.funding.total - e.change.base.feeContribution - e.removals ∧
    e.after.issued - base.balances.issued = e.change.subsidy - e.change.base.feeContribution - e.removals ∧
    e.change.child - base.reserve = -e.change.base.additionalSubsidy + e.change.base.feeContribution + e.removals ∧
    e.after.issued + e.change.child - (base.balances.issued + base.reserve) = e.change.scheduled := by
  obtain ⟨_,_,_,_,_,_,_,walked,_,_,_,rows,first,ordinary,eq,reward,_,check,settled⟩ :=
    (submit_iff ..).mp ok
  have transfer := settlement_transfer settled
  have physical := poolSteps_total settled.2.1
  have effect : (out.economics.rows.map fun e => e.flows.deltas.total).sum =
      out.economics.change.subsidy - out.economics.funding.total -
      out.economics.change.base.feeContribution - out.economics.removals := by
    rw [eq] at rows
    generalize out.rows = rs at rows walked
    generalize q.transactions = xs at walked
    generalize out.inventory = u at walked
    cases rows with
    | cons _ read _ _ rest =>
      cases walked with
      | cons _ src _ _ _ _ _ _ _ _ tail =>
        have head := coinbase_effect src read check reward
        have suffix := ordinary_sum tail rest (by decide)
        simp only [EconomicProposal.removals,eq,List.map_cons,List.sum_cons,head,suffix,EconomicRow.voluntary]
        omega
  obtain ⟨sub,_,child⟩ := reward.equations
  refine ⟨by simpa [EconomicProposal.fees,eq] using reward,?_⟩
  omega

/-- Remaining sources are external, indexed by this request. In particular
no premise supplies a replacement list of resolved transparent effects. -/
structure External (p : Profile) (q : Request) (out : Proposal)
    (funding : Profile → Fees.Cut → Int → List (Nat × Int))
    (others : Request → Fees.OtherEffects) (balances : Fees.Balances) (reserve : Int) : Prop where
  schedule : out.economics.funding.deposits = funding p q.parent.economics.cut out.economics.change.subsidy
  pools : balances.physical = (q.parent.economics.balances.physical.add
    (Deltas.sum (out.economics.rows.map fun e => e.flows.deltas))).add (others q).physical
  deferred : balances.deferred = q.parent.economics.balances.deferred +
    Fees.credit (funding p q.parent.economics.cut out.economics.change.subsidy) 0 + (others q).deferred
  fdldf : balances.fdldf = q.parent.economics.balances.fdldf +
    Fees.credit (funding p q.parent.economics.cut out.economics.change.subsidy) 1 + (others q).fdldf
  reserveChange : reserve = out.economics.change.child + (others q).reserve

theorem EconomicPoolSteps.sum {co b rs last} (steps : EconomicPoolSteps co b rs last) :
    last = b.add (Deltas.sum (rs.map fun e => e.flows.deltas)) := by
  induction steps with
  | nil => exact (Deltas.add_zero _).symm
  | next _ _ ih => rw [ih, Deltas.add_assoc]; rfl

theorem compose {p q out funding others balances reserve}
    (ok : (submit p q).2 = .ok out) (same : External p q out funding others balances reserve) :
    balances.issued + reserve - (q.parent.economics.balances.issued + q.parent.economics.reserve) =
      out.economics.change.scheduled + (others q).net := by
  have total := (public_accounting ok).2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,steps,d,o,_⟩ := (submit_iff ..).mp ok
  obtain ⟨expected,pools,deferred,fdldf,reserveEq⟩ := same
  rw [← steps.sum] at pools
  rw [← expected, ← d] at deferred
  rw [← expected, ← o] at fdldf
  simp only [Fees.Balances.issued,pools,Deltas.add_total,deferred,fdldf,reserveEq,Fees.OtherEffects.net] at total ⊢
  omega

end Zcash.Experimental.NU8.Coins
