module

public import Zcash.Experimental.NU8.Fees.BatchProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical Zcash.Upgrades.Historical

/-- The selected economic payload belongs to this particular occurrence. -/
theorem economic_original {co h x v p b} (src : Readback co h x (.modern v p (some b))) :
    ∃ i : Nat, ∃ l, v.effects[i]? = some l ∧ l.item.key.typeId = 1 ∧
      x.source.position ≤ l.item.body.start ∧ l.item.body.stop ≤ x.source.limit ∧
      (Envelope.payloadCursor v l).bytes = x.source.bytes ∧
      Coinbase.Source co.subsidy.maxMoney (Envelope.payloadCursor v l) b := by
  obtain ⟨_,decl,_,_,econ⟩ := src
  obtain ⟨n,w,last⟩ := decl.wire
  unfold Economic at econ
  cases e : (v.join 1).effect with
  | none => simp [e] at econ
  | some pair =>
    rcases pair with ⟨i,l⟩
    have found : Envelope.lookup v.effects 1 = some (i,l) := e
    have mem := Envelope.lookup_mem found
    obtain ⟨_,lo,hi,bytes,_⟩ := w.payload_scope (.inl mem.1)
    exact ⟨i,l,Envelope.lookup_index found,mem.2,lo,last ▸ hi,bytes,by simpa [e] using econ⟩

theorem Ordered.coverage {co h i xs rs} (a : Ordered co h i xs rs) :
    rs.map Row.input = xs ∧ ∀ j x, xs[j]? = some x →
      ∃ r, rs[j]? = some r ∧ At co h (i+j) x r := by
  induction a with
  | nil => simp
  | @cons i x xs r rs atRow _ ih =>
    refine ⟨by simp [atRow.2.1, ih.1], ?_⟩
    intro j y eq
    cases j with
    | zero => simp at eq; subst y; exact ⟨r,rfl,by simpa using atRow⟩
    | succ j =>
      obtain ⟨rr,hrr,source⟩ := ih.2 j y (by simpa using eq)
      exact ⟨rr,by simpa using hrr,by rwa [show i+j.succ = i+1+j by omega]⟩

/-- At the same supplied ordinal, success constrains both modern bundles,
including a bundle without a physical delta entry. -/
theorem submit_directions {p base scope xs q} {j : Nat} {x r v projection econ}
    (ok : (submit p base scope xs).2 = .ok q) (input : xs[j]? = some x)
    (row : q.trace.rows[j]? = some r) (modern : r.detail = .modern v projection econ) :
    BundleDirection7 projection.orchard ∧ BundleDirection7 projection.ironwood := by
  obtain ⟨_,_,_,_,_,ordered,_⟩ := (submit_iff ..).mp ok
  obtain ⟨r',atIndex,source⟩ := ordered.coverage.2 j x input
  rw [row] at atIndex
  have same := Option.some.inj atIndex
  subst r'
  have readback := source.2.2.1
  rw [modern] at readback
  exact readback.2.2.2.1.bundles

theorem Readback.cancel {co h x d} (a : Readback co h x d) (ordinary : d.coinbase = false) :
    d.physical.total = -(d.paid + d.voluntary) ∧ 0 ≤ d.paid ∧ 0 ≤ d.voluntary := by
  cases d with
  | old l =>
    have s := a.2.1
    exact ⟨by simpa [Detail.physical, Detail.flows, Detail.paid, Detail.voluntary] using
      s.cancel ordinary, s.paid, Int.le_refl _⟩
  | modern v p b =>
    change isCB7 v = false at ordinary
    simp only [Detail.paid, ordinary, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ordinary7 a.2.1 a.2.2.2.1 ordinary, a.2.1.paid ordinary, a.2.1.removal⟩

def physicalSum (rs : List Row) := Deltas.sum (rs.map fun x => x.detail.physical)

theorem Ordered.ordinary {co h i xs rs} (a : Ordered co h i xs rs) (pos : 0 < i) :
    (physicalSum rs).total = -((rs.map fun x => x.detail.paid).sum +
      (rs.map fun x => x.detail.voluntary).sum) := by
  induction a with
  | nil => rfl
  | @cons i x xs r rs atRow _ ih =>
    have cb : r.detail.coinbase = false := by simp [atRow.2.2.2.1, Nat.ne_of_gt pos]
    have cancel := (atRow.2.2.1.cancel cb).1
    have rest := ih (by omega)
    change (r.detail.physical.add (physicalSum rs)).total = _
    rw [Deltas.add_total, cancel, rest]
    simp only [List.map_cons, List.sum_cons]; omega

theorem coinbase_effect {co h x d f fees r parent u}
    (a : Readback co h x d) (check : Entitled co h f fees r d)
    (reward : ReserveSource co h parent fees u r) :
    d.physical.total = r.subsidy - f.total - r.base.feeContribution + fees - d.voluntary := by
  have splitFees := reward.equations.2.1
  cases d with
  | old l =>
    obtain ⟨_,_,_,_,deposits,_,_,_,eq⟩ := check
    have total : f.total = sourceDeferredContribution co h r.subsidy := by
      unfold Funding.total; rw [deposits]; split <;> simp_all
    simp only [Detail.voluntary, Detail.physical, Detail.flows]; omega
  | modern v p b =>
    cases b with
    | none => exact False.elim check
    | some b =>
      obtain ⟨_,_,_,collected,subsidy,_⟩ := check
      have balance := balance7 a.2.1 a.2.2.2.1
      simp only [Detail.voluntary, Detail.physical, Detail.flows]; omega

theorem PoolSteps.sum {co b rs last} (steps : PoolSteps co b rs last) :
    last = b.add (physicalSum rs) := by
  induction steps with
  | nil => exact (Deltas.add_zero _).symm
  | next _ _ ih => rw [ih, Deltas.add_assoc]; rfl

theorem ReserveSource.split_independent {co h p fees u₁ u₂ r₁ r₂}
    (a : ReserveSource co h p fees u₁ r₁) (b : ReserveSource co h p fees u₂ r₂) :
    r₁.base.feeContribution = r₂.base.feeContribution ∧ r₁.base.minerFees = r₂.base.minerFees := by
  rw [a.2.1.2,b.2.1.2]; exact ⟨rfl,rfl⟩

/-- The arithmetic is unconditional on private values. Actual installed balances
require a same-parent, same-batch source certificate, not a component success flag. -/
theorem public_accounting {p base scope xs q} (ok : (submit p base scope xs).2 = .ok q) :
    q.trace.rows.map Row.input = xs ∧
    q.after.physical.total - base.balances.physical.total =
      q.change.subsidy - q.funding.total - q.change.base.feeContribution - q.trace.removals ∧
    q.after.deferred + q.after.fdldf - (base.balances.deferred + base.balances.fdldf) = q.funding.total ∧
    q.after.issued - base.balances.issued = q.change.subsidy - q.change.base.feeContribution - q.trace.removals ∧
    q.change.child - base.reserve = -q.change.base.additionalSubsidy + q.change.base.feeContribution + q.trace.removals ∧
    q.after.issued + q.change.child - (base.balances.issued + base.reserve) = q.change.scheduled := by
  obtain ⟨_,_,_,_,_,ordered,reward,_,check,_,steps,d,o,deps,_⟩ := (submit_iff ..).mp ok
  refine ⟨ordered.coverage.1, ?_⟩
  have exactFlows := congrArg Deltas.total steps.sum
  rw [Deltas.add_total] at exactFlows
  have effect : (physicalSum q.trace.rows).total =
      q.change.subsidy - q.funding.total - q.change.base.feeContribution - q.trace.removals := by
    unfold Trace.rows at ordered
    cases ordered with
    | cons a rest =>
      have first := coinbase_effect a.2.2.1 check reward
      have tail := rest.ordinary (by decide)
      change (q.trace.first.detail.physical.add (physicalSum q.trace.ordinary)).total = _
      rw [Deltas.add_total, first, tail]
      simp only [Trace.removals, Trace.fees, Trace.rows, List.map_cons, List.sum_cons]; omega
  obtain ⟨sub,_,child⟩ := reward.equations
  unfold Balances.issued
  omega

def encodedFee : Detail → Option Int
  | .old _ => none
  | .modern v _ _ => some (delta v 5)

/-- Only a fully V7 batch admits the fee-map cancellation shortcut. -/
theorem all_v7_cancel {p base scope xs q} (ok : (submit p base scope xs).2 = .ok q)
    (all : ∀ row ∈ q.trace.rows, (encodedFee row.detail).isSome = true) :
    (q.trace.rows.filterMap fun row => encodedFee row.detail).sum = 0 := by
  have head := all q.trace.first (by simp [Trace.rows])
  have eq : encodedFee q.trace.first.detail = some q.trace.fees := by
    have entitled := ((submit_iff ..).mp ok).2.2.2.2.2.2.2.2.1
    cases e : q.trace.first.detail with
    | old => simp [e, encodedFee] at head
    | modern v proj b =>
      rw [e] at entitled
      cases b with
      | none => exact False.elim entitled
      | some b => exact congrArg some entitled.2.2.2.1
  have ordinary : ∀ row ∈ q.trace.ordinary, row.detail.coinbase = false := by
    have ord := ((submit_iff ..).mp ok).2.2.2.2.2.1
    have suffix {i txs rs} (a : Ordered p.consensus base.cut.height i txs rs) (pos : 0 < i) :
        ∀ row ∈ rs, row.detail.coinbase = false := by
      induction a with
      | nil => simp
      | cons atRow _ ih =>
        exact List.forall_mem_cons.mpr ⟨by simp [atRow.2.2.2.1, Nat.ne_of_gt pos], ih (by omega)⟩
    unfold Trace.rows at ord
    cases ord with | cons _ rest => exact suffix rest (by decide)
  have tail : ∀ rows : List Row, (∀ row ∈ rows, (encodedFee row.detail).isSome = true) →
      (∀ row ∈ rows, row.detail.coinbase = false) →
      (rows.filterMap fun row => encodedFee row.detail).sum =
        -(rows.map fun row => row.detail.paid).sum := by
    intro rows
    induction rows with
    | nil => simp
    | cons x rest ih =>
      intro h ord
      have here := h x (by simp)
      have cb := ord x (by simp)
      have next := ih (fun row mem => h row (by simp [mem])) (fun row mem => ord row (by simp [mem]))
      cases e : x.detail with
      | old => simp [e, encodedFee] at here
      | modern v proj b =>
        simp only [e,Detail.coinbase] at cb
        have one : encodedFee x.detail = some (-x.detail.paid) := by
          simp [e,encodedFee,Detail.paid,cb]
        simp only [List.filterMap_cons,one,List.sum_cons,List.map_cons,next]
        omega
  have rest := tail q.trace.ordinary (fun row mem => all row (by simp [Trace.rows, mem])) ordinary
  simp only [Trace.rows,List.filterMap_cons,eq,List.sum_cons,rest,Trace.fees]
  omega

/-- Orthogonal, externally certified changes. A disbursement can move value to
physical pools; a separate removal can debit issued balances and credit reserve. -/
structure OtherEffects where
  physical : Deltas
  deferred : Int
  fdldf : Int
  reserve : Int

def OtherEffects.net (e : OtherEffects) := e.physical.total + e.deferred + e.fdldf + e.reserve

/-- External evidence is indexed by the original batch and retained cut. It
must supply real public effects, the emitted schedule and both lockbox credits,
not an assumed total balance equation. -/
structure SourceEffects (p : Profile) (base : Parent) (xs : List Input) (q : Proposal)
    (resolved : Parent → List Input → List Contributions)
    (funding : Profile → Cut → Int → List (Nat × Int))
    (others : Parent → List Input → OtherEffects) (out : Balances) (reserveOut : Int) : Prop where
  association : q.trace.rows.map (fun x => x.detail.flows) = resolved base xs
  expected : q.funding.deposits = funding p base.cut q.change.subsidy
  pools : out.physical = (base.balances.physical.add
    (Deltas.sum ((resolved base xs).map Contributions.deltas))).add (others base xs).physical
  deferred : out.deferred = base.balances.deferred + credit (funding p base.cut q.change.subsidy) 0 +
    (others base xs).deferred
  fdldf : out.fdldf = base.balances.fdldf + credit (funding p base.cut q.change.subsidy) 1 +
    (others base xs).fdldf
  reserve : reserveOut = q.change.child + (others base xs).reserve

theorem compose {p base scope xs q resolved funding others out reserveOut}
    (ok : (submit p base scope xs).2 = .ok q)
    (same : SourceEffects p base xs q resolved funding others out reserveOut) :
    out.issued + reserveOut - (base.balances.issued + base.reserve) =
      q.change.scheduled + (others base xs).net := by
  have total := (public_accounting ok).2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,steps,d,o,_⟩ := (submit_iff ..).mp ok
  obtain ⟨association,expected,pools,deferred,fdldf,reserve⟩ := same
  rw [← association, List.map_map] at pools
  change out.physical = (base.balances.physical.add (physicalSum q.trace.rows)).add _ at pools
  rw [← steps.sum] at pools
  rw [← expected, ← d] at deferred
  rw [← expected, ← o] at fdldf
  simp only [Balances.issued, pools, Deltas.add_total, deferred, fdldf, reserve, OtherEffects.net] at total ⊢
  omega

theorem transfer_conservation {p base scope xs q resolved funding others out reserveOut}
    (ok : (submit p base scope xs).2 = .ok q)
    (same : SourceEffects p base xs q resolved funding others out reserveOut)
    (transfer : (others base xs).net = 0) :
    out.issued + reserveOut - (base.balances.issued + base.reserve) = q.change.scheduled := by
  rw [compose ok same, transfer, Int.add_zero]

end Zcash.Experimental.NU8.Fees
