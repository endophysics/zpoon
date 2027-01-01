module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Coins.Exec
public import Zcash.Experimental.NU8.Coins.ResidualProofs
public import Zcash.Experimental.NU8.Coins.SigningProofs
public import Zcash.Experimental.NU8.Coins.EconomicsProofs
public import Zcash.Experimental.NU8.Fees.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical Zcash.Accounting.PoolEffects
open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

inductive SignedRows (p : Parameters) : List Resolved → List (Option Computed) → Prop where
  | nil : SignedRows p [] []
  | cons {r rs s ss} : Signed p r s → SignedRows p rs ss → SignedRows p (r :: rs) (s :: ss)

theorem signRows_iff (p : Parameters) (rs : List Resolved) (ss : List (Option Computed)) :
    rs.mapM (sign p) = .ok ss ↔ SignedRows p rs ss := by
  induction rs generalizing ss with
  | nil => constructor <;> intro ok <;> cases ok <;> constructor
  | cons r rs ih =>
    simp only [List.mapM_cons, bind_success, sign_iff, ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨s,a,tail,b,rfl⟩; exact .cons a b
    · intro ok; cases ok with | cons a b => exact ⟨_,a,_,b,rfl⟩

/-- The selected candidate is not an authenticated block. These relations share
one table history, one list of resolved occurrences and one retained cut. -/
def Component (p : Profile) (q : Request) (out : Proposal) : Prop :=
  let base := q.parent.economics
  Zip219.Context p base.cut.candidate true ∧ Fees.Selected p base.cut ∧
  q.funding = .feesAndFields out.economics.funding ∧ out.economics.funding.cut = base.cut ∧
  (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) ∧
  ∃ t, Imported p.consensus base.cut q.parent.entries t ∧
    Walk p.consensus base.cut.height (Original q.parameters) (retainedIds q.parent)
      0 ∅ t q.transactions out.rows out.inventory ∧
    SignedRows q.parameters out.rows out.signatures ∧
    Assessed p base out.economics.funding out.rows out.economics

/-- Soundness and construction on the supported domain, with no premise that
an external resolver supplied the right coins. -/
theorem submit_iff (p q out) : (submit p q).2 = .ok out ↔ Component p q out := by
  have walking := fun t rows u => walk_iff p.consensus q.parent.economics.cut.height
    (readFrame q.parameters) (Original q.parameters) (retainedIds q.parent) 0 ∅ t
    q.transactions rows u (readFrame_iff _) (fun _ _ h => h.request)
  simp only [submit, analyze, bind_success, Fees.mapError_success, Fees.selectFunding_iff, guard_success, load_iff,
    Prod.exists, walking, signRows_iff, assess_iff, pure, Except.pure, Except.ok.injEq, unit_exists]
  constructor
  · rintro ⟨f,⟨ctx,sel,funding,cut⟩,epoch,t,loaded,rs,u,walked,ss,signed,econ,done,rfl⟩
    have same := done.2.1
    subst f
    exact ⟨ctx,sel,funding,cut,epoch,t,loaded,walked,signed,done⟩
  · rintro ⟨ctx,sel,funding,cut,epoch,t,loaded,walked,signed,done⟩
    exact ⟨_,⟨ctx,sel,funding,cut⟩,epoch,t,loaded,_,_,walked,_,signed,_,done,rfl⟩

theorem submit_inventory {p q out} (ok : (submit p q).2 = .ok out) :
    ∃ t, Imported p.consensus q.parent.economics.cut q.parent.entries t ∧
      Inventory q.parent.economics.cut.height (Original q.parameters) t q.transactions out.rows out.inventory := by
  obtain ⟨_,_,_,_,_,t,loaded,walked,_⟩ := (submit_iff ..).mp ok
  exact ⟨t,loaded,walked.inventory (Imported.covered (p := q.parent) loaded)⟩

theorem Walk.outputDomain {co h src parent i seen t xs rs u}
    (walked : Walk co h src parent i seen t xs rs u) {r : Resolved} (member : r ∈ rs) :
    OutputDomain co r.frame := by
  induction walked with
  | nil => simp at member
  | cons _ _ _ _ _ _ domain _ _ _ _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact domain
    · exact ih tail

/-- Removing the aggregate turnover cap does not remove any individual
transparent operand check, even for an output created earlier in this batch. -/
theorem submit_value_operands {p q out} (ok : (submit p q).2 = .ok out)
    {r : Resolved} (member : r ∈ out.rows) :
    (∀ c ∈ r.spent, ValidPayload p.consensus c.payload) ∧ OutputDomain p.consensus r.frame := by
  obtain ⟨_,_,_,_,_,t,loaded,walked,_⟩ := (submit_iff ..).mp ok
  have inv := walked.inventory (Imported.covered (p := q.parent) loaded)
  refine ⟨?_, walked.outputDomain member⟩
  intro c spent
  rcases inv.origin r member c spent with found | ⟨old,inRows,_,_,_,created⟩
  · have entry := loaded.valid found
    exact entry.2.2.2.2.2.2.2.1
  · exact (walked.outputDomain inRows).2 c.payload (List.mem_of_getElem? created.2.1)

theorem Walk.coverage {co h src parent i seen t xs rs u}
    (a : Walk co h src parent i seen t xs rs u) :
    rs.map (fun r => r.frame.request) = xs ∧
    ∀ (j : Nat) x, xs[j]? = some x → ∃ r, rs[j]? = some r ∧ x.ordinal = i+j ∧
      src x r.frame ∧ Aligned r.frame.inputs r.spent ∧ SpendPolicy co r := by
  induction a with
  | nil => simp
  | @cons i seen t x xs r rs mid next u ord source request _ _ _ _ used policy _ _ ih =>
    refine ⟨by simp [request,ih.1], ?_⟩
    rintro (_|j) y atIndex
    · simp at atIndex; subst y; exact ⟨r,rfl,ord,source,used.matched,policy⟩
    · obtain ⟨row,atRow,index,rest⟩ := ih.2 j y atIndex
      exact ⟨row,atRow,by omega,rest⟩

/-- A self-reference would need a digest fixed point to construct on the wire.
It is excluded even if such a fixed point exists. -/
theorem submit_no_self {p q out r c} (ok : (submit p q).2 = .ok out)
    (member : r ∈ out.rows) (spent : c ∈ r.spent) : c.point.hash ≠ r.frame.txid := by
  obtain ⟨_,_,inventory⟩ := submit_inventory ok
  exact fun eq => Nat.lt_irrefl _ (inventory.prior r member c spent r member eq)

theorem SignedRows.index {p rs ss} (a : SignedRows p rs ss) {j : Nat} {r}
    (found : rs[j]? = some r) : ∃ s, ss[j]? = some s ∧ Signed p r s := by
  induction a generalizing j with
  | nil => simp at found
  | cons s _ ih =>
    cases j with
    | zero => simp at found; subst r; exact ⟨_,rfl,s⟩
    | succ j => exact ih found

theorem EconomicRows.index {co rs es} (a : EconomicRows co rs es) {j : Nat} {r}
    (found : rs[j]? = some r) : ∃ e, es[j]? = some e ∧ e.resolved = r ∧
      EconomicReadback co r e.detail e.flows := by
  induction a generalizing j with
  | nil => simp at found
  | cons same read _ ih =>
    cases j with
    | zero => simp at found; subst r; exact ⟨_,rfl,same,read⟩
    | succ j => exact ih found

/-- A requested V7 occurrence has an actual signing result and a gross-flow
row at that same index. Its hash inputs include the full resolved vector,
including at shielded sites. No external amount or script list is assumed. -/
theorem submit_modern {p q out} {j : Nat} {x r v roots}
    (ok : (submit p q).2 = .ok out) (input : q.transactions[j]? = some x)
    (row : out.rows[j]? = some r) (body : r.frame.body = .modern v roots) :
    x.ordinal = j ∧ Original q.parameters x r.frame ∧
    ∃ s e, out.signatures[j]? = some (some s) ∧ out.economics.rows[j]? = some e ∧
      e.resolved = r ∧ EconomicReadback p.consensus r e.detail e.flows ∧
      e.flows.transparent = r.flow ∧ Fees.delta v.envelope 0 = r.flow.release - r.flow.deposit ∧
      s.view = v ∧ s.query.scope.occurrence = x.ordinal ∧ r.frame.txid = digestPoint s.result.txid ∧
      Computation Model.hash (signingQuery q.parameters r) s ∧
      CoinsMatch s.view x.ordinal (signingCoins r) ∧
      Fidelity (signingCoins r) (legacySpent r.spent) (pqSpent r.spent) ∧
      ∃ sites, Zcash.Transaction.Digest.V7.Eligible s.view x.ordinal (signingCoins r) r.frame.request.selection sites ∧
        s.result.signatures = sites.map (fun site => Model.hash
          (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
          (Meaning.preimage Model.hash s.result.txid (signingCoins r) site)) := by
  obtain ⟨_,_,_,_,_,_,_,walked,signed,done⟩ := (submit_iff ..).mp ok
  obtain ⟨other,atRow,idx,src,aligned,_⟩ := walked.coverage.2 j x input
  rw [row] at atRow
  have eq := Option.some.inj atRow
  subst other
  obtain ⟨s,atSign,meaning⟩ := signed.index row
  obtain ⟨e,atE,same,read⟩ := done.2.2.1.index row
  have success := (sign_iff ..).mpr meaning
  cases s with
  | none => simp [Signed,body] at meaning
  | some s =>
    refine ⟨by simpa using idx,src,s,e,atSign,atE,same,read,read.transparent,?_,
      signed_original src aligned body success⟩
    cases detail : e.detail <;> simp only [EconomicReadback,body,detail] at read
    case modern =>
      obtain ⟨rfl,_,_,_,_,_,_,_,_,_,_,_,_,delta,_,_⟩ := read
      exact delta

/-- The legacy adapter's source predicate comes from the same exact view
that supplied the creator digest, not a separately admitted transaction. -/
theorem Original.legacy {p x f b} (src : Original p x f) (body : f.body = .old b) :
    Fees.LegacyExact x.source b := by
  rcases src with old | ⟨_,_,_,rfl⟩
  · cases old with
    | v5 v _ _ _ _ _ _ wire => cases body; exact ⟨v,wire.1,rfl⟩
    | v6 v _ _ _ _ _ _ earlier wire =>
      cases body
      exact ⟨⟨v,wire.1,rfl⟩,fun ⟨_,w,h,_⟩ => earlier ⟨w,h⟩⟩
  · cases body

/-- At every old-format occurrence the adapter retains the exact input
amounts, locking bytes and creation heights, including same-batch origins. -/
theorem submit_legacy {p q out} {j : Nat} {x r b}
    (ok : (submit p q).2 = .ok out) (input : q.transactions[j]? = some x)
    (row : out.rows[j]? = some r) (body : r.frame.body = .old b) :
    x.ordinal = j ∧ Fees.LegacyExact x.source b ∧ Aligned r.frame.inputs r.spent ∧
    ∃ e l, out.economics.rows[j]? = some e ∧ e.resolved = r ∧ e.detail = .old l ∧
      PreviousCoins r.spent (previous r.spent) ∧
      Fees.LegacyAmounts p.consensus b (previous r.spent) l.fee ∧ e.flows.transparent = r.flow := by
  obtain ⟨_,_,_,_,_,_,_,walked,_,done⟩ := (submit_iff ..).mp ok
  obtain ⟨other,atRow,idx,src,aligned,_⟩ := walked.coverage.2 j x input
  rw [row] at atRow
  have eq := Option.some.inj atRow
  subst other
  obtain ⟨e,atE,same,read⟩ := done.2.2.1.index row
  have flow := read.transparent
  cases detail : e.detail <;> simp only [EconomicReadback,body,detail] at read
  case old l =>
    obtain ⟨ps,prev,amounts,_⟩ := read
    obtain ⟨eq,_⟩ := (previousCoins_iff ..).mp prev
    subst ps
    exact ⟨by simpa using idx,src.legacy body,aligned,e,l,atE,same,detail,prev,amounts,flow⟩

/-- Failure publishes only the original parent; any later request using it
sees exactly the same state as an independent call. -/
theorem failure_preserves {p q e} (failure : (submit p q).2 = .error e) (next : Request) :
    submit p q = (q.parent,.error e) ∧
    submit p {next with parent := (submit p q).1} = submit p {next with parent := q.parent} := by
  exact ⟨Prod.ext rfl failure,rfl⟩

end Zcash.Experimental.NU8.Coins
