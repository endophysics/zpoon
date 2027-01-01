module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.Shielded.PlanProofs
public import Zcash.Experimental.NU8.Authorization.Shielded.Coverage

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Network.Historical Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V7 (Joined Computed ContextBytes CoinsMatch shieldedSite inventory)

/-- The order proof includes empty rows. No digest selector, supplied bundle
subset or receipt list occurs in the construction premises. -/
inductive Scheduled (cut : Fees.Cut) : List (Option Computed) → List (List Job) → Prop where
  | nil : Scheduled cut [] []
  | cons : schedule cut s = .ok jobs → Scheduled cut ss rows → Scheduled cut (s :: ss) (jobs :: rows)

theorem scheduled_iff (cut ss rows) : ss.mapM (schedule cut) = .ok rows ↔ Scheduled cut ss rows := by
  induction ss generalizing rows with
  | nil => constructor <;> intro ok <;> cases ok <;> constructor
  | cons s ss ih =>
    simp only [List.mapM_cons, Coins.bind_success, ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_,a,_,b,rfl⟩; exact .cons a b
    · intro ok; cases ok with | cons a b => exact ⟨_,a,_,b,rfl⟩

theorem Scheduled.index {cut ss rows} (h : Scheduled cut ss rows) {i : Nat} {s}
    (hit : ss[i]? = some s) : ∃ jobs, rows[i]? = some jobs ∧ schedule cut s = .ok jobs := by
  induction h generalizing i with
  | nil => simp at hit
  | cons a _ ih =>
    cases i with
    | zero => simp at hit; subst s; exact ⟨_,rfl,a⟩
    | succ i => exact ih hit

theorem prepare_iff (p q plan) : prepare p q = .ok plan ↔
    (Authorization.submit p q).2 = .ok plan.proposal ∧
    Scheduled q.parent.economics.cut plan.proposal.signatures plan.rows := by
  cases plan
  simp only [prepare, Coins.bind_success, Fees.mapError_success, scheduled_iff, pure, Except.pure, Except.ok.injEq,
    Plan.mk.injEq, exists_eq_right_right]

/-- Independent eligibility, source, digest, and economic witnesses at the
same ordinal. The signed value of an absent delta is zero, not a missing job. -/
structure Planned (p : Profile) (q : Coins.Request) (plan : Plan) (j : Nat)
    (x : Coins.Occurrence) (r : Coins.Resolved) (v : Joined) (roots : Zcash.Transaction.Digest.V7.Result)
    (s : Computed) (bs : List Bundle) : Prop where
  bound : Authorization.Bound p q plan.proposal j x r v roots s
  allowed : CoinbaseAllowed v
  counts : ∀ t ∈ required v, t.Counts
  inventory : Inventory (required v) (messages s) bs
  scheduled : plan.rows[j]? = some (bs.map (job q.parent.economics.cut s))

private theorem allSites {p q out j x r v roots s} (b : Authorization.Bound p q out j x r v roots s) :
    CoinsMatch v j (Coins.signingCoins r) ∧ s.result.signatures.length = (inventory v).length ∧
    ∀ (i : Nat) site, (inventory v)[i]? = some site →
      site.info = ByteArray.mk #[0] ∧ ∃ bytes, ContextBytes v (Coins.signingCoins r) site bytes ∧
        s.result.signatures[i]? = some (Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
          (Zcash.Transaction.Digest.V7.Meaning.preimage Model.hash s.result.txid (Coins.signingCoins r) ⟨site,bytes⟩)) := by
  have h := b.computation.all_sites (coins := Coins.signingCoins r) (by
    simp only [Coins.signingQuery, b.selection])
  simp only [b.view, Coins.signingQuery, b.ordinal] at h
  exact h

/-- Completeness of allocation on the already admitted resolver domain. Only
source cardinalities and capacity are used; signatures may all be invalid. -/
theorem construct {p q out j x r v roots s} (b : Authorization.Bound p q out j x r v roots s)
    (allowed : CoinbaseAllowed v) (counts : ∀ t ∈ required v, t.Counts) :
    ∃ bs, Inventory (required v) (messages s) bs ∧
      schedule q.parent.economics.cut (some s) = .ok (bs.map (job q.parent.economics.cut s)) := by
  have src := b.computation.ready.original.shielded
  rw [b.view] at src
  have len := (allSites b).2.1
  rw [inventory_split, List.length_append, List.length_map] at len
  have size : (messages s).length = ((required v).flatMap Required.sites).length := by
    rw [messages, List.length_drop, b.view, len]; omega
  obtain ⟨bs,allocated,inv⟩ := allocate_complete _ _ (required_sized src) size
  exact ⟨bs,inv,by simp only [schedule, b.view, ite_eq_left allowed, ite_eq_left counts, allocated]⟩

theorem prepare_modern {p q plan} {j : Nat} {x r v roots}
    (ok : prepare p q = .ok plan) (input : q.transactions[j]? = some x)
    (row : plan.proposal.rows[j]? = some r) (body : r.frame.body = .modern v roots) :
    ∃ s bs, Planned p q plan j x r v roots s bs := by
  obtain ⟨submitted,scheduled⟩ := (prepare_iff ..).mp ok
  obtain ⟨s,b⟩ := Authorization.bound submitted input row body
  obtain ⟨jobs,atRow,success⟩ := scheduled.index b.signed
  have policy : CoinbaseAllowed v ∧ ∀ t ∈ required v, t.Counts := by
    by_cases allowed : CoinbaseAllowed v
    · refine ⟨allowed, ?_⟩
      apply Decidable.byContradiction
      intro counts
      simp only [schedule, b.view, ite_eq_left allowed, ite_eq_right counts, reduceCtorEq] at success
    · simp only [schedule, b.view, ite_eq_right allowed, reduceCtorEq] at success
  obtain ⟨bs,inv,eq⟩ := construct b policy.1 policy.2
  rw [eq] at success
  cases success
  exact ⟨s,bs,b,policy.1,policy.2,inv,atRow⟩

/-- Physical index in the concatenated shielded schedule. The site itself
contains the local index, so the transparent prefix never shifts LE16. -/
theorem Planned.message_at {p q plan j x r v roots s bs} (h : Planned p q plan j x r v roots s bs)
    {i : Nat} {u} (hit : (bs.flatMap Bundle.signed)[i]? = some u) :
    CoinsMatch v j (Coins.signingCoins r) ∧ (shieldedSite u.site).info = ByteArray.mk #[0] ∧
    ∃ bytes, ContextBytes v (Coins.signingCoins r) (shieldedSite u.site) bytes ∧
      u.message = Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
        (Zcash.Transaction.Digest.V7.Meaning.preimage Model.hash s.result.txid (Coins.signingCoins r) ⟨shieldedSite u.site,bytes⟩) := by
  obtain ⟨matched,_,atSite⟩ := allSites h.bound
  have loc : (Zcash.Transaction.Digest.V7.inventory v)[(transparentSites v).length + i]? =
      some (shieldedSite u.site) := by
    rw [inventory_split, List.getElem?_append_right (by omega), ← h.inventory.sites]
    simp [List.getElem?_map,hit]
  obtain ⟨metadata,bytes,ctx,digest⟩ := atSite _ _ loc
  have same := congrArg (fun ds : List Digest => ds[i]?) h.inventory.messagesAt
  simp only [List.getElem?_map,hit,Option.map_some,messages,h.bound.view,List.getElem?_drop,digest,
    Option.some.injEq] at same
  exact ⟨matched,metadata,bytes,ctx,same⟩

/-- Public accounting is available without a primitive or extraction premise. -/
theorem Planned.accounting {p q plan j x r v roots s bs} (h : Planned p q plan j x r v roots s bs) :
    Fees.Linked7 v.envelope v.shielded ∧ Zip219.Permitted true (Fees.saplingFacts v.shielded) ∧
    Coins.Direction v ∧ ∃ e, plan.proposal.economics.rows[j]? = some e ∧ e.resolved = r ∧
      e.flows = {Fees.flows7 v.shielded with transparent := r.flow} := by
  obtain ⟨e,found,same,read,_⟩ := h.bound.accounting
  unfold Coins.EconomicReadback at read
  rw [h.bound.body] at read
  cases detail : e.detail with
  | old _ => rw [detail] at read; contradiction
  | modern env projection cb =>
    rw [detail] at read
    obtain ⟨rfl,rfl,_,_,_,_,_,link,policy,_,direction,_,_,_,_,flow⟩ := read
    exact ⟨link,policy,direction,e,found,same,flow⟩

theorem Planned.coverage {p q plan j x r v roots s bs answers} (h : Planned p q plan j x r v roots s bs)
    (covered : Covered plan answers) {b} (member : b ∈ bs) :
    ∃ a ∈ answers, a.job = job q.parent.economics.cut s b ∧ a.checked = true ∧
      ∀ receipt ∈ a.receipts, receipt.accepted = true := by
  have mem : job q.parent.economics.cut s b ∈ plan.rows.flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_of_getElem? h.scheduled, List.mem_map.mpr ⟨b,member,rfl⟩⟩
  rw [← covered.order] at mem
  obtain ⟨a,ma,eq⟩ := List.mem_map.mp mem
  exact ⟨a,ma,eq,covered.inputs a ma,covered.accepted a ma⟩

end Zcash.Experimental.NU8.Authorization.Shielded
