module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Inventory
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSource
public import Zcash.Transaction.V7.Shielded.IndexProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas

open Zcash.Types Zcash.Encoding.Fields Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Experimental.NU8.Acceptance.MixedShielded (OldPool OldRow Evidence association)
open Zcash.Experimental.NU8.Acceptance.Pallas (Expected)
open Zcash.Primitives.Blake2b256
open Zcash.Pools.Orchard
open Zcash.Transaction.V7.Shielded
open Zcash.Transaction.Digest.V7 (Joined Computed ContextBytes CoinsMatch shieldedSite)

/-- The canonical contiguous part of the mixed job list for one transaction. -/
def rowJobs : MixedShielded.Row → List MixedJob
  | .old r => r.pools.map (MixedShielded.Job.old r)
  | .modern js => js.map MixedShielded.Job.modern

def jobIndex (plan : MixedShielded.Plan) (i k : Nat) : Nat :=
  ((plan.rows.take i).flatMap rowJobs).length + k

private theorem flat_at {α β : Type} {xs : List α} {f : α → List β} {i k : Nat} {a : α} {b : β}
    (row : xs[i]? = some a) (slot : (f a)[k]? = some b) :
    (xs.flatMap f)[((xs.take i).flatMap f).length + k]? = some b := by
  induction xs generalizing i with
  | nil => simp at row
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at row
      subst first
      have within := (List.getElem?_eq_some_iff.mp slot).1
      simpa [List.getElem?_append_left, within] using slot
    | succ i =>
      have later := ih (i := i) (by simpa using row)
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega)]
      simpa using later

theorem job_at {plan : MixedShielded.Plan} {i k : Nat} {row : MixedShielded.Row}
    {j : MixedJob} (atRow : plan.rows[i]? = some row)
    (slot : (rowJobs row)[k]? = some j) : (MixedShielded.jobs plan)[jobIndex plan i k]? = some j :=
  flat_at atRow slot

private theorem earlier_row {plan : MixedShielded.Plan} {i k m : Nat} {row : MixedShielded.Row}
    (atRow : plan.rows[i]? = some row) (inside : k < (rowJobs row).length) (before : i < m) :
    jobIndex plan i k < ((plan.rows.take m).flatMap rowJobs).length := by
  have enough : ((plan.rows.take (i + 1)).flatMap rowJobs).length ≤
      ((plan.rows.take m).flatMap rowJobs).length := by
    have split := List.take_append_drop (i + 1) (plan.rows.take m)
    rw [List.take_take, Nat.min_eq_left before] at split
    have lengths := congrArg (fun rs => (rs.flatMap rowJobs).length) split
    simp only [List.flatMap_append, List.length_append] at lengths
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq lengths)
  rw [List.take_add_one, atRow, List.flatMap_append, List.length_append] at enough
  simp only [Option.toList_some, List.flatMap_singleton] at enough
  unfold jobIndex
  omega

/-- Distinct original transaction/slot coordinates cannot alias one mixed
job index, including when some intervening transactions have no jobs. -/
theorem job_index_unique {plan : MixedShielded.Plan} {i k m l : Nat} {row row' : MixedShielded.Row}
    {j j' : MixedJob} (atRow : plan.rows[i]? = some row) (slot : (rowJobs row)[k]? = some j)
    (atRow' : plan.rows[m]? = some row') (slot' : (rowJobs row')[l]? = some j')
    (same : jobIndex plan i k = jobIndex plan m l) : i = m ∧ k = l := by
  rcases Nat.lt_trichotomy i m with earlier | rfl | later
  · have no := earlier_row atRow (List.getElem?_eq_some_iff.mp slot).1 earlier
    rw [same] at no
    unfold jobIndex at no
    omega
  · exact ⟨rfl, Nat.add_left_cancel same⟩
  · have no := earlier_row atRow' (List.getElem?_eq_some_iff.mp slot').1 later
    rw [← same] at no
    unfold jobIndex at no
    omega

private theorem flat_origin {α β : Type} {xs : List α} {f : α → List β} {n : Nat} {b : β}
    (hit : (xs.flatMap f)[n]? = some b) :
    ∃ i k a, xs[i]? = some a ∧ (f a)[k]? = some b ∧ n = ((xs.take i).flatMap f).length + k := by
  induction xs generalizing n with
  | nil => simp at hit
  | cons first rest ih =>
    by_cases within : n < (f first).length
    · refine ⟨0,n,first,rfl,?_,by simp⟩
      simpa only [List.flatMap_cons, List.getElem?_append_left within] using hit
    · have after := Nat.le_of_not_gt within
      simp only [List.flatMap_cons, List.getElem?_append_right after] at hit
      obtain ⟨i,k,a,row,slot,index⟩ := ih hit
      refine ⟨i+1,k,a,row,slot,?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

/-- No mixed job lacks a physical source row, and its local slot plus the
prefix of earlier rows is the actual mixed index. -/
theorem job_origin {p plan n j} (prepared : MixedShielded.prepare p = .ok plan)
    (found : (MixedShielded.jobs plan)[n]? = some j) :
    ∃ i k tx r sig row, p.block.view.transactions[i]? = some tx ∧
      p.proposal.rows[i]? = some r ∧ p.proposal.signatures[i]? = some sig ∧
      MixedShielded.row p.request.parent.economics.cut i tx r sig = .ok row ∧
      plan.rows[i]? = some row ∧ (rowJobs row)[k]? = some j ∧ n = jobIndex plan i k := by
  obtain ⟨i,k,row,hRow,slot,index⟩ := flat_origin (f := rowJobs) found
  have within := (List.getElem?_eq_some_iff.mp hRow).1
  rw [MixedShielded.prepare_length prepared] at within
  have hit : p.block.view.transactions[i]? = some p.block.view.transactions[i] := by simp
  obtain ⟨r,sig,out,atR,atSig,atOut,h⟩ := MixedShielded.prepare_at prepared hit
  rw [hRow] at atOut
  cases atOut
  exact ⟨i,k,_,r,sig,row,hit,atR,atSig,h,hRow,slot,index⟩

structure ResolvedOccurrence (p : Policy.Prepared) (i : Nat) (tx : Block.Wire.Tx)
    (r : Coins.Resolved) : Prop where
  block : ∃ br, p.block.rows[i]? = some br ∧ br.ordinal = i ∧ br.source = tx.source ∧
    r.frame.txid = br.txid ∧ Coins.Original p.request.parameters (Block.Resolver.occurrence br) r.frame
  request : r.frame.request = ⟨i, tx.source, .all⟩
  aligned : Coins.Aligned r.frame.inputs r.spent

theorem resolved_occurrence {sha q p plan i tx r} (source : Policy.PreparedFrom sha q p)
    (prepared : MixedShielded.prepare p = .ok plan) (hit : p.block.view.transactions[i]? = some tx)
    (resolved : p.proposal.rows[i]? = some r) : ResolvedOccurrence p i tx r := by
  obtain ⟨br,r',_,_,blockAt,resolvedAt,_,_,ord,src,request,identity,original,aligned,_⟩ :=
    MixedShielded.original_at source prepared hit
  rw [resolved] at resolvedAt; cases resolvedAt
  exact ⟨⟨br,blockAt,ord,src,identity,original⟩,request,aligned⟩

/-- All premises connecting the local invocation operands to the actual
preflight and original evidence; no native signature truth is required. -/
structure Matched (j : MixedJob) (e : Evidence) (x : Expected) : Prop where
  associated : association j e = true
  calls : e.receipts.map Receipt.call = x.calls
  key : e.derived = x.derived
  fold : j.BindingFold Zcash.Primitives.Pallas.group e

theorem matched_of_check {j e x}
    {checkedJob : Pallas.PreparedJob Zcash.Validation.Historical.Pallas.realization j}
    (associated : association j e = true) (check : checkedJob.check e = true)
    (expected : checkedJob.expected = some x) : Matched j e x :=
  ⟨associated, (checkedJob.calls check expected).2, (checkedJob.calls check expected).1,
    checkedJob.bindingFold check⟩

/-- V7 ownership and complete unfiltered signing schedule at an original
transaction occurrence. -/
structure ModernSource (p : Policy.Prepared) (plan : MixedShielded.Plan) (i : Nat)
    (tx : Zcash.Transaction.V7.Envelope.View) (r : Coins.Resolved) (v : Joined)
    (s : Computed) (bs : List Bundle) : Prop where
  coins : ResolvedOccurrence p i (.v7 tx) r
  bound : ∃ input roots, Authorization.Bound p.flight.context.profile p.request p.proposal i input r v roots s
  bounded : v.envelope = {tx with cursor := (Block.Wire.Tx.v7 tx).source}
  inventory : Inventory (required v) (messages s) bs
  scheduled : plan.rows[i]? = some (.modern (bs.map (job p.request.parent.economics.cut s)))

theorem original_modern_source {sha q p plan i tx r v roots} (source : Policy.PreparedFrom sha q p)
    (prepared : MixedShielded.prepare p = .ok plan) (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots) :
    ∃ s bs, ModernSource p plan i tx r v s bs := by
  obtain ⟨input,s,bs,bound,inventory,scheduled⟩ :=
    MixedShielded.original_modern_inventory source prepared hit resolved body
  obtain ⟨r',sig,out,atR,atSig,_,dispatch⟩ := MixedShielded.prepare_at prepared hit
  rw [resolved] at atR; cases atR
  rw [bound.signed] at atSig; cases atSig
  refine ⟨s,bs,resolved_occurrence source prepared hit resolved,⟨input,roots,bound⟩,?_,inventory,scheduled⟩
  simp only [MixedShielded.row, body] at dispatch
  split at dispatch
  · contradiction
  · split at dispatch
    · contradiction
    · rename_i h
      exact Decidable.not_not.mp (not_or.mp (not_or.mp h).2).1

/-- A V7 occurrence itself determines its resolver row and complete original
signing inventory; the reader need not supply a signing query or coin vector. -/
theorem prepared_modern_source {sha q p plan i tx} (source : Policy.PreparedFrom sha q p)
    (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.v7 tx)) :
    ∃ r v roots s bs, p.proposal.rows[i]? = some r ∧ r.frame.body = .modern v roots ∧
      ModernSource p plan i tx r v s bs := by
  obtain ⟨r,_,_,atR,_,_,dispatch⟩ := MixedShielded.prepare_at prepared hit
  cases body : r.frame.body with
  | old legacy =>
    simp only [MixedShielded.row, body] at dispatch
    split at dispatch <;> contradiction
  | modern v roots =>
    obtain ⟨s,bs,src⟩ := original_modern_source source prepared hit atR body
    exact ⟨r,v,roots,s,bs,atR,body,src⟩

private theorem same_slot {α : Type} {xs : List α} (unique : xs.Nodup)
    {k l : Nat} {a : α} (left : xs[k]? = some a) (right : xs[l]? = some a) : k = l := by
  induction xs generalizing k l with
  | nil => simp at left
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    cases k <;> cases l
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at left
      subst a
      exact (absent (List.mem_of_getElem? right)).elim
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at right
      subst a
      exact (absent (List.mem_of_getElem? left)).elim
    · exact congrArg Nat.succ (ih tail left right)

private theorem required_nodup (v : Joined) : (required v).Nodup := by
  cases h₁ : v.shielded.sapling <;> cases h₂ : v.shielded.orchard <;> cases h₃ : v.shielded.ironwood <;>
    simp [required, h₁, h₂, h₃, List.nodup_cons]

private theorem protocol_required {v : Joined} {pool owner} :
    Required.protocol pool owner ∈ required v ↔ v.shielded.protocol pool = some owner := by
  cases pool <;> simp [required, Projection.protocol]

theorem ModernSource.jobAt {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {k : Nat} {b : Bundle} (slot : bs[k]? = some b) :
    (MixedShielded.jobs plan)[jobIndex plan i k]? = some (.modern (job p.request.parent.economics.cut s b)) :=
  job_at src.scheduled (by simp [rowJobs, List.getElem?_map, slot])

theorem ModernSource.jobOrdinal {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    (b : Bundle) : (job p.request.parent.economics.cut s b).ordinal = i := by
  obtain ⟨_,_,bound⟩ := src.bound
  simp only [job, bound.computation.query, Coins.signingQuery, bound.ordinal]

/-- Every present original Orchard or Ironwood owner has a unique slot,
and an absent pool has none. This is ordinal readback, not a count. -/
theorem ModernSource.poolAt {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {pool owner} : v.shielded.protocol pool = some owner ↔
    ∃ (k : Nat) (a : ActionPlan), bs[k]? = some (.protocol a) ∧ a.pool = pool ∧ a.source = owner ∧
      ∀ (l : Nat) (b : ActionPlan), bs[l]? = some (.protocol b) → b.pool = pool → l = k := by
  constructor
  · intro present
    have req := protocol_required.mpr present
    rw [← src.inventory.owners] at req
    obtain ⟨b, member, same⟩ := List.mem_map.mp req
    obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp member
    cases b with
    | sapling b => contradiction
    | protocol a =>
      simp only [Bundle.required, Required.protocol.injEq] at same
      refine ⟨k,a,slot,same.1,same.2,?_⟩
      intro l b other poolEq
      have another : Required.protocol b.pool b.source ∈ required v := by
        rw [← src.inventory.owners]
        exact List.mem_map.mpr ⟨_,List.mem_of_getElem? other,rfl⟩
      have otherOwner := protocol_required.mp another
      rw [poolEq, present] at otherOwner
      have sourceEq := (Option.some.inj otherOwner).symm
      apply same_slot (required_nodup v) (a := Required.protocol pool owner)
      · rw [← src.inventory.owners]; simp [List.getElem?_map, other, Bundle.required, poolEq, sourceEq]
      · rw [← src.inventory.owners]; simp [List.getElem?_map, slot, Bundle.required, same.1, same.2]
  · rintro ⟨k,a,slot,rfl,rfl,_⟩
    apply protocol_required.mp
    rw [← src.inventory.owners]
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? slot,rfl⟩

theorem ModernSource.absent {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {pool : Pool} (absent : v.shielded.protocol pool = none) {k : Nat} {a : ActionPlan}
    (slot : bs[k]? = some (.protocol a)) : a.pool ≠ pool := by
  intro same
  have member : Required.protocol a.pool a.source ∈ required v := by
    rw [← src.inventory.owners]
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? slot,rfl⟩
  have present := protocol_required.mp member
  rw [same, absent] at present
  contradiction

theorem ModernSource.bundleSource {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {k : Nat} {a : ActionPlan} (slot : bs[k]? = some (.protocol a)) :
    a.source.owner.Original v.envelope a.pool.typeId ∧
    Protocol.BodySpec a.pool a.source.owner.effectCursor a.source.owner.authCursor a.source.body ∧
    (Bundle.protocol a).Layout := by
  have member := List.mem_of_getElem? slot
  have req : Required.protocol a.pool a.source ∈ required v := by
    rw [← src.inventory.owners]
    exact List.mem_map.mpr ⟨_,member,rfl⟩
  obtain ⟨_,_,bound⟩ := src.bound
  have whole := bound.computation.ready.original
  rw [bound.view] at whole
  have check := whole.shielded.protocol a.pool
  rw [protocol_required.mp req, Zcash.Transaction.V7.Shielded.SelectionSpec] at check
  exact ⟨whole.shieldedEnvelope ▸ check.1,check.2,src.inventory.layout _ member⟩

theorem ModernSource.bindingBalance {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {k : Nat} {a : ActionPlan} (slot : bs[k]? = some (.protocol a)) :
    a.source.owner.balance = Fees.delta v.envelope a.pool.typeId ∧
      Zcash.Pools.Orchard.Statement.SignedBalance a.source.owner.balance := by
  have delta := (src.bundleSource slot).1.2.2.2.2
  have balance : a.source.owner.balance = Fees.delta v.envelope a.pool.typeId := by
    simp only [Owner.balance, Owner.physical, Fees.delta, Zcash.Transaction.V7.Envelope.Join.deltaValue]
    rw [delta]
    cases a.source.owner.delta <;> rfl
  refine ⟨balance,?_⟩
  rw [balance]
  obtain ⟨_,_,bound⟩ := src.bound
  have whole := bound.computation.ready.original
  rw [bound.view] at whole
  obtain ⟨_,wire,_⟩ := whole.envelope
  cases found : Zcash.Transaction.V7.Envelope.lookup v.envelope.deltas a.pool.typeId with
  | none =>
    rw [Fees.delta, v.envelope.join_delta_absent _ found]
    unfold Zcash.Pools.Orchard.Statement.SignedBalance
    decide
  | some loc =>
    obtain ⟨index,value⟩ := loc
    have read := (wire.delta_lookup_source found).1
    change Zcash.Pools.Orchard.Statement.SignedBalance ((v.envelope.join a.pool.typeId).deltaValue)
    rw [Zcash.Transaction.V7.Envelope.View.join, found]
    change Zcash.Pools.Orchard.Statement.SignedBalance value.item.body
    rw [read]
    exact signedI64Value_in_range _ _

/-- The digest is selected at the exact local site of the owning bundle,
from the exhaustive original schedule and whole typed legacy/PQ vector. -/
def SiteMessage (i : Nat) (r : Coins.Resolved) (v : Joined) (s : Computed) (u : SignedSite) : Prop :=
  CoinsMatch v i (Coins.signingCoins r) ∧ (shieldedSite u.site).info = ByteArray.mk #[0] ∧
  ∃ bytes, ContextBytes v (Coins.signingCoins r) (shieldedSite u.site) bytes ∧
    u.message = Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
      (Zcash.Transaction.Digest.V7.Meaning.preimage Model.hash s.result.txid
        (Coins.signingCoins r) ⟨shieldedSite u.site, bytes⟩)

theorem ModernSource.messageAt {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {k n : Nat} {b : Bundle} {u : SignedSite}
    (slot : bs[k]? = some b) (site : b.signed[n]? = some u) : SiteMessage i r v s u := by
  obtain ⟨_,_,bound⟩ := src.bound
  exact MixedShielded.modern_message_at bound src.inventory (flat_at slot site)

private theorem record_payload {u : UseSite} {a b : Cursor}
    (wire : Zcash.Transaction.V7.Shielded.RecordSpec a u.record b)
    (same : a.bytes = u.owner.authCursor.bytes) (metadata : (shieldedSite u).info = ByteArray.mk #[0]) :
    u.variant = some 0 ∧ (u.record.signature.extract u.owner.authCursor.bytes).size = 64 := by
  obtain ⟨⟨middle, info, signature⟩, _⟩ := wire
  obtain ⟨count, after, header, payload⟩ := info
  have infoBytes : after.bytes = u.owner.authCursor.bytes := header.consumes.bytes_eq.trans same
  have middleBytes : middle.bytes = u.owner.authCursor.bytes := payload.1.bytes_eq.trans infoBytes
  have valid : u.record.info.ValidFor u.owner.authCursor.bytes := by
    simpa [infoBytes] using bytesSpec_span_valid payload
  have sigValid : u.record.signature.ValidFor u.owner.authCursor.bytes := by
    simpa [middleBytes] using bytesSpec_span_valid signature
  refine ⟨?_, by rw [Span.extract_size sigValid, bytesSpec_length signature]⟩
  change u.record.info.extract u.owner.authCursor.bytes = _ at metadata
  have positive : 0 < (u.record.info.extract u.owner.authCursor.bytes).size := by rw [metadata]; decide
  have within : u.record.info.start < u.owner.authCursor.bytes.size := by
    rw [Span.extract_size valid] at positive
    unfold Span.length at positive
    rcases valid with ⟨ordered, bounded⟩
    omega
  have first : (u.record.info.extract u.owner.authCursor.bytes)[0]? = u.owner.authCursor.bytes[u.record.info.start]? := by
    rw [getElem?_pos (u.record.info.extract u.owner.authCursor.bytes) 0 positive,
      getElem?_pos u.owner.authCursor.bytes u.record.info.start within]
    congr 1
    change (u.owner.authCursor.bytes.extract u.record.info.start u.record.info.stop)[0] = _
    have read := ByteArray.getElem_extract (b := u.owner.authCursor.bytes)
      (start := u.record.info.start) (stop := u.record.info.stop) positive
    simpa only [Nat.add_zero] using read
  change u.owner.authCursor.bytes[u.record.info.start]? = some 0
  rw [← first, metadata]
  rfl

private theorem source_bytes {tx : Zcash.Transaction.V7.Envelope.View} {v : Joined} {pool : Nat} {owner : Owner}
    (original : owner.Original v.envelope pool)
    (bounded : v.envelope = {tx with cursor := (Block.Wire.Tx.v7 tx).source}) :
    owner.authCursor.bytes = tx.cursor.bytes := by
  change owner.envelope.cursor.bytes = _
  rw [original.2.1, bounded]
  rfl

private theorem bundle_action_at {a : ActionPlan} {n : Nat} {effect : WireV5.Action.View}
    (layout : (Bundle.protocol a).Layout)
    (wire : Protocol.BodySpec a.pool a.source.owner.effectCursor a.source.owner.authCursor a.source.body)
    (hit : a.source.body.effects.actions[n]? = some effect) :
    ∃ action record start stop, a.actions[n]? = some action ∧ action.effect = effect ∧
      a.source.body.auth.actionSigs[n]? = some record ∧
      action.auth.site = ⟨a.source.owner, .action n effect.span a.source.body.auth.proof, record⟩ ∧
      Zcash.Transaction.V7.Shielded.RecordSpec start record stop ∧ start.bytes = a.source.owner.authCursor.bytes := by
  have effects := layout.1
  have mapped := hit
  rw [← effects, List.getElem?_map] at mapped
  obtain ⟨action,atA,eq⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨record,_,_,start,stop,_,_,_,atR,_,_,_,_,_,_,_,_,recordSpec,located⟩ := wire.action hit
  have same : (a.source.body.effects.actions.zip a.source.body.auth.actionSigs)[n]? = some (effect, record) := by
    obtain ⟨ha,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp atR
    exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp⟩
  have site := congrArg (fun sites : List UseSite => sites[n]?) layout.2.1
  refine ⟨action,record,start,stop,atA,eq,atR,?_,recordSpec,located.1⟩
  simpa [List.getElem?_map, atA, actionSites, List.getElem?_zipIdx, same] using site

/-- Exact execution projection for one original V7 bundle: aggregate and
Sapling are excluded, bindings cannot be omitted, and the original source
record and per-site digest can be read back at each local ordinal. -/
structure ModernUses (i : Nat) (tx : Zcash.Transaction.V7.Envelope.View) (r : Coins.Resolved)
    (v : Joined) (s : Computed) (n : Nat) (j : MixedJob) (a : ActionPlan) (x : Expected) : Prop where
  owner : a.source.owner.Original v.envelope a.pool.typeId
  balance : a.source.owner.balance = Fees.delta v.envelope a.pool.typeId
  signed : Zcash.Pools.Orchard.Statement.SignedBalance a.source.owner.balance
  exactCalls : operations n j x.calls = modernOperations n j a x.derived
  ordinals : OrdinalInventory (operations n j x.calls) a.source.body.effects.actions.length
  fold : MixedShielded.ActionFold Zcash.Primitives.Pallas.group
    (a.source.body.effects.actions.map (·.cv)) a.source.owner.balance x.derived
  actionAt : ∀ {k : Nat} {effect : WireV5.Action.View}, a.source.body.effects.actions[k]? = some effect →
    ∃ (action : Action) (record : Record), a.actions[k]? = some action ∧ action.effect = effect ∧
      a.source.body.auth.actionSigs[k]? = some record ∧
      action.auth.site = ⟨a.source.owner, .action k effect.span a.source.body.auth.proof, record⟩ ∧
      action.auth.site.variant = some 0 ∧ SiteMessage i r v s action.auth ∧
      (record.signature.extract tx.cursor.bytes).size = 64 ∧
      (operations n j x.calls)[k]? = some
        ⟨n,j,some k,effect.rk,action.auth.message,record.signature.extract tx.cursor.bytes⟩
  bindingAt : a.binding.site = protocolBinding a.source ∧ a.binding.site.variant = some 0 ∧
    SiteMessage i r v s a.binding ∧ (a.source.body.auth.binding.signature.extract tx.cursor.bytes).size = 64 ∧
    (operations n j x.calls)[a.source.body.effects.actions.length]? = some
      ⟨n,j,none,x.derived,a.binding.message,a.source.body.auth.binding.signature.extract tx.cursor.bytes⟩

theorem ModernSource.local_inventory_at {p plan i tx r v s bs} (src : ModernSource p plan i tx r v s bs)
    {k : Nat} {a : ActionPlan} {e : Evidence} {x : Expected} (slot : bs[k]? = some (.protocol a))
    (matched : Matched (.modern (job p.request.parent.economics.cut s (.protocol a))) e x) :
    ModernUses i tx r v s (jobIndex plan i k) (.modern (job p.request.parent.economics.cut s (.protocol a))) a x := by
  let j := job p.request.parent.economics.cut s (.protocol a)
  let n := jobIndex plan i k
  obtain ⟨owner,wire,layout⟩ := src.bundleSource slot
  obtain ⟨exactCalls,fold⟩ := modern_inventory n (j := j) rfl matched.associated matched.calls matched.key matched.fold
  have count : a.actions.length = a.source.body.effects.actions.length := by
    simpa only [List.length_map] using congrArg List.length layout.1
  have bytes := source_bytes owner src.bounded
  obtain ⟨balance,signedBalance⟩ := src.bindingBalance slot
  refine ⟨owner,balance,signedBalance,exactCalls,?_,?_,?_,?_⟩
  · rw [exactCalls, ← count]; exact modern_ordinals _ _ _ _
  · rw [← layout.1, List.map_map]; exact fold
  · intro t effect hit
    obtain ⟨action,record,start,stop,atA,effectEq,atR,site,recordSpec,same⟩ := bundle_action_at layout wire hit
    have inside := (List.getElem?_eq_some_iff.mp atA).1
    have signed : (Bundle.protocol a).signed[t]? = some action.auth := by
      unfold Bundle.signed
      rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, atA]
      rfl
    have msg := src.messageAt slot signed
    have rs : Zcash.Transaction.V7.Shielded.RecordSpec start action.auth.site.record stop := by rw [site]; exact recordSpec
    have same' : start.bytes = action.auth.site.owner.authCursor.bytes := by rw [site]; exact same
    obtain ⟨variant,width⟩ := record_payload rs same' msg.2.1
    have payload : action.auth.signature = record.signature.extract tx.cursor.bytes := by
      unfold SignedSite.signature
      rw [site]; exact congrArg record.signature.extract bytes
    refine ⟨action,record,atA,effectEq,atR,site,variant,msg,?_,?_⟩
    · change action.auth.signature.size = 64 at width
      simpa only [payload] using width
    · rw [exactCalls]; simpa only [effectEq,payload] using modern_action_at (i := n) (j := .modern j) (key := x.derived) atA
  · have site := layout.2.2
    have signed : (Bundle.protocol a).signed[a.actions.length]? = some a.binding := by
      unfold Bundle.signed
      rw [List.getElem?_append_right (by simp)]
      simp
    have msg := src.messageAt slot signed
    obtain ⟨start,stop,recordSpec,located⟩ := wire.binding
    have rs : Zcash.Transaction.V7.Shielded.RecordSpec start a.binding.site.record stop := by
      rw [site]; exact recordSpec
    have same : start.bytes = a.binding.site.owner.authCursor.bytes := by rw [site]; exact located.1
    obtain ⟨variant,width⟩ := record_payload rs same msg.2.1
    have payload : a.binding.signature = a.source.body.auth.binding.signature.extract tx.cursor.bytes := by
      unfold SignedSite.signature
      rw [site]; exact congrArg a.source.body.auth.binding.signature.extract bytes
    refine ⟨site,variant,msg,?_,?_⟩
    · change a.binding.signature.size = 64 at width
      simpa only [payload] using width
    · rw [exactCalls, ← count]; simpa only [payload] using modern_binding_at n (.modern j) a x.derived

/-- Single external entry point for a present V7 pool. Each evidence and
expected-call witness is read at the same unique flattened job index. -/
theorem original_modern_pool_inventory {sha q p plan i tx r v roots pool owner} {es : List Evidence}
    (source : Policy.PreparedFrom sha q p) (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.protocol pool = some owner)
    (matched : ∀ (n : Nat) (j : MixedJob), (MixedShielded.jobs plan)[n]? = some j → j.pool ≠ .sapling →
      ∃ e x, es[n]? = some e ∧ Matched j e x) :
    ∃ s bs k a e x, ModernSource p plan i tx r v s bs ∧ bs[k]? = some (.protocol a) ∧
      a.pool = pool ∧ a.source = owner ∧
      let j : MixedJob := .modern (job p.request.parent.economics.cut s (.protocol a))
      (MixedShielded.jobs plan)[jobIndex plan i k]? = some j ∧ es[jobIndex plan i k]? = some e ∧
      Matched j e x ∧ ModernUses i tx r v s (jobIndex plan i k) j a x := by
  obtain ⟨s,bs,src⟩ := original_modern_source source prepared hit resolved body
  obtain ⟨k,a,slot,poolEq,ownerEq,_⟩ := src.poolAt.mp present
  have jobAt := src.jobAt slot
  have actionJob : (MixedShielded.Job.modern (job p.request.parent.economics.cut s (.protocol a))).pool ≠ .sapling := by
    cases hp : a.pool <;> simp [MixedShielded.Job.pool, job, hp]
  obtain ⟨e,x,atE,checked⟩ := matched _ _ jobAt actionJob
  exact ⟨s,bs,k,a,e,x,src,slot,poolEq,ownerEq,jobAt,atE,checked,src.local_inventory_at slot checked⟩

private def oldPresent (v : MixedShielded.OldView) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) :
    Bool := ((v.region pool).bind (·.tail)).isSome

private theorem old_present_iff {v : MixedShielded.OldView} {pool} :
    oldPresent v pool = true ↔ ∃ component tail, v.region pool = some component ∧ component.tail = some tail := by
  cases h : v.region pool with
  | none => simp [oldPresent, h]
  | some c => cases hc : c.tail <;> simp [oldPresent, h, hc]

private theorem old_pools_shape (v : MixedShielded.OldView) :
    MixedShielded.pools v =
      (if (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).bindingSig.isSome then [.sapling] else []) ++
      (if oldPresent v .orchard then [.orchard] else []) ++
      (if oldPresent v .ironwood then [.ironwood] else []) := by
  cases ha : v.region .orchard <;> cases hb : v.region .ironwood <;> simp [MixedShielded.pools, oldPresent, ha, hb]

/-- Exact old pool scheduling: no V5 Ironwood pool, no bundle without a tail,
and no duplicate occurrence of either eligible Action pool. -/
theorem old_pool_slot {v : MixedShielded.OldView} (ironwood : Bool) :
    (∃ component tail, v.region (historicalPool ironwood) = some component ∧ component.tail = some tail) ↔
      ∃ k : Nat, (MixedShielded.pools v)[k]? = some (oldActionPool ironwood) ∧
        ∀ l : Nat, (MixedShielded.pools v)[l]? = some (oldActionPool ironwood) → l = k := by
  have unique : (MixedShielded.pools v).Nodup := by
    rw [old_pools_shape]
    split <;> split <;> split <;> simp [List.nodup_cons]
  have present : oldActionPool ironwood ∈ MixedShielded.pools v ↔ oldPresent v (historicalPool ironwood) = true := by
    rw [old_pools_shape]
    cases ironwood <;> split <;> split <;> split <;> simp_all [oldActionPool, historicalPool]
  rw [← old_present_iff, ← present]
  constructor
  · intro h
    obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp h
    exact ⟨k,slot,fun _ other => same_slot unique other slot⟩
  · rintro ⟨k,slot,_⟩
    exact List.mem_of_getElem? slot

/-- Original V5/V6 source, exact typed legacy vector, common message, mixed
job index, original raw signature records, and signed binding fold. -/
theorem original_old_pool_inventory {sha q p plan i v r b} {es : List Evidence}
    (source : Policy.PreparedFrom sha q p) (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .old b)
    (ironwood : Bool)
    (present : ∃ component tail, v.region (historicalPool ironwood) = some component ∧ component.tail = some tail)
    (matched : ∀ (n : Nat) (j : MixedJob), (MixedShielded.jobs plan)[n]? = some j → j.pool ≠ .sapling →
      ∃ e x, es[n]? = some e ∧ Matched j e x) :
    ∃ outputs message k e x component tail,
      let row : OldRow := ⟨i,r,v,outputs,message,MixedShielded.pools v⟩
      let j : MixedJob := .old row (oldActionPool ironwood)
      ResolvedOccurrence p i (.old v.supported) r ∧
      MixedShielded.LegacyPrevious r.spent outputs ∧ v.CommonMessage Model.hash outputs message ∧
      plan.rows[i]? = some (.old row) ∧ (MixedShielded.pools v)[k]? = some (oldActionPool ironwood) ∧
      (MixedShielded.jobs plan)[jobIndex plan i k]? = some j ∧ es[jobIndex plan i k]? = some e ∧
      Matched j e x ∧ OldInventory (jobIndex plan i k) row ironwood x component tail := by
  obtain ⟨outputs,message,previous,common,scheduled⟩ := MixedShielded.original_old_vector source prepared hit resolved body
  obtain ⟨k,slot,_⟩ := (old_pool_slot ironwood).mp present
  let row : OldRow := ⟨i,r,v,outputs,message,MixedShielded.pools v⟩
  have jobAt : (MixedShielded.jobs plan)[jobIndex plan i k]? = some (.old row (oldActionPool ironwood)) :=
    job_at scheduled (by simp [rowJobs, row, List.getElem?_map, slot])
  have actionJob : (MixedShielded.Job.old row (oldActionPool ironwood)).pool ≠ .sapling := by
    cases ironwood <;> simp [MixedShielded.Job.pool, oldActionPool]
  obtain ⟨e,x,atE,checked⟩ := matched _ _ jobAt actionJob
  obtain ⟨component,tail,inventory⟩ := old_inventory _ ironwood checked.associated checked.calls checked.key checked.fold
  exact ⟨outputs,message,k,e,x,component,tail,resolved_occurrence source prepared hit resolved,
    previous,common,scheduled,slot,jobAt,atE,checked,inventory⟩

end Zcash.Experimental.NU8.Acceptance.RedPallas
