module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedMessageProofs
public import Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs
public import Zcash.Experimental.NU8.Policy.Proofs
public import Zcash.Experimental.NU8.Block.WireProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Experimental.NU8
open Zcash.Transaction.Digest.V7

/-- The selected original occurrence and its resolver and signing rows share
one physical index. This is the policy source relation, not the finisher. -/
theorem original_at {sha q p plan} (source : Policy.PreparedFrom sha q p)
    (prepared : prepare p = .ok plan) {i : Nat} {tx}
    (hit : p.block.view.transactions[i]? = some tx) :
    ∃ blockRow resolved signature scheduled,
      p.block.rows[i]? = some blockRow ∧ p.proposal.rows[i]? = some resolved ∧
      p.proposal.signatures[i]? = some signature ∧ plan.rows[i]? = some scheduled ∧
      blockRow.ordinal = i ∧ blockRow.source = tx.source ∧
      resolved.frame.request = ⟨i, tx.source, .all⟩ ∧
      resolved.frame.txid = blockRow.txid ∧
      Coins.Original p.request.parameters (Block.Resolver.occurrence blockRow) resolved.frame ∧
      Coins.Aligned resolved.frame.inputs resolved.spent ∧
      row p.request.parent.economics.cut i tx resolved signature = .ok scheduled := by
  obtain ⟨_, _, blockRow, resolved, _, _, _, _, blockAt, resolvedAt, ord, src, request,
    identity, original, _, aligned⟩ := source.original hit
  obtain ⟨resolved',signature,scheduled,resolvedAt',signatureAt,scheduledAt,dispatch⟩ := prepare_at prepared hit
  rw [resolvedAt] at resolvedAt'
  cases resolvedAt'
  exact ⟨blockRow,resolved,signature,scheduled,blockAt,resolvedAt,signatureAt,scheduledAt,
    ord,src,request,identity,original,aligned,dispatch⟩

/-- The resolver's modern digest proof is available at the same original
ordinal and carries the complete per-site signing schedule. -/
theorem original_modern_bound {sha q p plan} (source : Policy.PreparedFrom sha q p)
    (prepared : prepare p = .ok plan) {i : Nat} {tx r view roots}
    (hit : p.block.view.transactions[i]? = some tx)
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) :
    ∃ x s, p.request.transactions[i]? = some x ∧
      Authorization.Bound p.flight.context.profile p.request p.proposal i x r view roots s := by
  obtain ⟨blockRow,r',signature,scheduled,blockAt,resolvedAt,_,_,_,_,_,_,_,_,_⟩ :=
    original_at source prepared hit
  rw [resolved] at resolvedAt
  cases resolvedAt
  have manifest := source.bindings.2.2.2.2.2.2.1
  have input : p.request.transactions[i]? = some (Block.Resolver.occurrence blockRow) := by
    rw [manifest]
    simp [Block.Resolver.manifest, blockAt]
  obtain ⟨s,bound⟩ := Authorization.bound source.submitted input resolved body
  exact ⟨_,s,input,bound⟩

theorem original_old_wire {sha q p} (source : Policy.PreparedFrom sha q p)
    {i : Nat} {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    (hit : p.block.view.transactions[i]? = some (.old v.supported)) : v.Wire := by
  have indexed := source.bindings.1.toInventory.wire.transaction_at hit
  cases v with
  | v5 v => exact indexed.1
  | v6 v => exact indexed.1

theorem dispatch_old {cut i r v b out}
    (body : r.frame.body = .old b)
    (ok : row cut i (.old v.supported) r none = .ok out) :
    old i r v = .ok out := by
  cases v with
  | v5 v =>
    simp only [row, body] at ok
    split at ok
    · contradiction
    · exact ok
  | v6 v =>
    simp only [row, body] at ok
    split at ok
    · contradiction
    · exact ok

/-- Under the actual block grammar, any old dispatch computes the independent
historical common-message relation over precisely its resolved vector. -/
theorem original_old_message {sha q p plan} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    {r : Coins.Resolved} {b : Fees.LegacyBody} {out : Row}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (signature : p.proposal.signatures[i]? = some none)
    (scheduled : plan.rows[i]? = some out)
    (body : r.frame.body = .old b) :
    ∃ outputs message, previous r = .ok outputs ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash outputs message ∧
      out = .old ⟨i,r,v,outputs,message,pools v⟩ := by
  obtain ⟨r',sig,out',hr,hs,ho,dispatch⟩ := prepare_at prepared hit
  rw [resolved] at hr; cases hr
  rw [signature] at hs; cases hs
  rw [scheduled] at ho; cases ho
  exact old_message_source (dispatch_old body dispatch) (original_old_wire source hit)

/-- No old signing result or scheduled row is supplied independently: both
are recovered from the actual prepared resolver proposal. -/
theorem original_old_message_derived {sha q p plan} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    {r : Coins.Resolved} {b : Fees.LegacyBody}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b) :
    ∃ outputs message,
      previous r = .ok outputs ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash outputs message ∧
      plan.rows[i]? = some (.old ⟨i,r,v,outputs,message,pools v⟩) := by
  have component := ((Authorization.submit_iff ..).mp source.submitted).2.2
  obtain ⟨_,_,_,_,_,_,_,_,signed,_⟩ := component
  obtain ⟨sig,atSig,meaning⟩ := signed.index resolved
  have none : sig = none := by simpa [Coins.Signed, body] using meaning
  subst sig
  obtain ⟨r',signature,out,atRow,atSignature,atPlan,_⟩ := prepare_at prepared hit
  rw [resolved] at atRow; cases atRow
  rw [atSig] at atSignature; cases atSignature
  obtain ⟨outputs,message,prev,common,same⟩ :=
    original_old_message source prepared hit resolved atSig atPlan body
  rw [same] at atPlan
  exact ⟨outputs,message,prev,common,atPlan⟩

theorem original_old_vector {sha q p plan} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    {r : Coins.Resolved} {b : Fees.LegacyBody}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b) :
    ∃ outputs message,
      LegacyPrevious r.spent outputs ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash outputs message ∧
      plan.rows[i]? = some (.old ⟨i,r,v,outputs,message,pools v⟩) := by
  obtain ⟨outputs,message,prev,common,scheduled⟩ :=
    original_old_message_derived source prepared hit resolved body
  exact ⟨outputs,message,previous_source prev,common,scheduled⟩

theorem dispatch_modern {cut i r v view roots s out}
    (body : r.frame.body = .modern view roots)
    (ok : row cut i (.v7 v) r (some s) = .ok out) :
    ∃ jobs, out = .modern jobs ∧ Authorization.Shielded.schedule cut (some s) = .ok jobs := by
  simp only [row, body] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases h : Authorization.Shielded.schedule cut (some s) with
      | error e => simp [h, Except.map] at ok
      | ok js =>
        simp [h, Except.map] at ok
        exact ⟨js,ok.symm,rfl⟩

/-- All V7 sites are allocated from the bound digest schedule, in the same
original ordinal and with the exact source inventory. -/
theorem original_modern_inventory {sha q p plan i tx r view roots}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) :
    ∃ x s bs, Authorization.Bound p.flight.context.profile p.request p.proposal i x r view roots s ∧
      Authorization.Shielded.Inventory (Authorization.Shielded.required view)
        (Authorization.Shielded.messages s) bs ∧
      plan.rows[i]? = some (.modern (bs.map (Authorization.Shielded.job p.request.parent.economics.cut s))) := by
  obtain ⟨x,s,_,bound⟩ := original_modern_bound source prepared hit resolved body
  obtain ⟨r',sig,out,hr,hs,ho,dispatch⟩ := prepare_at prepared hit
  rw [resolved] at hr; cases hr
  rw [bound.signed] at hs; cases hs
  obtain ⟨jobs,outEq,schedule⟩ := dispatch_modern body dispatch
  have allowed : Authorization.Shielded.CoinbaseAllowed view := by
    apply Decidable.byContradiction
    intro no
    simp [Authorization.Shielded.schedule, bound.view, no] at schedule
  have counts : ∀ t ∈ Authorization.Shielded.required view, t.Counts := by
    apply Decidable.byContradiction
    intro no
    simp [Authorization.Shielded.schedule, bound.view, allowed, no] at schedule
  obtain ⟨bs,inventory,built⟩ := Authorization.Shielded.construct bound allowed counts
  rw [built] at schedule
  cases schedule
  subst out
  exact ⟨x,s,bs,bound,inventory,ho⟩

/-- A scheduled shielded site uses its own source-derived V7 message and
the same entire resolved vector. The transparent prefix does not shift the
site's local index. -/
theorem modern_message_at {profile request proposal i x r view roots s bs}
    (bound : Authorization.Bound profile request proposal i x r view roots s)
    (inv : Authorization.Shielded.Inventory (Authorization.Shielded.required view)
      (Authorization.Shielded.messages s) bs)
    {j : Nat} {u : Authorization.Shielded.SignedSite}
    (hit : (bs.flatMap Authorization.Shielded.Bundle.signed)[j]? = some u) :
    CoinsMatch view i (Coins.signingCoins r) ∧
      (shieldedSite u.site).info = ByteArray.mk #[0] ∧
      ∃ bytes, ContextBytes view (Coins.signingCoins r) (shieldedSite u.site) bytes ∧
        u.message = Zcash.Primitives.Blake2b256.Model.hash
          (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
          (Meaning.preimage Zcash.Primitives.Blake2b256.Model.hash s.result.txid
            (Coins.signingCoins r) ⟨shieldedSite u.site,bytes⟩) := by
  have all := bound.computation.all_sites (coins := Coins.signingCoins r) (by
    simp only [Coins.signingQuery, bound.selection])
  simp only [bound.view, Coins.signingQuery, bound.ordinal] at all
  have loc : (inventory view)[(Authorization.Shielded.transparentSites view).length + j]? =
      some (shieldedSite u.site) := by
    rw [Authorization.Shielded.inventory_split, List.getElem?_append_right (by omega), ← inv.sites]
    simp [List.getElem?_map,hit]
  obtain ⟨metadata,bytes,ctx,digest⟩ := all.2.2 _ _ loc
  have same := congrArg (fun ds : List Zcash.Primitives.Blake2b256.Digest => ds[j]?) inv.messagesAt
  simp only [List.getElem?_map,hit,Option.map_some,Authorization.Shielded.messages,bound.view,
    List.getElem?_drop,digest,Option.some.injEq] at same
  exact ⟨all.1,metadata,bytes,ctx,same⟩

/-- Each original V7 bundle, including output-only and zero-delta bundles,
has a separately associated and accepted primitive transcript. -/
theorem original_modern_coverage {sha q p plan i tx r view roots es}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (accepted : finish plan es = .ok ())
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) :
    ∃ x s bs, Authorization.Bound p.flight.context.profile p.request p.proposal i x r view roots s ∧
      Authorization.Shielded.Inventory (Authorization.Shielded.required view)
        (Authorization.Shielded.messages s) bs ∧
      ∀ b ∈ bs, ∃ e ∈ es,
        association (.modern (Authorization.Shielded.job p.request.parent.economics.cut s b)) e = true ∧
        ∀ receipt ∈ e.receipts, receipt.accepted = true := by
  obtain ⟨x,s,bs,bound,inventory,scheduled⟩ :=
    original_modern_inventory source prepared hit resolved body
  refine ⟨x,s,bs,bound,inventory,?_⟩
  intro b member
  have present : Job.modern (Authorization.Shielded.job p.request.parent.economics.cut s b) ∈ jobs plan := by
    apply List.mem_flatMap.mpr
    refine ⟨.modern (bs.map (Authorization.Shielded.job p.request.parent.economics.cut s)),
      List.mem_of_getElem? scheduled, ?_⟩
    simp only [List.mem_map]
    exact ⟨_, ⟨b,member,rfl⟩, rfl⟩
  exact (finish_sound accepted).member present

/-- Each old present pool similarly has an individually checked transcript,
rather than being dropped because old rows have no V7 signing result. -/
theorem original_old_coverage {sha q p plan i v r b es}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (accepted : finish plan es = .ok ())
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b) :
    ∃ outputs message,
      LegacyPrevious r.spent outputs ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash outputs message ∧
      ∀ pool ∈ pools v, ∃ e ∈ es,
        association (.old ⟨i,r,v,outputs,message,pools v⟩ pool) e = true ∧
        ∀ receipt ∈ e.receipts, receipt.accepted = true := by
  obtain ⟨outputs,message,previous,common,scheduled⟩ :=
    original_old_vector source prepared hit resolved body
  refine ⟨outputs,message,previous,common,?_⟩
  intro pool member
  have present : Job.old ⟨i,r,v,outputs,message,pools v⟩ pool ∈ jobs plan := by
    apply List.mem_flatMap.mpr
    refine ⟨.old ⟨i,r,v,outputs,message,pools v⟩, List.mem_of_getElem? scheduled, ?_⟩
    simp [member]
  exact (finish_sound accepted).member present

/-- Present old Sapling data is not just scheduled: successful mixed
authorization yields the historical represented spend/output rows and the
actual recomputed binding fold at the original ordinal. -/
theorem original_old_sapling_source {sha q p plan} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    {r : Coins.Resolved} {b : Fees.LegacyBody} {es : List Evidence}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (accepted : finish plan es = .ok ())
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b)
    (present : (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).bindingSig.isSome = true) :
    ∃ previous message e balance span binding spends outputs,
      LegacyPrevious r.spent previous ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash previous message ∧
      e ∈ es ∧ (∀ receipt ∈ e.receipts, receipt.accepted = true) ∧
      (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).balance = some (balance,span) ∧
      (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).bindingSig = some binding ∧
      Zcash.Validation.Historical.SaplingAuthorization.Rows
        (Zcash.Validation.Historical.SaplingAuthorization.SpendSource
          Zcash.Pools.Sapling.Statement.Coordinates.group
          ((Zcash.Validation.Historical.SaplingAuthorization.componentOf v).anchor.map Prod.fst))
        (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).spends spends ∧
      Zcash.Validation.Historical.SaplingAuthorization.Rows
        (Zcash.Validation.Historical.SaplingAuthorization.OutputSource
          Zcash.Pools.Sapling.Statement.Coordinates.group)
        (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).outputs outputs ∧
      (Zcash.Pools.Sapling.Statement.Coordinates.group.bindingKey (spends.map (·.cv))
        (outputs.map (·.cv)) balance).representation = e.derived := by
  obtain ⟨previous,message,coins,common,coverage⟩ :=
    original_old_coverage source prepared accepted hit resolved body
  obtain ⟨e,mem,associated,valid⟩ := coverage .sapling (sapling_pool_present v present)
  have checked : checkOldSapling ⟨i,r,v,previous,message,pools v⟩ e.derived e.receipts = true := by
    exact associated
  obtain ⟨balance,span,binding,spends,outputs,hb,hs,hsp,ho,key⟩ :=
    checkOldSapling_source checked
  exact ⟨previous,message,e,balance,span,binding,spends,outputs,coins,common,mem,valid,hb,hs,hsp,ho,key⟩

/-- Likewise each present old Orchard/Ironwood bundle has an exact original\naggregate and signature-call inventory, with an ordered checked matrix. -/
theorem original_old_action_source {sha q p plan} {i : Nat}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView}
    {r : Coins.Resolved} {b : Fees.LegacyBody} {es : List Evidence}
    {ironwood : Bool} {component : Zcash.Pools.Orchard.WireV5.View}
    (source : Policy.PreparedFrom sha q p) (prepared : prepare p = .ok plan)
    (accepted : finish plan es = .ok ())
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b)
    (region : v.region (if ironwood then Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
      else .orchard) = some component)
    (present : component.tail.isSome = true) :
    ∃ previous message e tail rows,
      LegacyPrevious r.spent previous ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash previous message ∧
      e ∈ es ∧ (∀ receipt ∈ e.receipts, receipt.accepted = true) ∧
      component.tail = some tail ∧ component.actions.length = tail.actionSigs.length ∧
      oldActionRows ironwood tail component.actions rows = true ∧
      component.actions.length = rows.length ∧
      e.receipts.map Authorization.Shielded.Receipt.call =
        (⟨.aggregateProof, .proof rows (tail.proof.extract v.bytes)⟩ : Authorization.Shielded.Call) ::
        (((component.actions.zip tail.actionSigs).zipIdx.map fun ((a, sig), j) =>
          Authorization.Shielded.Call.mk (.actionSignature j)
            (.signature a.rk message (sig.extract v.bytes))) ++
          [⟨.binding, .signature e.derived message (tail.bindingSig.extract v.bytes)⟩]) := by
  obtain ⟨previous,message,coins,common,coverage⟩ :=
    original_old_coverage source prepared accepted hit resolved body
  cases ironwood with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at region
    have member := orchard_pool_present v region present
    obtain ⟨e,mem,associated,valid⟩ := coverage .orchard member
    have checked : checkOldAction ⟨i,r,v,previous,message,pools v⟩ false e.derived e.receipts = true := associated
    obtain ⟨component',tail,rows,region',tailAt,sizes,readback,length,calls⟩ := checkOldAction_source checked
    simp only [Bool.false_eq_true, ↓reduceIte] at region'
    rw [region] at region'; cases region'
    exact ⟨previous,message,e,tail,rows,coins,common,mem,valid,tailAt,sizes,readback,length,calls⟩
  | true =>
    simp only [↓reduceIte] at region
    have member := ironwood_pool_present v region present
    obtain ⟨e,mem,associated,valid⟩ := coverage .ironwood member
    have checked : checkOldAction ⟨i,r,v,previous,message,pools v⟩ true e.derived e.receipts = true := associated
    obtain ⟨component',tail,rows,region',tailAt,sizes,readback,length,calls⟩ := checkOldAction_source checked
    simp only [↓reduceIte] at region'
    rw [region] at region'; cases region'
    exact ⟨previous,message,e,tail,rows,coins,common,mem,valid,tailAt,sizes,readback,length,calls⟩

end Zcash.Experimental.NU8.Acceptance.MixedShielded
