module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Statements
public import Zcash.Transaction.V7.Shielded.IndexProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Sapling.Statement
open Zcash.Transaction.Digest.V7 (Joined Computed)
open Zcash.Transaction.V7.Shielded (RecordSpec Located saplingBinding spendSites)
open Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization (Algorithms SpendSource OutputSource spendKey outputKey)

abbrev group := Coordinates.group

/-- Dispatch to the two pinned Sapling setups, with distinct signature
predicates for the retained execution mode. Call meaning is not extraction. -/
def algorithms (p : MixedShielded.Primitives) : Algorithms where
  spendProof key row bytes := key = spendKey ∧ p.saplingSpendProof [row.map encodeBase] bytes
  outputProof key row bytes := key = outputKey ∧ p.saplingOutputProof [row.map encodeBase] bytes
  spendAuthorization key msg sig := p.saplingSpendSignature key.representation msg sig
  bindingAuthorization key msg sig := p.saplingBinding key.representation msg sig

theorem verifiedAt {p : MixedShielded.Primitives} {js es}
    (verified : MixedShielded.Verified p.meaning js es) {n : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (atJob : js[n]? = some j) (atEvidence : es[n]? = some e) :
    ∀ q ∈ e.receipts, p.meaning j q.call := by
  induction verified generalizing n with
  | nil => simp at atJob
  | cons _ valid _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atJob atEvidence
      subst j; subst e
      exact valid
    | succ n => exact ih atJob atEvidence

/-- The selected original bundle and its actual mixed job and answer. The
receipt interpretation is tied to this ownership, not to an arbitrary
successful verifier run with matching payloads. -/
structure V7BundleAt (p : Policy.Prepared) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) (i : Nat) (tx : Zcash.Transaction.V7.Envelope.View)
    (r : Coins.Resolved) (v : Joined) (s : Computed) (bs : List Bundle) (k : Nat)
    (b : SaplingPlan) (rep : SaplingRepresentation) (e : MixedShielded.Evidence)
    (prim : MixedShielded.Primitives) : Prop where
  transaction : p.block.view.transactions[i]? = some (.v7 tx)
  resolved : p.proposal.rows[i]? = some r
  source : RedPallas.ModernSource p plan i tx r v s bs
  owner : v.shielded.sapling = some b.source
  envelope : b.source.owner.Original v.envelope 2
  wire : Zcash.Transaction.V7.Shielded.Sapling.BodySpec b.source.owner.effectCursor b.source.owner.authCursor b.source.body
  layout : (Bundle.sapling b).Layout
  bytes : b.source.owner.authCursor.bytes = tx.cursor.bytes
  slot : bs[k]? = some (.sapling b)
  jobAt : (MixedShielded.jobs plan)[RedPallas.jobIndex plan i k]? =
    some (.modern (job p.request.parent.economics.cut s (.sapling b)))
  evidenceAt : es[RedPallas.jobIndex plan i k]? = some e
  associated : MixedShielded.association (.modern (job p.request.parent.economics.cut s (.sapling b))) e = true
  accepted : ∀ q ∈ e.receipts, q.accepted = true
  consumed : ∀ q ∈ e.receipts, prim.meaning (.modern (job p.request.parent.economics.cut s (.sapling b))) q.call
  exactCalls : e.receipts.map Receipt.call = saplingCalls group b rep
  key : (saplingBindingKey group b rep).representation = e.derived
  spends : ∀ x ∈ b.spends, SpendSource group (saplingSharedAnchor b) x.effect (rep.spend x)
  outputs : ∀ x ∈ b.outputs, OutputSource group x.effect (rep.output x)
  bounds : b.spends.length < 65536 ∧ b.outputs.length < 65536

/-- Start with a transaction ordinal, its actual resolver row and the original
Sapling owner. No candidate authorization, successful Sapling certificate or
caller-selected transcript is needed. -/
theorem v7BundleAt {m q child build c w a trees mmr answers i tx row v roots owner}
    (step : Transition m q child build c w answers a trees mmr)
    (hit : c.prepared.block.view.transactions[i]? = some (.v7 tx))
    (resolved : c.prepared.proposal.rows[i]? = some row)
    (body : row.frame.body = .modern v roots) (present : v.shielded.sapling = some owner) :
    ∃ s bs k b rep e, V7BundleAt c.prepared w.plan answers.shielded i tx row v s bs k b rep e m.shielded ∧
      b.source = owner := by
  obtain ⟨input,s,bs,bound,inventory,scheduled⟩ := step.shielded.modern i tx row v roots hit resolved body
  obtain ⟨br,r,sig,out,atBlock,atR,atSig,_,ordinal,src,request,identity,original,aligned,dispatch⟩ :=
    step.shielded.original i (.v7 tx) hit
  rw [resolved] at atR; cases atR
  rw [bound.signed] at atSig; cases atSig
  have bounded : v.envelope = {tx with cursor := (Block.Wire.Tx.v7 tx).source} := by
    simp only [MixedShielded.row, body] at dispatch
    split at dispatch
    · contradiction
    · split at dispatch
      · contradiction
      · rename_i h
        exact Decidable.not_not.mp (not_or.mp (not_or.mp h).2).1
  have source : RedPallas.ModernSource c.prepared w.plan i tx row v s bs :=
    ⟨⟨⟨br,atBlock,ordinal,src,identity,original⟩,request,aligned⟩,⟨input,roots,bound⟩,bounded,inventory,scheduled⟩
  obtain ⟨_,_,scheduledOk⟩ := MixedShielded.dispatch_modern body dispatch
  have counts : ∀ t ∈ required v, t.Counts := by
    by_contra no
    simp only [Authorization.Shielded.schedule, bound.view, ite_eq_right no] at scheduledOk
    split at scheduledOk <;> contradiction
  have requiredOwner : Required.sapling owner ∈ required v := by simp [required,present]
  have listed := requiredOwner
  rw [← inventory.owners] at listed
  obtain ⟨b,mem,owned⟩ := List.mem_map.mp listed
  cases b with
  | protocol a => contradiction
  | sapling b =>
    have ownerEq : b.source = owner := by simpa [Bundle.required] using owned
    obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp mem
    have atJob := source.jobAt slot
    obtain ⟨e,atEvidence,assoc,accepted⟩ := step.shielded.ordered.at atJob
    have check : checkSapling e.derived b e.receipts = true := assoc
    obtain ⟨rep,calls,key,spends,outputs⟩ := checkSapling_sound _ _ _ check
    have whole := bound.computation.ready.original
    rw [bound.view] at whole
    have wire := whole.shielded.sapling
    rw [present, Zcash.Transaction.V7.Shielded.SelectionSpec, ← ownerEq] at wire
    have envelope : b.source.owner.Original v.envelope 2 := whole.shieldedEnvelope ▸ wire.1
    have bytes : b.source.owner.authCursor.bytes = tx.cursor.bytes := by
      change b.source.owner.envelope.cursor.bytes = _
      rw [envelope.2.1, bounded]
      rfl
    have layout := inventory.layout _ mem
    have bounds : b.spends.length < 65536 ∧ b.outputs.length < 65536 := by
      unfold Bundle.Layout at layout
      have hs := congrArg List.length layout.1
      have ho := congrArg List.length layout.2.2.2.1
      simp only [List.length_map] at hs ho
      rw [hs,ho,ownerEq]
      exact counts _ requiredOwner
    have present' : v.shielded.sapling = some b.source := by rw [ownerEq]; exact present
    exact ⟨s,bs,k,b,rep,e,⟨hit,resolved,source,present',envelope,wire.2,layout,bytes,slot,atJob,atEvidence,
      assoc,accepted,verifiedAt step.shielded.verified atJob atEvidence,calls,key,spends,outputs,bounds⟩,ownerEq⟩

/-- At the public boundary, the original transaction ordinal alone determines
the typed resolver row. Absent type-2 data is distinct from a present
zero-delta or output-only bundle. -/
theorem v7Readback {m q child build c w a trees mmr answers i tx}
    (step : Transition m q child build c w answers a trees mmr)
    (hit : c.prepared.block.view.transactions[i]? = some (.v7 tx)) :
    ∃ row v roots, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern v roots ∧
      (∀ owner, v.shielded.sapling = some owner →
        ∃ s bs k b rep e, V7BundleAt c.prepared w.plan answers.shielded i tx row v s bs k b rep e m.shielded ∧
          b.source = owner) := by
  obtain ⟨_,row,sig,out,_,resolved,_,_,_,_,_,_,_,_,dispatch⟩ := step.shielded.original i (.v7 tx) hit
  cases body : row.frame.body with
  | old legacy =>
    simp only [MixedShielded.row,body] at dispatch
    split at dispatch <;> contradiction
  | modern v roots =>
    exact ⟨row,v,roots,resolved,body,fun _ present => v7BundleAt step hit resolved body present⟩

variable {p plan es i tx r v s bs k b rep e prim}

/-- The selected branch identifier comes from the same resolver execution
as the original V7 envelope, before Sapling proof or signature meaning. -/
theorem V7BundleAt.epoch (h : V7BundleAt p plan es i tx r v s bs k b rep e prim) :
    p.request.parameters.epoch ≠ 0 ∧ v.envelope.header.branch = p.request.parameters.epoch := by
  obtain ⟨_,roots,bound⟩ := h.source.bound
  obtain ⟨_,_,_,_,_,original⟩ := h.source.coins.block
  exact original.modern_epoch (roots := roots) bound.body

/-- Full bundle verification without a knowledge or binding-extraction
claim. With local RedJubjub, the predicates in `prim` are local checks. -/
theorem V7BundleAt.verified (h : V7BundleAt p plan es i tx r v s bs k b rep e prim) :
    SaplingVerified group b rep (algorithms prim) := by
  have pool : (MixedShielded.Job.modern (job p.request.parent.economics.cut s (.sapling b))).pool = .sapling := rfl
  have adapter : SaplingAdapter group b rep (algorithms prim) e.receipts := by
    constructor
    · intro j x q _ mem _ eq
      have native := h.consumed q mem
      rw [eq] at native
      exact ⟨rfl,by simpa [MixedShielded.Primitives.meaning,pool,saplingSpendProof] using native⟩
    · intro j x q _ mem _ eq
      have native := h.consumed q mem
      rw [eq] at native
      simpa [MixedShielded.Primitives.meaning,pool,saplingSpendSignature,algorithms] using native
    · intro j x q _ mem _ eq
      have native := h.consumed q mem
      rw [eq] at native
      exact ⟨rfl,by simpa [MixedShielded.Primitives.meaning,pool,saplingOutputProof] using native⟩
    · intro q mem _ eq
      have native := h.consumed q mem
      rw [eq] at native
      simpa [MixedShielded.Primitives.meaning,pool,saplingBindingCall,saplingBindingCallWithKey,algorithms] using native
  exact saplingVerified_of_receipts adapter h.exactCalls h.accepted

private theorem pairs_at {α β : Type} {xs : List α} (f g : α → Nat → β) {j x}
    (atX : xs[j]? = some x) (start : Nat) :
    (xs.zipIdx start |>.flatMap fun (a,n) => [f a n,g a n])[2*j]? = some (f x (start+j)) ∧
    (xs.zipIdx start |>.flatMap fun (a,n) => [f a n,g a n])[2*j+1]? = some (g x (start+j)) := by
  induction xs generalizing j start with
  | nil => simp at atX
  | cons a xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atX
      subst x
      simp [List.zipIdx_cons]
    | succ j =>
      have later := ih (j := j) atX (start+1)
      simpa only [List.zipIdx_cons,List.flatMap_cons,List.cons_append,List.nil_append,
        show 2*(j+1) = 2*j+1+1 by omega, show 2*(j+1)+1 = (2*j+1)+1+1 by omega,
        List.getElem?_cons_succ, show start+1+j = start+(j+1) by omega] using later

private theorem spend_calls_length (b : SaplingPlan) (rep : SaplingRepresentation) :
    (b.spends.zipIdx.flatMap fun (x,n) => [saplingSpendProof b rep n x,saplingSpendSignature rep n x]).length =
      2*b.spends.length := by simp [Nat.mul_comm]

private theorem receipt_at {xs : List Receipt} {j : Nat} {c : Call} (h : (xs.map Receipt.call)[j]? = some c)
    (accepted : ∀ q ∈ xs, q.accepted = true) :
    ∃ q : Receipt, xs[j]? = some q ∧ q.accepted = true ∧ q.call = c := by
  rw [List.getElem?_map] at h
  obtain ⟨q,atQ,eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q,atQ,accepted q (List.mem_of_getElem? atQ),eq⟩

/-- Binding uses its own original record and empty-context digest, even when
there are no Spends. The last receipt is the binding role of this same job. -/
theorem V7BundleAt.bindingAt (h : V7BundleAt p plan es i tx r v s bs k b rep e prim) :
    b.binding.site = saplingBinding b.source ∧ RedPallas.SiteMessage i r v s b.binding ∧
    ∃ receipt, e.receipts[2*b.spends.length+b.outputs.length]? = some receipt ∧
      receipt.accepted = true ∧ receipt.call = saplingBindingCall group b rep := by
  have signed : (Bundle.sapling b).signed[b.spends.length]? = some b.binding := by
    unfold Bundle.signed
    rw [List.getElem?_append_right (by simp)]
    simp
  refine ⟨h.layout.2.2.2.2.2,h.source.messageAt h.slot signed,receipt_at ?_ h.accepted⟩
  rw [h.exactCalls]
  unfold saplingCalls saplingCallsWithKey
  have length : ((b.spends.zipIdx.flatMap fun (x,n) => [saplingSpendProof b rep n x,saplingSpendSignature rep n x]) ++
      b.outputs.zipIdx.map (fun (x,n) => saplingOutputProof b rep n x)).length =
      2*b.spends.length+b.outputs.length := by
    simp [Nat.mul_comm]
  rw [List.getElem?_append_right length.le,length,Nat.sub_self]
  rfl

/-- Coordinates, spans, use-site message and both original accepted calls
are read at the same local Spend ordinal, independently of witness meaning. -/
structure V7SpendAt (i : Nat) (r : Coins.Resolved) (v : Joined) (s : Computed)
    (b : SaplingPlan) (rep : SaplingRepresentation) (e : MixedShielded.Evidence)
    (j : Nat) (effect : Zcash.Pools.Sapling.WireV5.Spend.View) (x : Spend) : Prop where
  plan : b.spends[j]? = some x
  effectEq : x.effect = effect
  proof : b.source.body.auth.spendProofs[j]? = some x.proof
  signature : b.source.body.auth.spendSigs[j]? = some x.auth.site.record
  owner : x.auth.site.owner = b.source.owner
  role : x.auth.site.role = .spend j effect.span x.proof
  message : RedPallas.SiteMessage i r v s x.auth
  input : SpendSource group (saplingSharedAnchor b) effect (rep.spend x)
  proofCall : ∃ q, e.receipts[2*j]? = some q ∧ q.accepted = true ∧ q.call = saplingSpendProof b rep j x
  signatureCall : ∃ q, e.receipts[2*j+1]? = some q ∧ q.accepted = true ∧ q.call = saplingSpendSignature rep j x

theorem V7BundleAt.spendAt (h : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    {j effect} (hit : b.source.body.effects.spends[j]? = some effect) :
    ∃ x, V7SpendAt i r v s b rep e j effect x := by
  have layout := h.layout
  unfold Bundle.Layout at layout
  obtain ⟨effects,proofs,sites,_,_,_⟩ := layout
  have mapped := hit
  rw [← effects,List.getElem?_map] at mapped
  obtain ⟨x,atX,same⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨proof,record,_,_,_,_,_,_,_,_,atP,atR,_,_,_,_,_,_,_,_,_⟩ := h.wire.spend hit
  have planProof := congrArg (fun xs : List Span => xs[j]?) proofs
  simp only [List.getElem?_map,atX,atP,Option.map_some,Option.some.injEq] at planProof
  have paired : (b.source.body.effects.spends.zip (b.source.body.auth.spendProofs.zip
      b.source.body.auth.spendSigs))[j]? = some (effect,proof,record) := by
    obtain ⟨he,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    obtain ⟨hp,rfl⟩ := List.getElem?_eq_some_iff.mp atP
    obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp atR
    exact List.getElem?_eq_some_iff.mpr ⟨by simp [List.length_zip,he,hp,hr],by simp⟩
  have site := congrArg (fun xs : List Zcash.Transaction.V7.Shielded.UseSite => xs[j]?) sites
  have originalSite : x.auth.site = ⟨b.source.owner,.spend j effect.span proof,record⟩ := by
    simpa [List.getElem?_map,atX,spendSites,List.getElem?_zipIdx,paired] using site
  have index := (List.getElem?_eq_some_iff.mp atX).1
  have signed : (Bundle.sapling b).signed[j]? = some x.auth := by
    unfold Bundle.signed
    rw [List.getElem?_append_left (by simpa using index), List.getElem?_map,atX]
    rfl
  have calls := pairs_at (fun a n => saplingSpendProof b rep n a) (fun a n => saplingSpendSignature rep n a) atX 0
  refine ⟨x,atX,same,?_,?_,?_,?_,h.source.messageAt h.slot signed,
    same ▸ h.spends x (List.mem_of_getElem? atX),receipt_at ?_ h.accepted,receipt_at ?_ h.accepted⟩
  · rw [planProof]; exact atP
  · rw [originalSite]; exact atR
  · rw [originalSite]
  · rw [originalSite,planProof]
  all_goals
    rw [h.exactCalls]
    unfold saplingCalls saplingCallsWithKey
    rw [List.append_assoc,List.getElem?_append_left (by rw [spend_calls_length]; omega)]
    first | simpa only [Nat.zero_add] using calls.1 | simpa only [Nat.zero_add] using calls.2

/-- All represented rows retain original source ownership and exact order,
independently of the chosen proof and signature interpretation. -/
theorem V7BundleAt.saplingSource (h : V7BundleAt p plan es i tx r v s bs k b rep e prim) :
    SaplingSource group b rep := by
  obtain ⟨effects, proofs, _, outputs, outputProofs, binding⟩ := h.layout
  have localAt : ∀ (j : Nat) (x : Spend), b.spends[j]? = some x →
      x.auth.site.owner = b.source.owner ∧ x.auth.site.role = .spend j x.effect.span x.proof ∧
      b.source.body.auth.spendSigs[j]? = some x.auth.site.record := by
    intro j x atX
    have hit : b.source.body.effects.spends[j]? = some x.effect := by
      rw [← effects, List.getElem?_map, atX]; rfl
    obtain ⟨y, selected⟩ := h.spendAt hit
    cases Option.some.inj (selected.plan.symm.trans atX)
    exact ⟨selected.owner, selected.role, selected.signature⟩
  refine ⟨effects, outputs, proofs, outputProofs, ?_, by rw [binding]; rfl, ?_, by rw [binding]; rfl,
    fun j x atX => (localAt j x atX).2.1, by rw [binding]; rfl, ?_, h.spends, h.outputs⟩
  · have length := congrArg List.length effects
    simp only [List.length_map] at length
    have signatures := h.wire.cardinality.2.1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases found : b.spends[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some x => exact (localAt j x found).2.2.symm
  · intro x mem
    obtain ⟨j, atX⟩ := List.mem_iff_getElem?.mp mem
    exact (localAt j x atX).1
  · intro empty
    obtain ⟨_,_,_,_,anchor,_⟩ := h.wire.2.2
    rw [Zcash.Transaction.V7.Shielded.Sapling.AnchorSpec, ← effects, empty] at anchor
    exact anchor.1

private theorem littleEndian_extract (bytes : ByteArray) (start stop off count : Nat)
    (slice : off+count ≤ (bytes.extract start stop).size) (source : start+off+count ≤ bytes.size) :
    littleEndianValue (bytes.extract start stop) off count = littleEndianValue bytes (start+off) count := by
  induction count generalizing off with
  | zero => rfl
  | succ n ih =>
    have advance := ih (off+1) (by omega) (by omega)
    rw [← Nat.add_assoc] at advance
    rw [littleEndianValue_succ,littleEndianValue_succ,advance]
    unfold byteValue byteAt
    rw [getElem?_pos _ off (by omega),getElem?_pos bytes (start+off) (by omega),
      ByteArray.getElem_extract (by omega)]

/-- The shared anchor in the selected public instance is precisely the
anchor used by contextual Sapling events, decoded from its original span. -/
theorem V7BundleAt.anchorAt (h : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    {j effect x} (selected : V7SpendAt i r v s b rep e j effect x) :
    ∃ span, b.source.body.auth.anchor = some span ∧
      decodeBase (ShieldedState.anchorValue b.source.owner.authCursor.bytes span) = some (rep.spend x).anchor := by
  have atEffect := congrArg (fun xs : List Zcash.Pools.Sapling.WireV5.Spend.View => xs[j]?) h.layout.1
  simp only [List.getElem?_map, selected.plan, Option.map_some, selected.effectEq] at atEffect
  obtain ⟨_,_,span,_,_,_,_,_,_,_,_,_,anchor,_,_,_,_,_,_,wire,_⟩ := h.wire.spend atEffect.symm
  have valid := bytesSpec_span_valid wire
  have width := bytesSpec_length wire
  have extractSize : (span.extract b.source.owner.authCursor.bytes).size = 32 := (Span.extract_size valid).trans width
  have shared := selected.input.shared
  simp only [saplingSharedAnchor,anchor,Option.bind_some,Hash32.ofWireBytes,dite_eq_left extractSize,
    Hash32.ofWireBytes32] at shared
  have value := littleEndian_extract b.source.owner.authCursor.bytes span.start span.stop 0 32
    (by simpa [Span.extract] using extractSize.ge)
    (by obtain ⟨order,bound⟩ := valid; unfold Span.length at width; omega)
  simp only [Nat.add_zero] at value
  refine ⟨span,anchor,?_⟩
  rw [ShieldedState.anchorValue,← value]
  exact shared

/-- The Output is bound to the exact original effect, proof and receipt,
with no premise about a creator's binding secret or statement witness. -/
structure V7OutputAt (b : SaplingPlan) (rep : SaplingRepresentation) (e : MixedShielded.Evidence)
    (j : Nat) (effect : Zcash.Pools.Sapling.WireV5.Output.View) (x : Authorization.Shielded.Output) : Prop where
  plan : b.outputs[j]? = some x
  effectEq : x.effect = effect
  proof : b.source.body.auth.outputProofs[j]? = some x.proof
  input : OutputSource group effect (rep.output x)
  proofCall : ∃ q, e.receipts[2*b.spends.length+j]? = some q ∧ q.accepted = true ∧ q.call = saplingOutputProof b rep j x

theorem V7BundleAt.outputAt (h : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    {j effect} (hit : b.source.body.effects.outputs[j]? = some effect) :
    ∃ x, V7OutputAt b rep e j effect x := by
  have layout := h.layout
  unfold Bundle.Layout at layout
  have mapped := hit
  rw [← layout.2.2.2.1,List.getElem?_map] at mapped
  obtain ⟨x,atX,same⟩ := Option.map_eq_some_iff.mp mapped
  have proof := congrArg (fun xs : List Span => xs[j]?) layout.2.2.2.2.1
  simp only [List.getElem?_map,atX,Option.map_some] at proof
  refine ⟨x,atX,same,proof.symm,same ▸ h.outputs x (List.mem_of_getElem? atX),receipt_at ?_ h.accepted⟩
  have index := (List.getElem?_eq_some_iff.mp atX).1
  rw [h.exactCalls]
  unfold saplingCalls saplingCallsWithKey
  rw [List.append_assoc,List.getElem?_append_right (by rw [spend_calls_length]; omega),spend_calls_length,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using index),List.getElem?_map,List.getElem?_zipIdx,atX]
  simp

end Zcash.Experimental.NU8.Acceptance.SaplingInputs
