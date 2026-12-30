module

import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Experimental.NU8.Acceptance.SaplingInputsConcrete
public import Zcash.Experimental.NU8.Acceptance.Retained

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLocal
open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Validation.Historical
open Authorization.Shielded (Call Receipt SaplingPlan SaplingRepresentation)
open MixedShielded (Job)
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The selected Sapling proof/key and signature equations are concrete;
    native Action aggregate proofs, Binding and signatures are unchanged. -/
def primitives (keys : SaplingGroth16.Keys) (residual : MixedShielded.Primitives) : MixedShielded.Primitives :=
  RedJubjub.primitives {residual with
    saplingSpendProof := LocalSaplingCheck.Proof keys .spend
    saplingOutputProof := LocalSaplingCheck.Proof keys .output }

def meaning (keys : SaplingGroth16.Keys) (residual : Meaning) : Meaning :=
  { residual with shielded := primitives keys residual.shielded }

private theorem encoded_inj : ∀ {xs ys : List BaseField},
    xs.map encodeBase = ys.map encodeBase → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      have head := congrArg decodeBase h.1
      simp only [decodeBase_encodeBase,Option.some.injEq] at head
      rw [head,ih h.2]

private theorem exactProof {keys : SaplingGroth16.Keys} {k : SaplingCircuitKind} {x : k.Inputs} {proof}
    (ok : LocalSaplingCheck.Proof keys k [(k.instances x).map encodeBase] proof) :
    keys.Computed k x proof := by
  obtain ⟨y,encoded,checked⟩ := ok
  have same := encoded_inj (List.singleton_inj.mp encoded)
  have rows : Groth16.saplingExplicitInputs k x = Groth16.saplingExplicitInputs k y :=
    congrArg (List.map Jubjub.toField) same
  simp only [SaplingGroth16.Keys.Computed,Groth16.checkSaplingProof] at checked ⊢
  rw [rows]
  exact checked

theorem spendProof {keys residual input bytes}
    (valid : (SaplingInputs.algorithms (primitives keys residual)).spendProof
      SaplingAuthorization.spendKey input.instanceValues bytes) : keys.Computed .spend input bytes :=
  exactProof valid.2

theorem outputProof {keys residual input bytes}
    (valid : (SaplingInputs.algorithms (primitives keys residual)).outputProof
      SaplingAuthorization.outputKey input.instanceValues bytes) : keys.Computed .output input bytes :=
  exactProof valid.2

/-- The existing V7 owned-layout and resolver readback now consumes the
    concrete proof equation, rather than a claimed native proof verdict. -/
theorem v7Proofs {keys residual p plan es i tx r v s bs k b rep e}
    (h : SaplingInputs.V7BundleAt p plan es i tx r v s bs k b rep e (primitives keys residual)) :
    (∀ (i : Nat) x, b.spends[i]? = some x → keys.Computed .spend (rep.spend x)
      (x.proof.extract b.source.owner.authCursor.bytes)) ∧
    (∀ (i : Nat) x, b.outputs[i]? = some x → keys.Computed .output (rep.output x)
      (x.proof.extract b.source.owner.authCursor.bytes)) :=
  ⟨fun i x atX => spendProof (h.verified.spend i x atX).1,
    fun i x atX => outputProof (h.verified.output i x atX)⟩

/-- The locally interpreted proof statements retain the complete ordered
    source relation, including the shared anchor and original signature
    records. The plan's own per-site digests come from `V7BundleAt.source`. -/
theorem v7Source {keys residual p plan es i tx r v s bs k b rep e}
    (h : SaplingInputs.V7BundleAt p plan es i tx r v s bs k b rep e (primitives keys residual)) :
    Authorization.Shielded.SaplingSource Coordinates.group b rep := by
  obtain ⟨spends,proofs,_,outputs,outProofs,binding⟩ := h.layout
  have atSpend : ∀ (n : Nat) x, b.spends[n]? = some x → SaplingInputs.V7SpendAt i r v s b rep e n x.effect x := by
    intro n x hit
    have wire : b.source.body.effects.spends[n]? = some x.effect := by
      rw [← spends,List.getElem?_map,hit]
      rfl
    obtain ⟨actual,claim⟩ := h.spendAt wire
    have same := Option.some.inj (claim.plan.symm.trans hit)
    exact same ▸ claim
  have count : b.source.body.auth.spendSigs.length = b.spends.length := by
    rw [h.wire.cardinality.2.1, ← spends,List.length_map]
  refine ⟨spends,outputs,proofs,outProofs,?_,?_,?_,?_,?_,?_,?_,h.spends,h.outputs⟩
  · apply List.ext_getElem?
    intro n
    rw [List.getElem?_map]
    cases hit : b.spends[n]? with
    | none =>
      simpa only [Option.map_none,eq_comm] using List.getElem?_eq_none_iff.mpr
        (by rw [count]; exact List.getElem?_eq_none_iff.mp hit :
          b.source.body.auth.spendSigs.length ≤ n)
    | some x => exact (atSpend n x hit).signature.symm
  · rw [binding]; rfl
  · intro x mem
    obtain ⟨n,hit⟩ := List.mem_iff_getElem?.mp mem
    exact (atSpend n x hit).owner
  · rw [binding]; rfl
  · exact fun n x hit => (atSpend n x hit).role
  · rw [binding]; rfl
  · intro empty
    have wireEmpty : b.source.body.effects.spends = [] := by simpa [empty] using spends.symm
    obtain ⟨_,_,_,_, anchor,_,_,_,_⟩ := h.wire.2.2
    simp [Zcash.Transaction.V7.Shielded.Sapling.AnchorSpec,wireEmpty] at anchor
    exact anchor.1

private theorem keys_unique (a b : SaplingGroth16.Keys) : a = b := by
  cases a with | mk sa oa =>
    cases b with | mk sb ob =>
      rw [Groth16.selectedKey_unique sa sb,Groth16.selectedKey_unique oa ob]

private theorem selected_pool {j : Job} {a : LocalSaplingCheck.Evidence}
    (sel : LocalSaplingCheck.select j = .ok (some a.site)) : j.pool = .sapling := by
  cases j with
  | old r pool => cases pool <;> simp_all [LocalSaplingCheck.select,MixedShielded.Job.pool]
  | modern j =>
    cases h : j.bundle with
    | sapling => simp [MixedShielded.Job.pool,h]
    | protocol => simp [LocalSaplingCheck.select,h] at sel

private theorem interpretedLocal {p i j} {a : LocalSaplingCheck.Evidence}
    (own : MixedShielded.owned p i j (some a) = true) (keys : SaplingGroth16.Keys)
    (residual : MixedShielded.Primitives) {receipt : Receipt}
    (seen : receipt ∈ (MixedShielded.Evidence.localSapling a).receipts) :
    (primitives keys residual).meaning j receipt.call := by
  have sel := a.selected (Bool.and_eq_true_iff.mp own).2
  have pool := selected_pool sel
  unfold MixedShielded.Evidence.receipts at seen
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp seen
  have checked := a.checked.validCall mem
  rw [keys_unique a.keys keys] at checked
  cases c with
  | mk role args =>
    cases role <;> cases args <;>
      simpa [LocalSaplingCheck.ValidCall,MixedShielded.Primitives.meaning,pool,primitives,RedJubjub.primitives]
        using checked

/-- The actual native calls on this route are for Action authorization only.
    Checking reply cardinality and selected scope remains the finisher's job.
    The shape requirement excludes mixing native Sapling verdicts into a
    local-only attempt; it never grants any meaning to a local decision. -/
def ResidualCalls (m : MixedShielded.Primitives) (js : List Job) (es : List MixedShielded.Evidence) : Prop :=
  ∀ (i : Nat) (j : Job) (e : MixedShielded.Evidence), js[i]? = some j → es[i]? = some e → e.local? = none →
    j.pool ≠ .sapling ∧ ∀ receipt : Receipt, receipt ∈ e.receipts → receipt.accepted = true → m.meaning j receipt.call

private theorem residualMeaning {p : Policy.Prepared} {keys m js es}
    (own : MixedShielded.owners p MixedShielded.Evidence.local? 0 js es = true)
    (r : ResidualCalls m js es) : MixedShielded.NativeMeaning (primitives keys m).meaning js es := by
  intro i j e hit atE receipt mem accepted
  cases e with
  | localSapling a =>
    have here := MixedShielded.owners_at own hit atE
    exact interpretedLocal (by simpa [MixedShielded.Evidence.local?] using here) keys m mem
  | mk derived receipts =>
    obtain ⟨pool,native⟩ := r i j _ hit atE rfl
    have h := native receipt mem accepted
    have same : (primitives keys m).meaning j receipt.call = m.meaning j receipt.call := by
      cases hp : j.pool with
      | sapling => exact (pool hp).elim
      | orchard | ironwood =>
        cases receipt.call with
        | mk role args =>
          cases role <;> cases args <;> simp [MixedShielded.Primitives.meaning,hp,primitives,RedJubjub.primitives]
    exact Eq.mpr same h

/-- The returned ticket keeps precisely the locally checked evidence from
    the actual ordered collection, with its source and candidate ownership. -/
structure Used {q : Scope} (out : Ready q) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) : Prop where
  retained : out.localSapling = es.filterMap MixedShielded.Evidence.local?
  ordered : MixedShielded.Covered (MixedShielded.jobs plan) es
  owners : MixedShielded.owners plan.prepared MixedShielded.Evidence.local? 0 (MixedShielded.jobs plan) es = true
  localOnly : ∀ (i : Nat) (j : Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → es[i]? = some e →
    j.pool = .sapling → ∃ a : LocalSaplingCheck.Evidence, e = .localSapling a

theorem Used.at {q out plan es} (use : @Used q out plan es) {i j}
    (atJob : (MixedShielded.jobs plan)[i]? = some j) (pool : j.pool = .sapling) :
    ∃ a : LocalSaplingCheck.Evidence, es[i]? = some (.localSapling a) ∧ a ∈ out.localSapling ∧
      a.owner = LocalSaplingCheck.owner a.owner.session plan.prepared i ∧
      LocalSaplingCheck.select j = .ok (some a.site) := by
  obtain ⟨e,atEvidence,_,_⟩ := use.ordered.at atJob
  obtain ⟨a,rfl⟩ := use.localOnly i j e atJob atEvidence pool
  have checked : MixedShielded.owned plan.prepared i j (some a) = true := by
    simpa [MixedShielded.Evidence.local?] using MixedShielded.owners_at use.owners atJob atEvidence
  obtain ⟨owner,site⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨a,atEvidence,?_,of_decide_eq_true owner,a.selected site⟩
  rw [use.retained]
  exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? atEvidence,rfl⟩

/-- Read the actual checked V7 bundle and its original owned wire from the
    retained ticket, not from a replacement proof with the same public row. -/
theorem Used.v7At {keys residual q out p plan es i tx r v s bs k b rep e}
    (use : @Used q out plan es)
    (source : SaplingInputs.V7BundleAt p plan es i tx r v s bs k b rep e (primitives keys residual)) :
    ∃ a : LocalSaplingCheck.Evidence, e = .localSapling a ∧ a ∈ out.localSapling ∧
      a.owner = LocalSaplingCheck.owner a.owner.session plan.prepared (RedPallas.jobIndex plan i k) ∧
      a.keys = keys ∧ a.site = .v7
        (Authorization.Shielded.job p.request.parent.economics.cut s (.sapling b)) (RedJubjub.modernWire b) := by
  obtain ⟨a,pos,kept,owner,site⟩ := use.at source.jobAt rfl
  have indexed := Option.some.inj (source.evidenceAt.symm.trans pos)
  refine ⟨a,indexed,kept,owner,keys_unique _ _,?_⟩
  have selected : (if RedJubjub.supported b then
      .ok (some (.v7 (Authorization.Shielded.job p.request.parent.economics.cut s (.sapling b)) (RedJubjub.modernWire b)))
      else .error .variant : Except LocalSaplingCheck.Error (Option LocalSaplingCheck.Site)) = .ok (some a.site) := site
  split at selected
  · exact (Option.some.inj (Except.ok.inj selected)).symm
  · contradiction

private theorem used {m q out plan es} (retained : (out : Ready q).localSapling = es.filterMap MixedShielded.Evidence.local?)
    (done : MixedShielded.finish plan es = .ok ()) (residual : ResidualCalls m (MixedShielded.jobs plan) es) :
    Used out plan es := by
  refine ⟨retained,MixedShielded.finish_sound done,MixedShielded.finish_owners done,?_⟩
  intro i j e atJob atEvidence pool
  cases e with
  | localSapling a => exact ⟨a,rfl⟩
  | mk derived receipts => exact (residual i j _ atJob atEvidence rfl).1.elim pool

/-- The source transition and local proof inventory refer to the identical
    candidate, collected rows and installed state. -/
def Installed (keys : SaplingGroth16.Keys) (m : Meaning) (q : Scope) (out : Ready q) : Prop :=
  ∃ build c w r a trees mmr, Transition (meaning keys m) q out.after build c w r a trees mmr ∧
    Used out w.plan r.shielded

/-- Non-Sapling boundary of a successful ordinary attempt. -/
structure Residual (m : Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan) (r : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build r.scripts r.old
  calls : ResidualCalls m.shielded (MixedShielded.jobs plan) r.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) r.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) r.shielded
  recovery : Economics.truthful m.recovery r.recovery

/-- Indexed readback from the actual successful serial or parallel validator,
    not another verification run. Scheduling is outside the source theorem. -/
theorem installedIO {b : Backend IO} {q out s t} (ok : validateM b q s = .ok (.ok out) t)
    (keys : SaplingGroth16.Keys) (m : Meaning) (prior : Fidelity (meaning keys m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send))
    (header : ∀ demand owner, Returned (b.header demand) (.result owner true) → m.equihash owner)
    (trees : ∀ (c : Economics.Candidate) (w : Work) (x : TreesAt), Returned (ShieldedState.Trees.run b.sapling b.action
      (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs) (.ok x) →
        ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x)
    (residual : ∀ c plan r, Returned (b.collect c plan) (.ok r) → Residual m b.build plan r) :
    Installed keys m q out := by
  obtain ⟨c,w,r,reply,a,tree,mmr,ran⟩ := validateIO_steps ok
  have exec := ran.execution hashes (trees c w tree)
  have obs := residual _ _ _ ran.collected
  have done := (authorized_exact ran.authorized).2.1
  have locals : out.localSapling = r.shielded.filterMap MixedShielded.Evidence.local? := by
    rw [ran.locals]
    have checked := ran.authorized
    simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at checked
    obtain ⟨_,_,⟨⟩,_,_,_,rfl⟩ := checked
    rfl
  have boundary : Evidence (meaning keys m) b.build w.plan r :=
    ⟨obs.transparent,residualMeaning (MixedShielded.finish_owners done) obs.calls,obs.binding,obs.encoding,obs.recovery⟩
  refine ⟨_,_,_,_,_,_,_,Execution.sound (m := meaning keys m) exec prior ?_ boundary,used locals done obs.calls⟩
  intro owner h
  exact header _ _ (h ▸ ran.observedHeader)

/-- The extra premise for a conditional Ironwood group remains the existing
    bad-event exclusion. Sapling equations and signatures never depend on it. -/
structure BatchResidual (m : Meaning) (build : Authorization.PQ.Build) (p : Parallel.Plan)
    (r : Batch.Answers p) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  recovery : Economics.truthful m.recovery r.recovery
  calls : ResidualCalls m.shielded p.shielded (r.shielded.map Batch.Reply.observed)
  folds : MixedShielded.NativeFoldMeaning m.group p.shielded (r.shielded.map Batch.Reply.observed)
  encoding : ∀ (i : Nat) (j : Job) (answer : Batch.Reply p),
    p.shielded[i]? = some j → r.shielded[i]? = some answer → j.EphemeralMeaning
  spend : ∀ member : Parallel.SpendBatch.Member,
    Zcash.Primitives.RedPallas.Valid .spendAuth member.key.toWireBytes member.message.val member.signature →
      m.shielded.actionSignature .ironwood member.key member.message member.signature

private theorem batchResidualCalls {m build p r} (b : BatchResidual m build p r)
    (done : Batch.finish p r.shielded = .ok ()) :
    ResidualCalls m.shielded p.shielded r.counterfactual.shielded := by
  intro i j e jobAt atE origin
  obtain ⟨answer,atR,rfl⟩ := Batch.reply_at atE
  have reached := b.calls i j answer.observed jobAt (Batch.observed_at atR)
  cases answer with
  | individual e _ => exact reached origin
  | aggregate g e cert =>
    have same := Batch.aggregate_at done jobAt atR
    have pool : j.pool = .ironwood := by simp [same,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
    refine ⟨by simp [pool],?_⟩
    intro receipt seen accepted
    have native := (reached rfl).2
    simp only [Batch.Reply.counterfactual,MixedShielded.Evidence.receipts,
      List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at seen
    rcases seen with (rfl | calls) | rfl
    · exact native _ (by simp [Batch.Reply.observed,MixedShielded.Evidence.receipts]) accepted
    · obtain ⟨member,_,rfl⟩ := List.mem_map.mp calls
      simpa [MixedShielded.Primitives.meaning,pool,Parallel.SpendBatch.Member.receipt,Parallel.SpendBatch.Member.call]
        using b.spend member ((member.individual_iff).mp accepted)
    · exact native _ (by simp [Batch.Reply.observed,MixedShielded.Evidence.receipts]) accepted

/-- Strict audit's list of conditional observations is empty; conditional
    publication uses the actual retained observations and their bad event. -/
theorem installedBatchIO {b : BatchBackend IO} {q out}
    (ok : Returned (validateBatchM b q) (.ok out))
    (keys : SaplingGroth16.Keys) (m : Meaning) (prior : Fidelity (meaning keys m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.ordinary.send))
    (header : ∀ demand owner, Returned (b.ordinary.header demand) (.result owner true) → m.equihash owner)
    (trees : ∀ (c : Economics.Candidate) (w : Work) (x : TreesAt), Returned (ShieldedState.Trees.run b.ordinary.sapling b.ordinary.action
      (saplingContext q b.ordinary.treeJob c) (actionContext q b.ordinary.treeJob c) w.effects.inputs) (.ok x) →
        ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x)
    (residual : ∀ plan r, Returned (b.collect plan) (.ok r) → BatchResidual m b.ordinary.build plan r)
    (safe : ¬ Parallel.SpendBatch.TranscriptBad out.batch) : Installed keys m q out := by
  obtain ⟨c,w,reply,a,tree,mmr,r,stages,collected,authorized,assurance⟩ := validateBatchIO_steps ok
  have safe' : ¬ Parallel.SpendBatch.TranscriptBad r.observations := by
    simpa [Ready.batch,Assurance.batch,assurance,r.entries_exact] using safe
  have observed := residual _ _ collected
  have completed := Batch.authorize_checked authorized
  have serial := Batch.authorize_counterfactual authorized safe'
  have done := (authorized_exact serial).2.1
  have exec : Execution m.sha m.pedersen m.sinsemilla b.ordinary.build q reply r.counterfactual out c w a tree mmr :=
    ⟨stages.domain,Economics.staged_sound hashes stages.prepared,stages.plan,serial,
      trees c w tree stages.built,stages.history,stages.same,stages.result,stages.charges⟩
  have calls := batchResidualCalls observed completed
  have boundary : Evidence (meaning keys m) b.ordinary.build w.plan r.counterfactual := by
    refine ⟨observed.scripts,residualMeaning (MixedShielded.finish_owners done) calls,?_,?_,observed.recovery⟩
    · intro i j e jobAt atE
      obtain ⟨answer,atR,rfl⟩ := Batch.reply_at atE
      simpa only [meaning,MixedShielded.Job.BindingFold,Batch.counterfactual_derived] using
        observed.folds i j answer.observed jobAt (Batch.observed_at atR)
    · intro i j e jobAt atE _ _
      obtain ⟨answer,atR,_⟩ := Batch.reply_at atE
      exact observed.encoding i j answer jobAt atR
  have locals : out.localSapling = r.counterfactual.shielded.filterMap MixedShielded.Evidence.local? := by
    rw [stages.locals]
    simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at serial
    obtain ⟨_,_,⟨⟩,_,_,_,rfl⟩ := serial
    rfl
  refine ⟨_,_,_,_,_,_,_,Execution.sound (m := meaning keys m) exec prior ?_ boundary,used locals done calls⟩
  intro owner h
  exact header _ _ (h ▸ stages.observedHeader)

/-- Installing this exact ticket retains the local authorization inventory
    on the newly issued edge, with the original input and predecessor. -/
theorem installedEdge {c : RetainedCore.Controller} {x : RetainedCore.Input}
    {out : Ready (scope c.active.state.view c.generation x)}
    (ok : Installed keys m (scope c.active.state.view c.generation x) out) :
    ∃ e, (RetainedCore.install out).active.records.head? = some e ∧
      e.before = c.active.state ∧ e.source = x ∧ e.issued = c.generation ∧
      e.checked.localSapling = out.localSapling ∧ e.after.view = out.after ∧
      Installed keys m (scope e.before.view e.issued e.source) e.checked :=
  ⟨⟨c.generation,x,c.active.state,out⟩,rfl,rfl,rfl,rfl,rfl,rfl,ok⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLocal
