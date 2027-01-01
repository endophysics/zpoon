module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.Policy.StructuralProofs
public import Zcash.Experimental.NU8.Policy.SigopsProofs
public import Zcash.Experimental.NU8.Block.Proofs
public import Zcash.Experimental.NU8.Authorization.LegacyProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Primitives Zcash.Experimental.NU8.Authorization Zcash.Transaction.V7.Shielded.Laws

structure PreparedFrom (sha : Sha256.Interpretation) (q : Request) (p : Prepared) : Prop where
  flight : Ready q.deployment q.input p.flight
  parsed : Block.decodeExact sha Blake2b256.Model.hash q.input = .ok p.block
  view : p.block.view = p.flight.plan.view
  matched : Block.check Blake2b256.Model.hash p.flight.context.block p.block = .ok p.header
  distinct : (p.block.rows.map Block.Row.txid).Nodup
  requested : Block.Resolver.request p.block p.flight.context.block q.parent q.funding
    q.input.job q.input.budget = .ok p.request
  submitted : (Authorization.submit p.flight.context.profile p.request).2 = .ok p.proposal

private theorem prepare_sound {sha q builder p}
    (refines : ∀ plan b, Block.preflight q.input = .ok plan → builder plan = Except.ok b →
      Block.decodeExact sha Blake2b256.Model.hash q.input = .ok b)
    (ok : prepare q builder = .ok p) : PreparedFrom sha q p := by
  simp only [prepare, resolve, thrown, reject_iff, bind_ok, map_ok, pure_ok, Decidable.not_not,
    preflight_iff, Coins.unit_exists, checkUnique_iff] at ok
  obtain ⟨f, ready, _, b, built, checked, compared, unique, r, requested, out, accepted, rfl⟩ := ok
  have parsed := refines f.plan b ready.plan built
  refine ⟨ready,parsed,?_,compared,unique,requested,accepted⟩
  rw [Block.decodeExact, ready.plan] at parsed
  change Block.construct _ _ _ _ = .ok b at parsed
  simp only [Block.construct, bind_ok, pure_ok] at parsed
  obtain ⟨_,_,rfl⟩ := parsed
  rfl

theorem prepare_pure {sha q p} (ok : prepare q (pureBuilder sha q.input) = .ok p) :
    PreparedFrom sha q p :=
  prepare_sound (fun plan _ hp hb => (bind_ok ..).mpr ⟨plan,hp,hb⟩) ok

theorem prepare_staged {sha send q p}
    (truth : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job send))
    (ok : prepare q (stagedBuilder send q.input) = .ok p) : PreparedFrom sha q p := by
  apply prepare_sound _ ok
  intro plan b hp hb
  exact (Block.Staged.decode_success truth (Block.Staged.local_truth q.input.job)
    (q := q.input) (r := b) ((bind_ok ..).mpr ⟨plan,hp,hb⟩)).1

/-- The selected context and the exact resolver parent and inventory can be
consumed without assuming a successful final authorization. -/
theorem PreparedFrom.bindings {sha q p} (s : PreparedFrom sha q p) :
    Block.Source sha Blake2b256.Model.hash q.input p.block ∧
    Block.HeaderMatch Blake2b256.Model.hash p.flight.context.block p.block p.header ∧
    q.parent.economics.cut = p.flight.context.block.cut ∧ p.request.parent = q.parent ∧
    p.request.parameters = ⟨p.flight.context.branch, q.input.job, q.input.budget⟩ ∧
    p.request.funding = q.funding ∧ p.request.transactions = Block.Resolver.manifest p.block ∧
    (Authorization.normalize p.request).transactions = Block.Resolver.manifest p.block ∧
    Coins.Component p.flight.context.profile (Authorization.normalize p.request) p.proposal ∧
    p.proposal.rows.length = p.flight.transactions.length := by
  obtain ⟨_,cut,_,parent,params,funding,manifest,_⟩ := Block.Resolver.request_sound s.requested
  have src := Block.decode_source s.parsed
  refine ⟨src,Block.check_sound s.matched,cut,parent,params,funding,manifest,
    Block.Resolver.normalized_manifest s.requested, ((Authorization.submit_iff ..).mp s.submitted).2.2,?_⟩
  rw [Block.Resolver.original_count src.toInventory s.requested s.submitted, s.view, s.flight.policy.lengths]

theorem prepareState_sound {sha state stop input parent funding p}
    (ok : prepareState sha state stop input parent funding = .ok p) :
    PreparedFrom sha (.ofState state stop input parent funding) p ∧
    p.flight.context.profile = state.profile ∧
    p.flight.context.height = state.height + 1 ∧
    p.flight.context.block.cut.parentId = state.tip.toWireBytes ∧
    state.history.map (·.root) = some p.flight.context.block.history := by
  have ready := prepare_pure (q := Request.ofState state stop input parent funding) (sha := sha) ok
  obtain ⟨_,_,_,height,profile,_,_,tip,_,_,_,root⟩ := selected_bindings ready.flight.policy.selected
  exact ⟨ready,profile,height,tip,root⟩

theorem PreparedFrom.original {sha q p} (s : PreparedFrom sha q p) {i : Nat} {raw}
    (hit : p.block.view.transactions[i]? = some raw) :
    Format p.flight.context raw ∧
    ∃ t row resolved, p.flight.transactions[i]? = some t ∧ Origin raw t ∧
      Admitted p.flight.context i t ∧ Eligible p.flight.context.height p.flight.context.time t ∧
      p.block.rows[i]? = some row ∧ p.proposal.rows[i]? = some resolved ∧
      row.ordinal = i ∧ row.source = raw.source ∧
      resolved.frame.request = ⟨i, raw.source, .all⟩ ∧ resolved.frame.txid = row.txid ∧
      Coins.Original p.request.parameters (Block.Resolver.occurrence row) resolved.frame ∧
      Block.Resolver.sameRoots row resolved.frame = true ∧ Coins.Aligned resolved.frame.inputs resolved.spent := by
  obtain ⟨format,_,_,_,t,atT,origin,admit,eligible⟩ := s.flight.original (s.view ▸ hit)
  obtain ⟨row,r,a,b,ord,source,req,id,original,roots,aligned⟩ :=
    Block.Resolver.original_index s.bindings.1.toInventory s.requested s.submitted hit
  exact ⟨format,t,row,r,atT,origin,admit,eligible,a,b,ord,source,
    by simpa [Block.Resolver.occurrence,ord,source] using req,id,original,roots,aligned⟩

/-- `check` is the public, untrusted-input boundary of each component. The
following evidence is recovered from one actual execution, not assumed as a
Boolean verdict about the scripts or the provider's mathematical honesty. -/
structure Completed (sha : Sha256.Interpretation) (q : Request) (build : PQ.Build) (a : Answers)
    (p : Prepared) (r : PolicyChecked) : Prop where
  prepared : PreparedFrom sha q p
  context : r.context = p.flight.context
  fingerprint : r.fingerprint = p.block.fingerprint
  header : r.headerId = p.block.headerId
  legacy : (Legacy.check p.flight.context.profile p.request a.legacy).2 =
    .ok ⟨p.proposal, a.legacy.records⟩
  pq : (PQ.check p.flight.context.profile p.request build a.pq).2 = .ok ⟨p.proposal, a.pq.records⟩
  resource : charge q.input.cursor p.flight.transactions p.proposal a.pq.records = .ok r.charges

private theorem legacy_exact {p q out t c}
    (ok : Legacy.finish p q out t = .ok c) : c = ⟨out,t.records⟩ := by
  unfold Legacy.finish at ok
  split at ok <;> try contradiction
  split at ok <;> first | contradiction | exact (Except.ok.inj ok).symm

private theorem pq_exact {s out t c} (ok : PQ.finish s out t = .ok c) : c = ⟨out,t.records⟩ := by
  unfold PQ.finish at ok
  repeat' first | contradiction | exact (Except.ok.inj ok).symm | split at ok

theorem finish_sound {sha q p build a r} (prepared : PreparedFrom sha q p)
    (ok : finish p build a = .ok r) : Completed sha q build a p r := by
  simp only [finish, bind_ok, map_ok, pure_ok] at ok
  obtain ⟨lc, legacy, pc, pq, cost, charged, rfl⟩ := ok
  have same := (selected_bindings prepared.flight.policy.selected).2.1
  rw [legacy_exact legacy] at legacy
  have found := pq_exact pq
  rw [found] at pq
  rw [found, same] at charged
  refine ⟨prepared,rfl,rfl,rfl,?_,?_,charged⟩
  · simpa only [Legacy.check, prepared.submitted] using legacy
  · simpa only [PQ.check, prepared.submitted] using pq

theorem submit_sound {sha q build a r} (ok : (submit sha q build a).2 = .ok r) :
    ∃ p, Completed sha q build a p r := by
  obtain ⟨p,ready,done⟩ := (bind_ok ..).mp ok
  exact ⟨p,finish_sound (prepare_pure ready) done⟩

theorem staged_sound {sha send q build a r}
    (truth : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job send))
    (ok : (staged send q build a).2 = .ok r) : ∃ p, Completed sha q build a p r := by
  obtain ⟨p,ready,done⟩ := (bind_ok ..).mp ok
  exact ⟨p,finish_sound (prepare_staged truth ready) done⟩

theorem Completed.resources {sha q build a p r} (s : Completed sha q build a p r) :
    Legacy.Authorized p.flight.context.profile p.request a.legacy ⟨p.proposal,a.legacy.records⟩ ∧
    PQ.Authorized p.flight.context.profile p.request build a.pq ⟨p.proposal,a.pq.records⟩ ∧
    a.pq.records.map PQ.Record.input = PQ.jobs p.proposal ∧
    PQ.Within q.input.cursor.position q.input.cursor.limit (a.pq.records.map PQ.Record.resource) ∧
    (∀ x ∈ a.pq.records, x.input.script = x.input.span.extract q.input.cursor.bytes) ∧
    r.charges = ⟨p.flight.legacy, (p.proposal.rows.map p2shRow).sum,
      (a.pq.records.map fun x => x.resource.sigops).sum,
      (a.pq.records.map fun x => x.resource.dynamic).sum,
      (a.pq.records.map fun x => x.input.span.length).sum⟩ ∧
    r.charges.total ≤ 20000 ∧ r.charges.dynamic ≤ r.charges.covered / 7812 ∧
    r.charges.covered ≤ q.input.cursor.remaining ∧
    r.charges.dynamic ≤ q.input.cursor.remaining / 7812 ∧ r.charges.dynamic ≤ 256 := by
  obtain ⟨_,_,jobs,_,interval,eq,total⟩ := charge_recover s.resource
  rw [← s.prepared.flight.legacy] at eq
  exact ⟨(Legacy.check_iff ..).mp s.legacy, (PQ.check_iff ..).mp s.pq, jobs,
    intervals_within _ _ _ interval, intervals_original _ _ _ interval, eq,total,
    charge_dynamic_covered s.resource s.pq,charge_covered_bound s.resource,
    charge_dynamic_bound s.resource s.pq,charge_dynamic_256 s.resource s.pq s.prepared.flight.policy.bytes⟩

/-- A receipt for an earlier execution cannot authorize this one, even when
its transaction bytes, point values, network and selected branch are equal. -/
theorem Completed.generation {sha q build a p r} (s : Completed sha q build a p r) :
    a.legacy.scope.job = q.input.job ∧ a.pq.session.scope.job = q.input.job ∧
    a.pq.session.build = build := by
  have legacy := ((Legacy.check_iff ..).mp s.legacy).scope
  have pq := ((PQ.check_iff ..).mp s.pq).session
  have params := (Block.Resolver.request_sound s.prepared.requested).2.2.2.2.1
  rw [legacy, pq]
  simp [Legacy.binding, params]

theorem submit_retained (builder q build a) : (submitWith builder q build a).1 = q.parent := rfl

theorem attempt_retained (next send q build a) :
    (attempt next send q build a).1 = next + 1 ∧ (attempt next send q build a).2.1 = q.parent :=
  ⟨rfl,rfl⟩

theorem preflight_failure {q : Request} {e} (bad : preflight q.deployment q.input = .error e)
    (builder build a) : submitWith builder q build a = (q.parent,.error e) := by
  rw [submitWith, prepare, bad]
  rfl

end Zcash.Experimental.NU8.Policy
