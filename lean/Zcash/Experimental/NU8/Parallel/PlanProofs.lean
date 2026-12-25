module

public import Zcash.Experimental.NU8.Parallel.Plan
public import Zcash.Experimental.NU8.Acceptance.AssemblyProofs
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSource
public import Zcash.Experimental.NU8.Acceptance.OldScriptProofs
public import Zcash.Experimental.NU8.Authorization.LegacyRejectionProofs
public import Zcash.Experimental.NU8.Authorization.PQ.SourceProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel

open Acceptance Authorization Zcash.Primitives
open Zcash.Transaction.Digest.V7 (Computed)
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The two directions are important: every physical list slot gets a task,
and a task cannot enter the plan with replacement input, scope, or position. -/
theorem Plan.at_exact {p : Plan} {f : Family} {i : Nat} {xs : List f.Input} {t : Task f}
    (inputs : p.inputs f = .ok xs) :
    p.at f i = .ok (some t) ↔ ∃ j, xs[i]? = some j ∧ t = ⟨p.owner, i, j⟩ := by
  cases found : xs[i]? <;> simp [Plan.at, inputs, Except.map, found, eq_comm]

theorem Plan.at_absent {p : Plan} {f : Family} {i : Nat} {xs : List f.Input}
    (inputs : p.inputs f = .ok xs) : p.at f i = .ok none ↔ xs[i]? = none := by
  cases found : xs[i]? <;> simp [Plan.at, inputs, Except.map, found]

theorem Plan.at_id {p : Plan} {f : Family} {i : Nat} {t : Task f}
    (found : p.at f i = .ok (some t)) : t.id = ⟨p.owner, f, i⟩ := by
  cases h : p.inputs f with
  | error e => simp [Plan.at, h, Except.map] at found
  | ok xs => obtain ⟨j, _, rfl⟩ := (at_exact h).mp found; rfl

/-- Equal input payloads are not deduplicated and do not give equal identities. -/
theorem Plan.distinct_slots {p : Plan} {f g : Family} {i k : Nat} {t : Task f} {u : Task g}
    (a : p.at f i = .ok (some t)) (b : p.at g k = .ok (some u))
    (different : f ≠ g ∨ i ≠ k) : t.id ≠ u.id := by
  rw [at_id a, at_id b]
  intro same
  rcases different with family | position
  · exact family (congrArg JobId.family same)
  · exact position (congrArg JobId.position same)

theorem Plan.slot_lookup {p : Plan} {f : Family} {i : Nat} {xs : List f.Input} {j : f.Input}
    (inputs : p.inputs f = .ok xs) (hit : xs[i]? = some j) :
    p.at f i = .ok (some ⟨p.owner,i,j⟩) :=
  (at_exact inputs).mpr ⟨j, hit, rfl⟩

/-- Origin is a relation on the complete candidate and successful original
mixed preparation, not a hypothesis about a supplied roster of jobs. -/
structure Plan.Coverage (sha : Sha256.Interpretation) (q : Scope) (p : Plan) : Prop where
  candidate : Economics.PreparedFrom sha q p.owner.candidate
  scheduled : MixedShielded.prepare p.owner.candidate.prepared = .ok p.mixed

theorem Plan.coverage_of_prepared {sha q c plan}
    (prepared : Economics.PreparedFrom sha q c)
    (mixed : MixedShielded.prepare c.prepared = .ok plan)
    (session realization limits) : Coverage sha q (ofPrepared session realization limits c plan) :=
  ⟨prepared, mixed⟩

/-- The actual ordered preflight must have finished, including header and
contextual effects checks. The dispatcher is not a second source of jobs. -/
theorem Plan.coverage_of_begin {sha q c header work}
    (prepared : Economics.PreparedFrom sha q c)
    (begun : beginWithHeader q c header = .ok work) (session realization limits) :
    Coverage sha q (ofPrepared session realization limits c work.plan) ∧
      header = .ok work.header ∧ Acceptance.effects q.before c.prepared = .ok work.effects := by
  simp only [beginWithHeader, bind_ok, map_ok, pure_ok] at begun
  obtain ⟨h,hh,p,hp,plan,hplan,rfl⟩ := begun
  exact ⟨coverage_of_prepared prepared hplan session realization limits,hh,hp⟩

variable {p : Plan} {sha : Sha256.Interpretation} {q : Scope}

/-- The same scope, source cursor, predecessor and deployment used by the
original validation. Recovery is bound to the same operational generation. -/
theorem Plan.Coverage.owner (h : p.Coverage sha q) :
    p.owner.scope = q ∧ p.owner.source = q.input.cursor ∧ p.owner.parent = q.before ∧
      p.owner.deployment = q.before.deployment q.stop ∧ p.owner.generation = q.input.job ∧
      p.recoveryJob.generation = q.input.job := by
  have same : p.owner.scope = q := h.candidate.original
  have bound := bound_of_prepared h.candidate.policy
  have recovery := (Economics.recoveryJob_binding p.owner.candidate.prepared).2.1
  refine ⟨same, congrArg (·.input.cursor) same, congrArg (·.before) same,
    congrArg (fun s : Scope => s.before.deployment s.stop) same, congrArg (·.input.job) same, ?_⟩
  calc
    p.recoveryJob.generation = p.owner.candidate.prepared.request.parameters.job :=
      congrArg Economics.RecoveryJob.generation h.candidate.job |>.trans recovery
    _ = q.input.job := bound.job

theorem Plan.Coverage.original (h : p.Coverage sha q) (supported : Supported q) :
    Original sha q p.owner.candidate := original_of_prepared supported h.candidate

theorem Plan.Coverage.mixedPrepared (h : p.Coverage sha q) :
    p.mixed.prepared = p.owner.candidate.prepared := by
  rcases h with ⟨_, scheduled⟩
  simp only [MixedShielded.prepare, bind_ok, pure_ok] at scheduled
  obtain ⟨rows, _, same⟩ := scheduled
  exact congrArg MixedShielded.Plan.prepared same.symm

theorem Plan.Coverage.mixed_length (h : p.Coverage sha q) :
    p.mixed.rows.length = p.owner.candidate.prepared.block.view.transactions.length :=
  MixedShielded.prepare_length h.scheduled

/-- This witness uses the original block framing, typed resolved coins (also
for same-block spends), the per-occurrence signing row and the mixed dispatch
at that physical ordinal. -/
theorem Plan.Coverage.original_at (h : p.Coverage sha q) {i : Nat} {tx : Block.Wire.Tx}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some tx) :
    let prep := p.owner.candidate.prepared
    ∃ b r s row,
      prep.block.rows[i]? = some b ∧ prep.proposal.rows[i]? = some r ∧
      prep.proposal.signatures[i]? = some s ∧ p.mixed.rows[i]? = some row ∧
      b.ordinal = i ∧ b.source = tx.source ∧ r.frame.request = ⟨i,tx.source,.all⟩ ∧
      r.frame.txid = b.txid ∧ Coins.Original prep.request.parameters (Block.Resolver.occurrence b) r.frame ∧
      Coins.Aligned r.frame.inputs r.spent ∧
      MixedShielded.row prep.request.parent.economics.cut i tx r s = .ok row :=
  MixedShielded.original_at h.candidate.policy h.scheduled hit

/-- Zipping the transparent job groups never drops a transaction of the real
block. Each transaction has a group in both families, even if it is empty. -/
theorem Plan.Coverage.transparent_groups_at (h : p.Coverage sha q) {i : Nat} {tx}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some tx) :
    let out := p.owner.candidate.prepared.proposal
    ∃ r s, out.rows[i]? = some r ∧ out.signatures[i]? = some s ∧
      r.frame.request = ⟨i,tx.source,.all⟩ ∧
      (Legacy.groups out)[i]? = some (Legacy.jobsFor r s) ∧
      (PQ.groups out)[i]? = some (PQ.jobsFor r s) := by
  obtain ⟨_,r,s,_,_,found,signed,_,_,_,req,_,_,_,_⟩ := h.original_at hit
  exact ⟨r,s,found,signed,req,by simp [Legacy.groups, List.zip, List.getElem?_zipWith, found, signed],
    PQ.group_at found signed⟩

/-- A real legacy input has exactly the original site, signing digest and
output script at its logical flattened offset, even if its VM makes no calls. -/
theorem Plan.Coverage.legacy_at (h : p.Coverage sha q) {i k : Nat} {tx r view roots t input}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some tx)
    (row : p.owner.candidate.prepared.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) (present : view.transparent = some t)
    (wire : t.body.effects.inputs[k]? = some input) :
    let prep := p.owner.candidate.prepared
    let n := Legacy.offset prep.proposal i + k
    ∃ x s j, Authorization.Bound prep.flight.context.profile prep.request prep.proposal i x r view roots s ∧
      Legacy.OriginalJob i k x r s view t input j ∧
      p.at .legacy n = .ok (some ⟨p.owner,n,j⟩) := by
  obtain ⟨x,s,_,bound⟩ := MixedShielded.original_modern_bound h.candidate.policy h.scheduled hit row body
  obtain ⟨j,found,source⟩ := Legacy.job_at bound present wire
  have group : (Legacy.groups p.owner.candidate.prepared.proposal)[i]? = some (Legacy.jobsFor r (some s)) := by
    simp [Legacy.groups, List.zip, List.getElem?_zipWith, row, bound.signed]
  exact ⟨x,s,j,bound,source,slot_lookup rfl (PQ.flatten_at group found)⟩

theorem Plan.Coverage.legacy_origin (h : p.Coverage sha q) {n : Nat} {t : Task .legacy}
    (hit : p.at .legacy n = .ok (some t)) :
    let prep := p.owner.candidate.prepared
    let j := t.input
    ∃ x r v roots s bundle input,
      Authorization.Bound prep.flight.context.profile prep.request prep.proposal j.occurrence x r v roots s ∧
      v.transparent = some bundle ∧ bundle.body.effects.inputs[j.context.inputIndex]? = some input ∧
      Legacy.OriginalJob j.occurrence j.context.inputIndex x r s v bundle input j ∧
      n = Legacy.offset prep.proposal j.occurrence + j.context.inputIndex := by
  obtain ⟨j,found,rfl⟩ := (at_exact rfl).mp hit
  exact Legacy.prepared_job h.candidate.policy.submitted found

theorem Plan.Coverage.legacy_source (h : p.Coverage sha q) {n : Nat} {t : Task .legacy}
    (hit : p.at .legacy n = .ok (some t)) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[t.occurrence]? = some tx ∧
      t.source = some tx.source := by
  obtain ⟨_,r,_,_,_,_,_,bound,_,_,_,_⟩ := h.legacy_origin hit
  obtain ⟨tx, original⟩ := ((bound_of_prepared h.candidate.policy).occurrence _ _ bound.row).2
  obtain ⟨j,_,rfl⟩ := (at_exact rfl).mp hit
  exact ⟨tx, original.1, by simp [Task.source, Task.occurrence, original.1]⟩

/-- For the actual supported-PQ capability, no input can be lost to a zip.
This premise is the checker's source-local capability test, not a claim about
the plan's inventory or the answer to any signature check. -/
theorem Plan.Coverage.pq_at (h : p.Coverage sha q) {i k : Nat} {tx r view roots t input}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some tx)
    (row : p.owner.candidate.prepared.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) (present : view.transparent = some t)
    (supported : PQ.supported p.owner.candidate.prepared.proposal = true)
    (wire : t.body.effects.pqInputs[k]? = some input) :
    let prep := p.owner.candidate.prepared
    let n := PQ.offset prep.proposal i + k
    ∃ x s j, Authorization.Bound prep.flight.context.profile prep.request prep.proposal i x r view roots s ∧
      PQ.OriginalJob i k r s t input j ∧ p.at .pq n = .ok (some ⟨p.owner,n,j⟩) := by
  obtain ⟨x,s,_,bound⟩ := MixedShielded.original_modern_bound h.candidate.policy h.scheduled hit row body
  have eligible := PQ.supported_row supported row bound.signed
  obtain ⟨j,found,source⟩ := PQ.job_at body present eligible wire
  rw [bound.ordinal] at source
  exact ⟨x,s,j,bound,source,slot_lookup rfl (PQ.flatten_at (PQ.group_at row bound.signed) found)⟩

/-- Even before the capability gate, any PQ task that was projected belongs
to one actual resolved occurrence. The gate is used only for the converse
that all wire inputs are eligible for this implementation. -/
theorem Plan.Coverage.pq_source (h : p.Coverage sha q) {n : Nat} {t : Task .pq}
    (hit : p.at .pq n = .ok (some t)) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[t.occurrence]? = some tx ∧
      t.source = some tx.source := by
  obtain ⟨j,atJob,rfl⟩ := (at_exact rfl).mp hit
  change PQ.Job at j
  have member : j ∈ (PQ.groups p.owner.candidate.prepared.proposal).flatten := List.mem_of_getElem? atJob
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatten.mp member
  obtain ⟨i,lt,groupEq⟩ := List.mem_iff_getElem.mp inGroups
  have get : (PQ.groups p.owner.candidate.prepared.proposal)[i]? = some group :=
    List.getElem?_eq_some_iff.mpr ⟨lt,groupEq⟩
  let out := p.owner.candidate.prepared.proposal
  change (PQ.groups out)[i]? = some group at get
  cases row : out.rows[i]? <;> cases sign : out.signatures[i]? <;>
    simp [PQ.groups, List.zip, List.getElem?_zipWith, row, sign] at get
  rename_i r signed
  rw [← get] at inGroup
  have occurrence : j.occurrence = r.frame.request.ordinal := by
    cases body : r.frame.body with
    | old b => cases signed <;> simp [PQ.jobsFor, body] at inGroup
    | modern view roots =>
      cases signed with
      | none => simp [PQ.jobsFor, body] at inGroup
      | some signed =>
        cases present : view.transparent with
        | none => simp [PQ.jobsFor, body, present] at inGroup
        | some bundle =>
          simp only [PQ.jobsFor, body, present, List.mem_map] at inGroup
          obtain ⟨⟨site,coin,msg⟩,_,rfl⟩ := inGroup
          rfl
  obtain ⟨ord, tx, atTx, _⟩ := (bound_of_prepared h.candidate.policy).occurrence i r row
  exact ⟨tx,by simpa only [Task.occurrence, occurrence, ord] using atTx,
    by simp [Task.source, Task.occurrence, occurrence, ord, atTx]⟩

/-- The absence of a signed result, the old format, or an absent V7
transparent bundle contributes no transparent V7 tasks. No fallback jobs. -/
theorem transparent_jobs_absent {r : Coins.Resolved} {s : Option Computed}
    (absent : s = none ∨ (∃ b, r.frame.body = .old b) ∨
      (∃ v roots, r.frame.body = .modern v roots ∧ v.transparent = none)) :
    Legacy.jobsFor r s = [] ∧ PQ.jobsFor r s = [] := by
  rcases absent with rfl | ⟨b,body⟩ | ⟨v,roots,body,missing⟩
  · cases h : r.frame.body <;> simp [Legacy.jobsFor, PQ.jobsFor, h]
  · cases s <;> simp [Legacy.jobsFor, PQ.jobsFor, body]
  · cases s <;> simp [Legacy.jobsFor, PQ.jobsFor, body, missing]

/-- A successful old planning stage pairs all original inputs with all
resolved coins, and reports empty groups for modern rows and coinbase. -/
theorem Plan.old_coverage {jobs} (ok : p.old = .ok jobs) :
    OldScript.RowsCoverage p.owner.candidate.prepared.request.parameters.epoch
      p.owner.candidate.prepared.proposal.rows jobs := OldScript.planRows_sound ok

private theorem old_pair_identity
    {occ tx prev n wires coins outs jobs}
    (paired : OldScript.Paired occ tx prev n wires coins outs jobs) :
    ∀ j ∈ jobs, j.occurrence = occ ∧ j.tx = tx ∧ j.previous = prev := by
  induction paired with
  | nil => simp
  | cons _ _ ih =>
    intro j member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨rfl,rfl,rfl⟩
    · exact ih j later

private theorem old_job_row {epoch rows jobs}
    (covered : OldScript.RowsCoverage epoch rows jobs) :
    ∀ j ∈ jobs, ∃ r ∈ rows, j.occurrence = r.frame.request.ordinal ∧
      ∃ d, OldScript.decode r = .ok (some d) ∧ j.tx = d.tx := by
  induction covered with
  | nil => simp
  | cons first _ ih =>
    intro j member
    rcases List.mem_append.mp member with front | back
    · cases first with
      | modern _ => simp at front
      | coinbase _ _ _ _ _ => simp at front
      | spends d _ _ decoded _ _ _ paired =>
        obtain ⟨occ,view,_⟩ := old_pair_identity paired j front
        exact ⟨_,List.mem_cons_self,occ,d,decoded,view⟩
    · obtain ⟨r, mem, rest⟩ := ih j back
      exact ⟨r,List.mem_cons_of_mem _ mem,rest⟩

theorem Plan.Coverage.old_source (h : p.Coverage sha q) {n : Nat} {t : Task .old}
    (hit : p.at .old n = .ok (some t)) :
    ∃ r tx d, p.owner.candidate.prepared.proposal.rows[t.occurrence]? = some r ∧
      p.owner.candidate.prepared.block.view.transactions[t.occurrence]? = some tx ∧
      t.source = some tx.source ∧
      OldScript.decode r = .ok (some d) ∧ t.input.tx = d.tx := by
  cases planned : p.old with
  | error e => simp [Plan.at, Plan.inputs, planned, Except.map] at hit
  | ok js =>
    have inputs : p.inputs .old = .ok js := planned
    obtain ⟨j, atJob, rfl⟩ := (at_exact inputs).mp hit
    obtain ⟨r, member, occ, d, decoded, same⟩ :=
      old_job_row (p.old_coverage planned) j (List.mem_of_getElem? atJob)
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp member
    have row := List.getElem?_eq_getElem lt
    obtain ⟨ord, tx, atTx, _⟩ := (bound_of_prepared h.candidate.policy).occurrence _ _ row
    refine ⟨_,tx,d,?_,?_,?_,decoded,same⟩
    · simpa only [Task.occurrence, occ, ord] using row
    · simpa only [Task.occurrence, occ, ord] using atTx
    · simp [Task.source, Task.occurrence, occ, ord, atTx]

/-- A planning failure is a barrier refusal, not an empty family or work
that could run despite the refusal. -/
theorem Plan.old_error {e} (bad : p.old = .error e) (i : Nat) : p.at .old i = .error e := by
  simp [Plan.at, Plan.inputs, bad, Except.map]

/-- Per-row schedule in the same execution order as `MixedShielded.jobs`. -/
def shieldedRowJobs : MixedShielded.Row → List MixedShielded.Job
  | .old r => r.pools.map (MixedShielded.Job.old r)
  | .modern js => js.map MixedShielded.Job.modern

private theorem flatten_shielded_rows (rs : List MixedShielded.Row) :
    (rs.map shieldedRowJobs).flatten = rs.flatMap shieldedRowJobs := by
  induction rs with
  | nil => rfl
  | cons row rest ih => simp [ih]

theorem Plan.shielded_at {i k : Nat} {row : MixedShielded.Row} {j : MixedShielded.Job}
    (atRow : p.mixed.rows[i]? = some row) (atJob : (shieldedRowJobs row)[k]? = some j) :
    let n := ((p.mixed.rows.take i).flatMap shieldedRowJobs).length + k
    p.at .shielded n = .ok (some ⟨p.owner,n,j⟩) := by
  have group : (p.mixed.rows.map shieldedRowJobs)[i]? = some (shieldedRowJobs row) := by
    simp [List.getElem?_map, atRow]
  have found := PQ.flatten_at group atJob
  rw [← List.map_take, flatten_shielded_rows, flatten_shielded_rows] at found
  exact slot_lookup rfl found

/-- Old-format pool demand retains the exact view and shared signing digest.
The row here includes *all* present pools, in source order. -/
theorem Plan.Coverage.old_shielded_row (h : p.Coverage sha q) {i}
    {v : Zcash.Validation.Historical.ActionAuthorization.TxView} {r : Coins.Resolved} {b}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some (Block.Wire.Tx.old v.supported))
    (row : p.owner.candidate.prepared.proposal.rows[i]? = some r)
    (body : r.frame.body = .old b) :
    ∃ outputs message,
      MixedShielded.LegacyPrevious r.spent outputs ∧ v.CommonMessage Blake2b256.Model.hash outputs message ∧
      p.mixed.rows[i]? = some (MixedShielded.Row.old ⟨i,r,v,outputs,message,MixedShielded.pools v⟩) :=
  MixedShielded.original_old_vector h.candidate.policy h.scheduled hit row body

/-- Modern demand accounts for every original pool, proof and V7 signing site.
`Inventory` retains the exact `UseSite` and digest at each position, including
binding sites and output-only or zero-delta bundles. -/
theorem Plan.Coverage.modern_shielded_row (h : p.Coverage sha q) {i tx r view roots}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some (.v7 tx))
    (row : p.owner.candidate.prepared.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) :
    let prep := p.owner.candidate.prepared
    ∃ x s bs, Authorization.Bound prep.flight.context.profile prep.request prep.proposal i x r view roots s ∧
      Shielded.Inventory (Shielded.required view) (Shielded.messages s) bs ∧
      p.mixed.rows[i]? = some (.modern (bs.map (Shielded.job prep.request.parent.economics.cut s))) :=
  MixedShielded.original_modern_inventory h.candidate.policy h.scheduled hit row body

/-- An empty modern bundle inventory produces no native job, while the
source occurrence and its independent transparent demand are retained. -/
theorem Plan.Coverage.modern_shielded_absent (h : p.Coverage sha q) {i : Nat} {tx} {r : Coins.Resolved} {view roots}
    (hit : p.owner.candidate.prepared.block.view.transactions[i]? = some (Block.Wire.Tx.v7 tx))
    (row : p.owner.candidate.prepared.proposal.rows[i]? = some r)
    (body : r.frame.body = .modern view roots) (empty : Shielded.required view = []) :
    p.mixed.rows[i]? = some (MixedShielded.Row.modern []) := by
  obtain ⟨_,_,bs,_,inv,out⟩ := h.modern_shielded_row hit row body
  have absent : bs = [] := List.map_eq_nil_iff.mp (inv.owners.trans empty)
  simpa [absent] using out

private theorem old_shielded_ordinal {p : Plan} {n i : Nat} {r v row job}
    (dispatch : MixedShielded.old i r v = .ok row) (member : job ∈ shieldedRowJobs row) :
    (⟨p.owner,n,job⟩ : Task .shielded).occurrence = i := by
  obtain ⟨_,_,_,_,rfl⟩ := MixedShielded.old_sound dispatch
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  rfl

/-- Inverting a scheduled bundle recovers its physical transaction index,
including both older wire formats and the V7 digest's original ordinal. -/
theorem Plan.Coverage.shielded_source (h : p.Coverage sha q) {n : Nat} {t : Task .shielded}
    (hit : p.at .shielded n = .ok (some t)) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[t.occurrence]? = some tx ∧
      t.source = some tx.source := by
  obtain ⟨job, atJob, rfl⟩ := (at_exact rfl).mp hit
  change MixedShielded.Job at job
  have member : job ∈ p.mixed.rows.flatMap shieldedRowJobs := List.mem_of_getElem? atJob
  obtain ⟨row, inRows, member⟩ := List.mem_flatMap.mp member
  obtain ⟨i, lt, rowEq⟩ := List.mem_iff_getElem.mp inRows
  have atRow : p.mixed.rows[i]? = some row := List.getElem?_eq_some_iff.mpr ⟨lt,rowEq⟩
  have within := h.mixed_length ▸ lt
  obtain ⟨tx, atTx⟩ : ∃ tx, p.owner.candidate.prepared.block.view.transactions[i]? = some tx :=
    ⟨_,List.getElem?_eq_getElem within⟩
  obtain ⟨_,r,s,row',_,resolved,_,scheduled,_,_,request,_,_,_,dispatch⟩ := h.original_at atTx
  rw [atRow] at scheduled
  cases scheduled
  have occurrence : (⟨p.owner,n,job⟩ : Task .shielded).occurrence = i := by
    cases tx with
    | old view =>
      cases view <;> cases body : r.frame.body <;> cases s <;>
        simp [MixedShielded.row, request, body] at dispatch <;>
        exact old_shielded_ordinal dispatch member
    | v7 view =>
      cases body : r.frame.body with
      | old b => cases s <;> simp [MixedShielded.row, request, body] at dispatch
      | modern view' roots =>
        obtain ⟨x,s',bs,bound,_,planRow⟩ := h.modern_shielded_row atTx resolved body
        rw [atRow] at planRow
        cases planRow
        simp only [shieldedRowJobs, List.map_map, List.mem_map] at member
        obtain ⟨bundle,_,rfl⟩ := member
        simp [Task.occurrence, Shielded.job, bound.computation.query, Coins.signingQuery, bound.ordinal]
  exact ⟨tx, by simpa only [occurrence] using atTx, by simp [Task.source, occurrence, atTx]⟩

theorem Plan.Coverage.recovery_ready (h : p.Coverage sha q) : p.recoveryJob.ready = true := by
  change p.owner.candidate.job.ready = true
  rw [h.candidate.job]
  exact Economics.recoveryJob_prepared_ready h.candidate.policy

/-- Recovery is one native exchange exactly for a nonempty first-coinbase
inventory, including all of its original Actions, never one exchange per Action. -/
theorem Plan.Coverage.recovery_exact (h : p.Coverage sha q) :
    (p.recovery = [] ↔ p.recoveryJob.actions = []) ∧
    (p.recovery = [p.recoveryJob] ↔ p.recoveryJob.actions ≠ []) := by
  cases actions : p.recoveryJob.actions <;> simp [Plan.recovery, h.recovery_ready, actions]

theorem Plan.Coverage.recovery_source (h : p.Coverage sha q) {tx : Block.Wire.Tx}
    (hit : p.owner.candidate.prepared.block.view.transactions[0]? = some tx) :
    p.recoveryJob.source = tx.source := by
  obtain ⟨_,r,_,_,_,row,_,_,_,_,req,_,_,_,_⟩ := h.original_at hit
  have first : p.owner.candidate.prepared.proposal.rows.head? = some r := by
    cases rows : p.owner.candidate.prepared.proposal.rows <;> simp_all
  change p.owner.candidate.job.source = tx.source
  rw [h.candidate.job]
  simp [Economics.recoveryJob, first, req]

theorem Plan.Coverage.recovery_task_source (h : p.Coverage sha q) {n : Nat} {t : Task .recovery}
    (hit : p.at .recovery n = .ok (some t)) : t.source = some t.input.source := by
  obtain ⟨job, atJob, rfl⟩ := (at_exact rfl).mp hit
  change Economics.RecoveryJob at job
  change p.recovery[n]? = some job at atJob
  have demanded : job ∈ p.recovery := List.mem_of_getElem? atJob
  have same : job = p.recoveryJob := by
    cases actions : p.recoveryJob.actions with
    | nil => simp [h.recovery_exact.1.mpr actions] at demanded
    | cons a rest =>
      rw [h.recovery_exact.2.mpr (by simp [actions])] at demanded
      exact List.mem_singleton.mp demanded
  have nonempty : p.owner.candidate.prepared.block.view.transactions ≠ [] := by
    rw [h.candidate.policy.view]
    exact h.candidate.policy.flight.policy.nonempty
  cases txs : p.owner.candidate.prepared.block.view.transactions with
  | nil => exact False.elim (nonempty txs)
  | cons tx rest =>
    have original : p.owner.candidate.prepared.block.view.transactions[0]? = some tx := by simp [txs]
    simp [Task.source, Task.occurrence, original, same, h.recovery_source original]

namespace Stage

/-- All authorizing tasks require completed ordered preflight, and none
can bypass the existing consumer, state construction or publication. -/
theorem authorization_window (f : Family) : Before .preflight (.family f) ∧
    Before (.family f) .authorize ∧ Before .authorize .construct ∧ Before .construct .publish := by
  cases f <;> simp [Before, rank]

theorem transparent_gate (f : Family) :
    Before (.family f) .transparentCheck ↔ f = .legacy ∨ f = .pq ∨ f = .old := by
  cases f <;> simp [Before, rank]

theorem shielded_after_check : Before .transparentCheck (.family .shielded) := by show 4 < 5; decide

theorem recovery_after_shielded : Before (.family .shielded) (.family .recovery) := by show 5 < 6; decide

theorem legacy_before_pq : Before (.family .legacy) (.family .pq) := by show 1 < 2; decide

theorem pq_before_old : Before (.family .pq) (.family .old) := by show 2 < 3; decide

theorem Before.trans {a b c : Stage} (ab : Before a b) (bc : Before b c) : Before a c :=
  Nat.lt_trans ab bc

/-- Family barriers do not imply a serial order among independent VMs or
bundle tasks within that family. VM continuations remain internal to a task. -/
theorem same_family_independent {f : Family} (a b : Task f) :
    ¬Before a.stage b.stage ∧ ¬Before b.stage a.stage :=
  ⟨Nat.lt_irrefl _, Nat.lt_irrefl _⟩

end Stage

end Zcash.Experimental.NU8.Parallel
