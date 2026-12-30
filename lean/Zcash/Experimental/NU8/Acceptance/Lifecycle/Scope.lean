module

public import Zcash.Experimental.NU8.Acceptance.Lifecycle.History
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaAuthorization
public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Coverage

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded
open Zcash.Experimental.NU8.Authorization.Shielded (Action ActionPlan Receipt job)
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open ShieldedState (Bundle Events Site)
open Statement (PublicInputs encodeBase decodeBase)

/-- The two source adapters index the same owning-pool coordinates. -/
def historicalPool : Zcash.Transaction.V7.Shielded.Pool → ActionAuthorization.Pool
  | .orchard => .orchard
  | .ironwood => .ironwood

private theorem index_sites (pool : ShieldedState.Pool) (pick : Bundle → List ShieldedState.Field)
    {rows : List Events} {i j : Nat} {e : Events} {b : Bundle} {f : ShieldedState.Field}
    (row : rows[i]? = some e) (own : e.bundle pool = some b) (field : (pick b)[j]? = some f) :
    (ShieldedState.sites pool pick rows)[(ShieldedState.sites pool pick (rows.take i)).length + j]? =
      some ⟨e.ordinal, f⟩ := by
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp row
  have split : rows = rows.take i ++ e :: rows.drop (i+1) := by
    rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  rw [congrArg (ShieldedState.sites pool pick) split]
  simp only [ShieldedState.sites, List.flatMap_append, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.flatMap_cons, own, Option.toList_some]
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp field).1)]
  simp [List.getElem?_map, field]

private theorem action_length (pool : ActionAuthorization.Pool) (row : Coins.Resolved) :
    ((ShieldedState.sites (statePool pool) Bundle.nullifiers [ShieldedState.events row]).length) =
      (ShieldedState.sites (statePool pool) Bundle.commitments [ShieldedState.events row]).length := by
  cases h : row.frame.body with
  | old b =>
    cases b with
    | v5 v =>
      cases pool <;> cases hv : v.orchard.tail <;>
        simp [ShieldedState.sites, ShieldedState.events, h, statePool, Events.bundle,
          ShieldedState.oldAction, hv, ShieldedState.actionFields]
    | v6 v =>
      cases ho : v.orchard.tail <;> cases hi : v.ironwood.tail <;> cases pool <;>
        simp [ShieldedState.sites, ShieldedState.events, h, statePool, Events.bundle,
          ShieldedState.oldAction, ho, hi, ShieldedState.actionFields]
  | modern v roots =>
    cases ho : v.shielded.orchard <;> cases hi : v.shielded.ironwood <;> cases pool <;>
      simp [ShieldedState.sites, ShieldedState.events, h, statePool, Events.bundle,
        ShieldedState.modernAction, ho, hi, ShieldedState.actionFields]

private theorem action_lengths (pool : ActionAuthorization.Pool) (rows : List Coins.Resolved) :
    (ShieldedState.nullifiers (statePool pool) (rows.map ShieldedState.events)).length =
      (ShieldedState.commitments (statePool pool) (rows.map ShieldedState.events)).length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have head := action_length pool row
    simp only [ShieldedState.sites, List.flatMap_singleton] at head
    simp only [ShieldedState.nullifiers, ShieldedState.commitments, ShieldedState.sites,
      List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [head, ih]

/-- Pool-relative physical position in the candidate. A disabled Action
occupies one position just like any other serialized Action. -/
def candidateIndex (pool : ActionAuthorization.Pool) (rows : List Events) (i j : Nat) : Nat :=
  (ShieldedState.nullifiers (statePool pool) (rows.take i)).length + j

def nullifierSite (ordinal j : Nat) (effect : WireV5.Action.View) : Site :=
  ⟨ordinal, ShieldedState.fieldAt j effect.span.start 32 effect.nullifier⟩

private theorem modern_event {r : Coins.Resolved} {v roots pool source}
    (body : r.frame.body = .modern v roots) (found : v.shielded.protocol pool = some source) :
    ∃ b, (ShieldedState.events r).bundle (statePool (historicalPool pool)) = some b ∧
      b.balance = source.owner.balance ∧ b.anchor = some
        (ShieldedState.anchorValue source.owner.authCursor.bytes source.body.auth.anchor, source.body.auth.anchor) ∧
      ShieldedState.ActionReadback source.body.effects.actions b := by
  have read := (ShieldedState.events_readback r).2.2.2.2
  rw [body] at read
  cases pool with
  | orchard =>
    change v.shielded.orchard = some source at found
    have owned : ShieldedState.ModernActionReadback v.shielded.orchard (ShieldedState.events r).orchard := read.2.1
    rw [found] at owned
    cases h : (ShieldedState.events r).orchard with
    | none => simp [ShieldedState.ModernActionReadback, h] at owned
    | some b => exact ⟨b,h,by simpa [ShieldedState.ModernActionReadback,h] using owned⟩
  | ironwood =>
    change v.shielded.ironwood = some source at found
    have owned : ShieldedState.ModernActionReadback v.shielded.ironwood (ShieldedState.events r).ironwood := read.2.2
    rw [found] at owned
    cases h : (ShieldedState.events r).ironwood with
    | none => simp [ShieldedState.ModernActionReadback, h] at owned
    | some b => exact ⟨b,h,by simpa [ShieldedState.ModernActionReadback,h] using owned⟩

private theorem anchor_word {v} {b : ActionPlan} {flags a row} (source : PlanSource v b)
    (fields : RowSource b flags a row) :
    ShieldedState.anchorValue b.source.owner.authCursor.bytes b.source.body.auth.anchor = encodeBase row.anchor := by
  obtain ⟨afterAnchor, _, _, anchor, _, _, _⟩ := source.wire.2.2.1
  let c := b.source.owner.authCursor
  let raw := littleEndianValue c.bytes c.position 32
  have wire : Zcash.Encoding.Words.Hash32WireSpec c (BitVec.ofNat 256 raw) afterAnchor := ⟨raw,⟨anchor.1,rfl⟩,rfl⟩
  have encoded := Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_toWireBytes wire
  have bytes := fields.anchor
  rw [Span.extract, anchor.2.1, anchor.2.2] at bytes
  have same := congrArg Hash32.ofWireBytes (encoded.symm.trans bytes.symm)
  simp only [Hash32.ofWireBytes_toWireBytes, Option.some.injEq] at same
  simpa only [ShieldedState.anchorValue, anchor.2.1, c, raw] using same

structure RowAt {m p plan es u} (use : AcceptedUse m p plan es u) (j : Nat)
    (effect : WireV5.Action.View) (a : Action) (row : PublicInputs) : Prop where
  effectAt : u.action.source.body.effects.actions[j]? = some effect
  actionAt : u.action.actions[j]? = some a
  effect_eq : a.effect = effect
  publicAt : use.input.actions[j]? = some row
  matrixAt : use.rows.rows[j]? = some (row.instanceValues.map encodeBase)
  fields : RowSource u.action use.rows.flags a row
  signature : ∃ record, u.action.source.body.auth.actionSigs[j]? = some record ∧
    a.auth.site = ⟨u.action.source.owner, .action j effect.span u.action.source.body.auth.proof, record⟩

theorem RowAt.nullifier_wire {m p plan es u} {use : AcceptedUse m p plan es u} {j effect action row}
    (selected : RowAt use j effect action row) :
    (nullifierSite u.ordinal j effect).field.span.extract u.tx.cursor.bytes = effect.nullifier.toWireBytes := by
  obtain ⟨_, es, _, _, _, _, _, _, _, _, wire, located, _⟩ := use.source.wire.action selected.effectAt
  obtain ⟨start, _, afterCv, afterNf, _, _, _, _, cv, nf, _⟩ := wire
  have slice := Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_toWireBytes nf
  have cvNext := cv.choose_spec.1.1.2.1
  have nfNext := nf.choose_spec.1.1.2.1
  have original := use.source.owner.2.1
  rw [use.bounded] at original
  have origEffect : u.action.source.owner.effectCursor.bytes = u.tx.cursor.bytes := by
    change u.action.source.owner.envelope.cursor.bytes = u.tx.cursor.bytes
    rw [original]
    rfl
  have cvBytes : afterCv.bytes = u.tx.cursor.bytes := by
    rw [cvNext]
    exact located.1.trans origEffect
  have lo : afterCv.position = effect.span.start + 32 := by rw [cvNext, start]; rfl
  have hi : afterNf.position = effect.span.start + 32 + 32 := by rw [nfNext, ← lo]; rfl
  simpa only [nullifierSite, ShieldedState.fieldAt, Span.extract, cvBytes, lo, hi] using slice

/-- The exact insertion in the current parent map, not the selected old
anchor map. The prepared table's lookups are related to the installed table. -/
structure Insertion (pool : ActionAuthorization.Pool) (before after : Acceptance.State)
    (past : List Hash32) (rows : List Events) (position : Nat) (key : Hash32) : Prop where
  parentAbsent : key ∉ past
  priorAbsent : key ∉ (ShieldedState.Inventory.keys (statePool pool) rows).take position
  ordered : ∃ middle final : HashSet,
    SourceFreshEntries (notePool pool before).nullifiers
      ((ShieldedState.Inventory.keys (statePool pool) rows).take position) middle ∧
    ShieldedInventory.Exact middle (past ++ (ShieldedState.Inventory.keys (statePool pool) rows).take position) ∧
    middle[key]? = none ∧ (middle.insert key key)[key]? = some key ∧
    SourceFreshEntries (middle.insert key key)
      ((ShieldedState.Inventory.keys (statePool pool) rows).drop (position + 1)) final ∧
    ∀ k v : Hash32, final[k]? = some v ↔ (notePool pool after).nullifiers[k]? = some v
  inserted : (notePool pool after).nullifiers[key]? = some key

private theorem insertion {m q out build c w r a trees mmr past recent pool pos key}
    (step : Transition m q out build c w r a trees mmr) (prior : BranchParent m past recent q.before)
    (found : (ShieldedState.Inventory.keys (statePool pool) w.effects.rows)[pos]? = some key) :
    Insertion pool q.before out (keys pool (Branch.occurrences past) recent) w.effects.rows pos key := by
  let ks := ShieldedState.Inventory.keys (statePool pool) w.effects.rows
  obtain ⟨bound, atKey⟩ := List.getElem?_eq_some_iff.mp found
  have pieces : ks.take pos ++ key :: ks.drop (pos+1) = ks := by
    rw [← atKey, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have fresh := fresh_of_step step pool
  change SourceFreshEntries _ ks _ at fresh
  have present := (ShieldedState.Inventory.fresh_lookup fresh key key).2 (.inl ⟨List.mem_of_getElem? found,rfl⟩)
  rw [← pieces] at fresh
  obtain ⟨middle, leading, absent, trailing⟩ := ShieldedState.Inventory.fresh_prefix fresh
  have inv := prior.inventory pool
  have exactPrior := (ShieldedInventory.fresh_exact_nodup leading inv.1 inv.2).1
  have disjoint := (exactPrior.absent_iff key).1 absent
  exact ⟨fun h => disjoint (List.mem_append_left _ h), fun h => disjoint (List.mem_append_right _ h),
    ⟨middle, _, leading, exactPrior, absent, by simp, trailing,
      fun _ _ => (installed_fresh step pool _ _).symm⟩, (installed_fresh step pool _ _).2 present⟩

/-- All conclusions refer to the same original accepted occurrence and to the
same transition. There is no auxiliary input even in the observer scope. -/
structure ScopedAt {m q child build c w r a trees mmr past recent u}
    (prior : BranchParent m past recent q.before) (step : Transition m q child build c w r a trees mmr)
    (use : AcceptedUse m c.prepared w.plan r.shielded u) (j : Nat)
    (effect : WireV5.Action.View) (action : Action) (row : PublicInputs) : Prop where
  selection : RowAt use j effect action row
  nullifier : (ShieldedState.nullifiers (statePool (historicalPool u.action.pool)) w.effects.rows)[candidateIndex
    (historicalPool u.action.pool) w.effects.rows u.ordinal j]? = some (nullifierSite u.ordinal j effect)
  commitment : (ShieldedState.commitments (statePool (historicalPool u.action.pool)) w.effects.rows)[candidateIndex
    (historicalPool u.action.pool) w.effects.rows u.ordinal j]? = some (commitmentSite u.ordinal j effect)
  anchor : ∃ old suffix, AnchorCut m past recent (historicalPool u.action.pool) (encodeBase row.anchor) old suffix
  insert : Insertion (historicalPool u.action.pool) q.before child
    (keys (historicalPool u.action.pool) (Branch.occurrences past) recent) w.effects.rows
    (candidateIndex (historicalPool u.action.pool) w.effects.rows u.ordinal j) effect.nullifier
  leaf : ∃ node, let inputs := w.effects.inputs
    let leaves := match u.action.pool with | .orchard => inputs.orchard.leaves | .ironwood => inputs.ironwood.leaves
    leaves[candidateIndex (historicalPool u.action.pool) w.effects.rows u.ordinal j]? = some node ∧
      encodeBase node = effect.cmx
  balance : (ShieldedState.events u.resolved).balance (statePool (historicalPool u.action.pool)) =
    Fees.delta u.view.envelope u.action.pool.typeId
  spend : SiteMeaning u.ordinal u.resolved u.view u.signing action.auth ∧
    m.shielded.meaning (u.job c.prepared)
      ⟨.actionSignature j, .signature effect.rk action.auth.message action.auth.signature⟩
  binding : SiteMeaning u.ordinal u.resolved u.view u.signing u.action.binding ∧
    m.shielded.meaning (u.job c.prepared)
      ⟨.binding, .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩

abbrev ScopeAt {m q child build c w r a trees mmr past recent u}
    (prior : Parent m past recent q.before) (step : Transition m q child build c w r a trees mmr)
    (use : AcceptedUse m c.prepared w.plan r.shielded u) (j : Nat)
    (effect : WireV5.Action.View) (action : Action) (row : PublicInputs) : Prop :=
  ScopedAt prior.branch step use j effect action row

theorem scopedAt {m q child build c w r a trees mmr past recent u j effect}
    (prior : BranchParent m past recent q.before) (step : Transition m q child build c w r a trees mmr)
    (use : AcceptedUse m c.prepared w.plan r.shielded u)
    (body : u.resolved.frame.body = .modern u.view u.roots)
    (hit : u.action.source.body.effects.actions[j]? = some effect) :
    ∃ action row, ScopedAt prior step use j effect action row := by
  obtain ⟨action, row, sig, actionAt, sameEffect, sigAt, sigOwner, publicAt, fields, matrixAt, _⟩ := use.actionAt hit
  let owner := historicalPool u.action.pool
  let pool := statePool owner
  let ev := ShieldedState.events u.resolved
  obtain ⟨b, bundle, balance, anchor, read⟩ := modern_event body use.source.region
  have ord : ev.ordinal = u.ordinal := by
    obtain ⟨_, _, _, _, request, _⟩ := use.original
    exact congrArg Coins.Occurrence.ordinal request
  have atEvent : w.effects.rows[u.ordinal]? = some ev := by
    rw [step.events, List.getElem?_map, use.resolvedAt, Option.map_some]
  have nf := index_sites pool Bundle.nullifiers atEvent bundle (read.1.2 j effect hit)
  have cm := index_sites pool Bundle.commitments atEvent bundle (read.2.2 j effect hit)
  have length : (ShieldedState.nullifiers pool (w.effects.rows.take u.ordinal)).length =
      (ShieldedState.commitments pool (w.effects.rows.take u.ordinal)).length := by
    rw [step.events, ← List.map_take]
    exact action_lengths owner _
  change (ShieldedState.commitments pool w.effects.rows)[
    (ShieldedState.commitments pool (w.effects.rows.take u.ordinal)).length + j]? = _ at cm
  rw [← length, ord] at cm
  rw [ord] at nf
  have keyAt : (ShieldedState.Inventory.keys pool w.effects.rows)[candidateIndex
      owner w.effects.rows u.ordinal j]? = some effect.nullifier := by
    simp only [ShieldedState.Inventory.keys, List.getElem?_map]
    rw [show (ShieldedState.nullifiers pool w.effects.rows)[candidateIndex owner w.effects.rows u.ordinal j]? =
      some (nullifierSite u.ordinal j effect) from nf]
    rfl
  have anchorMem : encodeBase row.anchor ∈ ShieldedState.anchors pool w.effects.rows := by
    apply List.mem_filterMap.mpr
    refine ⟨ev, List.mem_of_getElem? atEvent, ?_⟩
    rw [bundle, Option.bind_some, anchor, anchor_word use.source fields]
    rfl
  obtain ⟨_, known⟩ := ShieldedState.Inventory.check_anchors
    ((ShieldedState.Inventory.check_iff ..).2 step.contextual.inventory) pool _ anchorMem
  obtain ⟨_, cut⟩ := prior.anchor known
  have append : ShieldedState.Trees.prepare q.before.asState w.effects.rows = .ok w.effects.inputs := step.contextual.trees
  have leaves := ProtocolSinsemilla.action_at append (u.action.pool == .ironwood)
    (i := candidateIndex owner w.effects.rows u.ordinal j) (site := commitmentSite u.ordinal j effect)
    (by cases hp : u.action.pool <;> simpa [owner,pool,hp,historicalPool,statePool,candidateIndex,commitmentSite] using cm)
  obtain ⟨node, atLeaf, readLeaf, _⟩ := leaves
  have spend := use.spendSite actionAt
  rw [sameEffect] at spend
  refine ⟨action, row, ⟨hit, actionAt, sameEffect, publicAt, matrixAt, fields, sig, sigAt, sigOwner⟩, nf, cm, cut,
    insertion step prior keyAt, ⟨node, ?_, readLeaf⟩, ?_, spend, use.bindingSite⟩
  · cases hp : u.action.pool <;> simpa [owner,hp] using atLeaf
  · change (ev.bundle pool |>.map Bundle.balance).getD 0 = _
    rw [bundle, Option.map_some, Option.getD_some, balance, use.source.balance]

theorem scopeAt {m q child build c w r a trees mmr past recent u j effect}
    (prior : Parent m past recent q.before) (step : Transition m q child build c w r a trees mmr)
    (use : AcceptedUse m c.prepared w.plan r.shielded u)
    (body : u.resolved.frame.body = .modern u.view u.roots)
    (hit : u.action.source.body.effects.actions[j]? = some effect) :
    ∃ action row, ScopeAt prior step use j effect action row :=
  scopedAt prior.branch step use body hit

/-- Deterministic local checks at these exact receipt calls. Roles and messages
come from the original schedule; this is not knowledge of either signing key. -/
theorem localSites {m q child build c w r auth trees mmr past recent u j effect action row}
    {prior : Parent (ProtocolSinsemilla.meaning m) past recent q.before}
    {step : Transition (ProtocolSinsemilla.meaning m) q child build c w r auth trees mmr}
    {use : AcceptedUse (ProtocolSinsemilla.meaning m) c.prepared w.plan r.shielded u}
    (selected : ScopeAt prior step use j effect action row)
    (inspected : (RedPallas.inspect w.plan r.shielded).result = .ok ()) (other : Statement.Primitives) :
    let spend : RedPallas.Operation :=
      ⟨u.evidenceIndex, u.job c.prepared, some j, effect.rk, action.auth.message, action.auth.signature⟩
    let binding : RedPallas.Operation :=
      ⟨u.evidenceIndex, u.job c.prepared, none, u.evidence.derived, u.action.binding.message, u.action.binding.signature⟩
    ∀ op ∈ [spend, binding], RedPallas.positive op ∈
      (RedPallas.checkJob u.evidenceIndex (u.job c.prepared) u.evidence).observations ∧
        Zcash.Primitives.RedPallas.ProtocolValid (ProtocolSinsemilla.primitives other) op.role
          op.key.toWireBytes op.message.val op.signature := by
  obtain ⟨e, evidence, trace⟩ := RedPallas.checked_at inspected use.jobAt
  have same := Option.some.inj (evidence.symm.trans use.evidenceAt)
  subst e
  have sigAt := use.rows.spendCallAt selected.selection.actionAt
  rw [selected.selection.effect_eq] at sigAt
  have notSapling : (u.job c.prepared).pool ≠ .sapling := by
    cases hp : u.action.pool <;> simp [Occurrence.job, job, MixedShielded.Job.pool, hp]
  intro spend binding op mem
  have hit : op ∈ RedPallas.operations u.evidenceIndex (u.job c.prepared) (u.evidence.receipts.map Receipt.call) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? sigAt, by simp [RedPallas.operation,notSapling,spend]⟩
    · exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? use.rows.bindingCallAt,
        by simp [RedPallas.operation,notSapling,binding]⟩
  exact ⟨by rw [trace.trace]; exact List.mem_map_of_mem hit,
    (ProtocolSinsemilla.operation_protocol other op).mp (op.verify_iff.mpr (trace.valid op hit))⟩

/-- Express the installed owning-pool equation with the selected public
delta at its position, leaving every other transaction's contribution intact. -/
theorem ScopeAt.installed_balance {m q child build c work replies auth trees mmr past recent u j effect action row}
    {prior : BranchParent m past recent q.before} {step : Transition m q child build c work replies auth trees mmr}
    {use : AcceptedUse m c.prepared work.plan replies.shielded u}
    (selected : ScopedAt prior step use j effect action row) :
    let pool := statePool (historicalPool u.action.pool)
    (notePool (historicalPool u.action.pool) child).valueBalance =
      (notePool (historicalPool u.action.pool) q.before).valueBalance -
      (((work.effects.rows.take u.ordinal).map (fun e => e.balance pool)).sum +
        Fees.delta u.view.envelope u.action.pool.typeId +
        ((work.effects.rows.drop (u.ordinal+1)).map (fun e => e.balance pool)).sum) := by
  intro pool
  have found : work.effects.rows[u.ordinal]? = some (ShieldedState.events u.resolved) := by
    rw [step.events, List.getElem?_map, use.resolvedAt, Option.map_some]
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp found
  have split : work.effects.rows.take u.ordinal ++ (ShieldedState.events u.resolved) ::
      work.effects.rows.drop (u.ordinal+1) = work.effects.rows := by
    rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have balance := step.writes.pools.balances pool
  change (notePool (historicalPool u.action.pool) child).valueBalance =
    (notePool (historicalPool u.action.pool) q.before).valueBalance -
      (work.effects.rows.map (fun e => e.balance pool)).sum at balance
  rw [← split, List.map_append, List.map_cons, List.sum_append, List.sum_cons, selected.balance] at balance
  exact balance.trans (by omega)

/-- Resolve the original source at a position of the installed transition.
Only the transition's own shielded coverage is used; local provenance does
not need an additional native comparison run. -/
theorem selectTransition {m q child build c w r auth trees mmr past recent}
    (step : Transition m q child build c w r auth trees mmr)
    (prior : BranchParent m past recent q.before)
    {i : Nat} {tx resolved view roots pool source} {j : Nat} {effect}
    (txAt : c.prepared.block.view.transactions[i]? = some (.v7 tx))
    (atResolved : c.prepared.proposal.rows[i]? = some resolved)
    (body : resolved.frame.body = .modern view roots)
    (component : view.shielded.protocol pool = some source)
    (atEffect : source.body.effects.actions[j]? = some effect) :
    ∃ u, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = resolved ∧ u.view = view ∧ u.roots = roots ∧
      u.action.pool = pool ∧ u.action.source = source ∧
    ∃ use : AcceptedUse m c.prepared w.plan r.shielded u,
    ∃ action row, ScopedAt prior step use j effect action row := by
  obtain ⟨u,ord,txEq,refEq,viewEq,rootsEq,owner,ownerEq,use⟩ :=
    ofCoverage step.shielded txAt atResolved body component
  have actualBody : u.resolved.frame.body = .modern u.view u.roots := by rwa [refEq,viewEq,rootsEq]
  obtain ⟨action,row,selected⟩ := scopedAt prior step use actualBody (by rw [ownerEq]; exact atEffect)
  exact ⟨u,ord,txEq,refEq,viewEq,rootsEq,owner,ownerEq,use,action,row,selected⟩

/-- Select the original transaction and typed pool component from one actual
installation. In particular the premise for a row is not a stand-alone DTO. -/
theorem select {m q child past recent} (installed : ProtocolSinsemilla.Installed m q child)
    (prior : Parent (ProtocolSinsemilla.meaning m) past recent q.before) :
    ∃ build c w r auth trees mmr,
      ∃ step : Transition (ProtocolSinsemilla.meaning m) q child build c w r auth trees mmr,
      (RedPallas.inspect w.plan r.shielded).result = .ok () ∧
      ∀ (i : Nat) tx resolved view roots pool source (j : Nat) effect,
        c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        c.prepared.proposal.rows[i]? = some resolved → resolved.frame.body = .modern view roots →
        view.shielded.protocol pool = some source → source.body.effects.actions[j]? = some effect →
        ∃ u, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = resolved ∧ u.view = view ∧ u.roots = roots ∧
          u.action.pool = pool ∧ u.action.source = source ∧
        ∃ use : AcceptedUse (ProtocolSinsemilla.meaning m) c.prepared w.plan r.shielded u,
        ∃ action row, ScopeAt prior step use j effect action row := by
  obtain ⟨build,c,w,r,auth,trees,mmr,step,_,inspected,_⟩ := installed
  refine ⟨build,c,w,r,auth,trees,mmr,step,inspected,?_⟩
  exact fun _ _ _ _ _ _ _ _ _ => selectTransition step prior.branch

end Zcash.Experimental.NU8.Acceptance.Lifecycle
