module

public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Balance
public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (SourceProofLength)
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Transaction.Digest.V7 (Joined Result Computed CoinsMatch ContextBytes shieldedSite)
open Zcash.Primitives.Blake2b256

/-- The selected source payload and its bounded original owner. This is
independent of either an accepted receipt or a successful proof check. -/
structure PlanSource (v : Joined) (b : ActionPlan) : Prop where
  envelope : v.shielded.envelope = v.envelope
  region : v.shielded.protocol b.pool = some b.source
  owner : b.source.owner.Original v.envelope b.pool.typeId
  wire : Protocol.BodySpec b.pool b.source.owner.effectCursor b.source.owner.authCursor b.source.body
  layout : (Bundle.protocol b).Layout
  cap : b.source.body.effects.actions.length < 2 ^ 16
  envelopeWire : ∃ c n, Zcash.Transaction.V7.Envelope.ViewWireSpec c v.envelope n

private theorem required_of_member {v s bs b}
    (inv : Inventory (required v) (messages s) bs) (mem : Bundle.protocol b ∈ bs) :
    Required.protocol b.pool b.source ∈ required v := by
  rw [← inv.owners]
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

private theorem planSource_of_inventory {profile request out i x r v roots s bs b}
    (bound : Authorization.Bound profile request out i x r v roots s)
    (inv : Inventory (required v) (messages s) bs)
    (counts : ∀ t ∈ required v, t.Counts) (mem : Bundle.protocol b ∈ bs) : PlanSource v b := by
  have present := required_of_member inv mem
  have region : v.shielded.protocol b.pool = some b.source := by
    cases pool : b.pool <;> simpa [required, pool, Projection.protocol] using present
  have whole := bound.computation.ready.original
  rw [bound.view] at whole
  have piece := whole.shielded.protocol b.pool
  rw [region, SelectionSpec] at piece
  obtain ⟨n, wire, _⟩ := whole.envelope
  exact ⟨whole.shieldedEnvelope, region, whole.shieldedEnvelope ▸ piece.1, piece.2,
    inv.layout _ mem, counts _ present, ⟨_, n, wire⟩⟩

theorem planSource_of_planned {profile request plan i x r v roots s bs b}
    (planned : Planned profile request plan i x r v roots s bs)
    (mem : Bundle.protocol b ∈ bs) : PlanSource v b :=
  planSource_of_inventory planned.bound planned.inventory planned.counts mem

theorem PlanSource.count {v b} (src : PlanSource v b) : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16 := by
  have len := congrArg List.length src.layout.1
  simp only [List.length_map] at len
  rw [len]
  exact ⟨src.wire.2.1.1, src.cap⟩

theorem PlanSource.proofSpan {v b} (src : PlanSource v b) :
    b.source.owner.authCursor.position ≤ b.source.body.auth.proof.start ∧
      b.source.body.auth.proof.stop ≤ b.source.owner.authCursor.limit := by
  obtain ⟨_, _, _, anchor, ⟨_, _, pref, payload⟩, _, _⟩ := src.wire.2.2.1
  rw [payload.2.1, payload.2.2]
  exact ⟨Nat.le_trans anchor.1.advances.position_le pref.consumes.advances.position_le, by
    rw [← anchor.1.limit_eq, ← pref.consumes.limit_eq]
    exact payload.1.2.2⟩

/-- Extracting the opaque proof uses its complete source-specified length. -/
theorem PlanSource.proofLength {v b} (src : PlanSource v b) :
    SourceProofLength b.actions.length (proofBytes b).size := by
  obtain ⟨_, _, _, anchor, ⟨_, _, pref, payload⟩, _, _⟩ := src.wire.2.2.1
  have valid := bytesSpec_span_valid payload
  rw [pref.consumes.bytes_eq, anchor.1.bytes_eq] at valid
  have len := congrArg List.length src.layout.1
  simp only [List.length_map] at len
  change (proofBytes b).size = Protocol.proofSize b.actions.length
  rw [proofBytes, Span.extract_size valid, len]
  exact src.wire.2.2.2

theorem PlanSource.balance {v b} (src : PlanSource v b) :
    b.source.owner.balance = Fees.delta v.envelope b.pool.typeId := by
  have delta := src.owner.2.2.2.2
  simp only [Owner.balance, Owner.physical, Fees.delta, Zcash.Transaction.V7.Envelope.Join.deltaValue]
  rw [delta]
  cases b.source.owner.delta <;> rfl

theorem PlanSource.signed {v b} (src : PlanSource v b) : SignedBalance b.source.owner.balance := by
  rw [src.balance]
  obtain ⟨c, _, wire⟩ := src.envelopeWire
  cases hit : Zcash.Transaction.V7.Envelope.lookup v.envelope.deltas b.pool.typeId with
  | none =>
    rw [Fees.delta, v.envelope.join_delta_absent _ hit]
    unfold SignedBalance
    decide
  | some loc =>
    obtain ⟨i, delta⟩ := loc
    have read := (wire.delta_lookup_source hit).1
    change SignedBalance ((v.envelope.join b.pool.typeId).deltaValue)
    rw [Zcash.Transaction.V7.Envelope.View.join, hit]
    change SignedBalance delta.item.body
    rw [read]
    exact signedI64Value_in_range c.bytes delta.valueSpan.start

/-- Build the common proof-system input with the parent-selected revision,
never a revision or flags inferred from a worker's verdict. -/
def inputFor (ctx : Policy.Context) (b : ActionPlan) (inputs : List PublicInputs) : Input :=
  ⟨ctx.orchardCircuit, inputs, proofBytes b⟩

/-- The existing represented Action source remains a consumer, retaining its
separate ephemeral decoding and binding-key fold premises. -/
theorem PlanSource.actionSource {v b group adapter inputs anchor flags}
    (src : PlanSource v b) (rep : ActionRepresentation group adapter b inputs anchor flags)
    (flagsAt : b.source.body.effects.flags = some flags) (shape : Protocol.FlagsShape b.pool flags) :
    ActionSource group adapter b inputs anchor flags := by
  obtain ⟨effects, sites, binding⟩ := src.layout
  have length := congrArg List.length effects
  simp only [List.length_map] at length
  have owner := src.owner
  rw [← owner.2.1] at owner
  exact ⟨rep, owner, effects, sites, binding, length.trans src.wire.cardinality.1.symm,
    src.count, flagsAt, shape, by rw [length]; exact src.wire.cardinality.2⟩

theorem supported_of_actionSource {group adapter b inputs anchor flags ctx v}
    (src : PlanSource v b) (represented : ActionSource group adapter b inputs anchor flags) :
    Supported (inputFor ctx b (b.actions.map inputs)) := by
  refine ⟨rfl, by simpa [inputFor] using represented.count, ?_, ?_⟩
  · simpa [inputFor] using src.proofLength
  · intro input member
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    have cross := (represented.sourceInputs a ha).2.2.2.2.2.2.2.2.2
    simp [PublicInputs.CircuitDomain, cross]

/-- Read the checked native aggregate's own matrix rather than rebuild an
observer matrix. Its association check is independent of the accepted bits. -/
structure CheckedRows (b : ActionPlan) (e : Acceptance.MixedShielded.Evidence) where
  flags : UInt8
  rows : List (List Hash32)
  flagsAt : b.source.body.effects.flags = some flags
  shape : Protocol.FlagsShape b.pool flags
  valid : actionRowsValid b flags b.actions rows = true
  calls : e.receipts.map Receipt.call = b.callsWith rows e.derived

def checkedRows {b : ActionPlan} {e : Acceptance.MixedShielded.Evidence}
    (checked : checkAction e.derived b e.receipts = true) : CheckedRows b e := by
  cases hr : actionReceiptRows e.receipts with
  | none => simp [checkAction, hr] at checked
  | some rows =>
    cases hf : b.source.body.effects.flags with
    | none => simp [checkAction, hr, hf] at checked
    | some flags =>
      simp [checkAction, hr, hf] at checked
      have matrix := congrArg actionCallRows checked.2
      rw [actionCallRows_map, hr] at matrix
      simp only [ActionPlan.calls, ActionPlan.callsWith, actionCallRows, Option.some.injEq] at matrix
      have calls := checked.2
      unfold ActionPlan.calls at calls
      rw [← matrix] at calls
      exact ⟨flags, rows, hf, checked.1.1, checked.1.2, calls⟩

def CheckedRows.matrix {b e} (c : CheckedRows b e) : Matrix b c.flags b.actions c.rows :=
  decodeRows b c.flags b.actions c.rows c.valid

def CheckedRows.input {b e} (c : CheckedRows b e) (ctx : Policy.Context) : Input :=
  inputFor ctx b c.matrix.inputs

theorem CheckedRows.supported {b e v ctx} (c : CheckedRows b e) (src : PlanSource v b) :
    Supported (c.input ctx) := by
  have length := c.matrix.source.length_eq
  refine ⟨rfl, ?_, ?_, c.matrix.domain⟩
  · change 0 < c.matrix.inputs.length ∧ c.matrix.inputs.length < 2 ^ 16
    rw [← length]; exact src.count
  · change SourceProofLength c.matrix.inputs.length (proofBytes b).size
    rw [← length]; exact src.proofLength

/-- The legacy represented source route, when supplied, has exactly the same
inputs as the decoded matrix at every original Action index. -/
theorem CheckedRows.matchesActionSource {b e ctx group inputs anchor} (c : CheckedRows b e)
    (source : ActionSource group (actionAdapterFromRows c.rows e.derived) b inputs anchor c.flags) :
    c.input ctx = inputFor ctx b (b.actions.map inputs) := by
  apply congrArg (inputFor ctx b)
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hit : b.actions[i]? with
  | none =>
    have length := c.matrix.source.length_eq
    rw [List.getElem?_eq_none (by rw [← length]; exact List.getElem?_eq_none_iff.mp hit)]
    rfl
  | some a =>
    obtain ⟨input, atInput, _, atRow, _⟩ := c.matrix.atAction hit
    have represented := source.row (a, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
    have same : input = inputs a := input_eq_of_encoded (by
      simpa [actionAdapterFromRows, atRow] using represented)
    rw [atInput, same]
    rfl

theorem CheckedRows.aggregateAt {b e ctx} (c : CheckedRows b e) :
    (e.receipts.map Receipt.call)[0]? = some ⟨.aggregateProof,
      .proof (encodedRows (c.input ctx).actions) (c.input ctx).proof⟩ := by
  have encoded := c.matrix.encoded
  change encodedRows (c.input ctx).actions = c.rows at encoded
  rw [encoded, c.calls]
  rfl

theorem CheckedRows.spendCallAt {b e} (c : CheckedRows b e)
    {j : Nat} {a : Action} (hit : b.actions[j]? = some a) :
    (e.receipts.map Receipt.call)[j + 1]? =
      some ⟨.actionSignature j, .signature a.effect.rk a.auth.message a.auth.signature⟩ := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  rw [c.calls]
  simp only [ActionPlan.callsWith, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using within)]
  simp [List.getElem?_map, List.getElem?_zipIdx, hit]

theorem CheckedRows.bindingCallAt {b e} (c : CheckedRows b e) :
    (e.receipts.map Receipt.call)[b.actions.length + 1]? =
      some ⟨.binding, .signature e.derived b.binding.message b.binding.signature⟩ := by
  rw [c.calls]
  simp only [ActionPlan.callsWith, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- The physical proof-system input index is also the wire Action index. -/
theorem CheckedRows.actionAt {b e v ctx} (c : CheckedRows b e) (src : PlanSource v b)
    {j : Nat} {effect : Zcash.Pools.Orchard.WireV5.Action.View}
    (hit : b.source.body.effects.actions[j]? = some effect) :
    ∃ action input record, b.actions[j]? = some action ∧ action.effect = effect ∧
      b.source.body.auth.actionSigs[j]? = some record ∧
      action.auth.site = ⟨b.source.owner, .action j effect.span b.source.body.auth.proof, record⟩ ∧
      (c.input ctx).actions[j]? = some input ∧ RowSource b c.flags action input ∧
      c.rows[j]? = some (input.instanceValues.map encodeBase) ∧ input.instanceValues.length = 10 := by
  have effects := src.layout.1
  rw [← effects, List.getElem?_map] at hit
  cases selected : b.actions[j]? with
  | none => simp [selected] at hit
  | some action =>
    simp only [selected, Option.map_some, Option.some.injEq] at hit
    have wireAt : b.source.body.effects.actions[j]? = some effect := by
      rw [← effects, List.getElem?_map, selected, Option.map_some, hit]
    obtain ⟨sig, _, _, _, _, _, _, _, sigAt, _⟩ := src.wire.action wireAt
    have siteAt := congrArg (fun sites : List UseSite => sites[j]?) src.layout.2.1
    obtain ⟨input, atInput, row, atRow, arity⟩ := c.matrix.atAction selected
    refine ⟨action, input, sig, rfl, hit, sigAt, ?_, atInput, row, atRow, arity⟩
    have same : (b.source.body.effects.actions.zip b.source.body.auth.actionSigs)[j]? = some (effect, sig) := by
      obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp wireAt
      obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp sigAt
      exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp⟩
    simpa [List.getElem?_map, selected, actionSites, List.getElem?_zipIdx, same] using siteAt

private def rowJobs : Acceptance.MixedShielded.Row → List Acceptance.MixedShielded.Job
  | .old r => r.pools.map (Acceptance.MixedShielded.Job.old r)
  | .modern jobs => jobs.map Acceptance.MixedShielded.Job.modern

private theorem mixedJobAt {rows : List Acceptance.MixedShielded.Row} {i k jobs j}
    (atRow : rows[i]? = some (.modern jobs)) (atJob : jobs[k]? = some j) :
    (rows.flatMap rowJobs)[((rows.take i).flatMap rowJobs).length + k]? = some (.modern j) := by
  induction rows generalizing i with
  | nil => simp at atRow
  | cons first rows ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
      subst first
      obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp atJob
      simpa [rowJobs, List.getElem?_append_left, bound] using read
    | succ i =>
      have tail := ih (i := i) (by simpa using atRow)
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega)]
      simpa using tail

private theorem meaningAt {meaning jobs es}
    (verified : Acceptance.MixedShielded.Verified meaning jobs es)
    {i : Nat} {j : Acceptance.MixedShielded.Job} {e : Acceptance.MixedShielded.Evidence}
    (atJob : jobs[i]? = some j) (atEvidence : es[i]? = some e) :
    ∀ receipt ∈ e.receipts, meaning j receipt.call := by
  induction verified generalizing i with
  | nil => simp at atJob
  | cons _ truth _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atJob atEvidence
      cases atJob; cases atEvidence
      exact truth
    | succ i => exact ih (by simpa using atJob) (by simpa using atEvidence)

/-- The native per-site V7 message interprets the same whole resolved vector
as authorization; this is intentionally not an Action circuit input. -/
def SiteMeaning (i : Nat) (r : Coins.Resolved) (v : Joined) (s : Computed) (u : SignedSite) : Prop :=
  CoinsMatch v i (Coins.signingCoins r) ∧ (shieldedSite u.site).info = ByteArray.mk #[0] ∧
  ∃ bytes, ContextBytes v (Coins.signingCoins r) (shieldedSite u.site) bytes ∧
    u.message = Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
      (Zcash.Transaction.Digest.V7.Meaning.preimage Model.hash s.result.txid
        (Coins.signingCoins r) ⟨shieldedSite u.site, bytes⟩)

structure Occurrence where
  ordinal : Nat
  tx : Zcash.Transaction.V7.Envelope.View
  resolved : Coins.Resolved
  view : Joined
  roots : Result
  signing : Computed
  action : ActionPlan
  bundleIndex : Nat
  evidenceIndex : Nat
  evidence : Acceptance.MixedShielded.Evidence

def Occurrence.job (u : Occurrence) (p : Policy.Prepared) : Acceptance.MixedShielded.Job :=
  .modern (Authorization.Shielded.job p.request.parent.economics.cut u.signing (.protocol u.action))

/-- The selected original block/transaction, physical pool and transcript
positions remain part of the certificate, even when two inputs compare equal. -/
structure AcceptedUse (m : Acceptance.Meaning) (p : Policy.Prepared) (plan : Acceptance.MixedShielded.Plan)
    (es : List Acceptance.MixedShielded.Evidence) (u : Occurrence) : Prop where
  original : ∃ blockRow, p.block.rows[u.ordinal]? = some blockRow ∧ blockRow.ordinal = u.ordinal ∧
    blockRow.source = (Block.Wire.Tx.v7 u.tx).source ∧
    u.resolved.frame.request = ⟨u.ordinal, blockRow.source, .all⟩ ∧
    u.resolved.frame.txid = blockRow.txid ∧
    Coins.Original p.request.parameters (Block.Resolver.occurrence blockRow) u.resolved.frame ∧
    Coins.Aligned u.resolved.frame.inputs u.resolved.spent
  wireAt : p.block.view.transactions[u.ordinal]? = some (.v7 u.tx)
  resolvedAt : p.proposal.rows[u.ordinal]? = some u.resolved
  bounded : u.view.envelope = { u.tx with cursor := (Block.Wire.Tx.v7 u.tx).source }
  signing : ∃ x, Authorization.Bound p.flight.context.profile p.request p.proposal u.ordinal x
    u.resolved u.view u.roots u.signing
  planned : ∃ bs, Inventory (required u.view) (messages u.signing) bs ∧
    bs[u.bundleIndex]? = some (.protocol u.action) ∧
    plan.rows[u.ordinal]? = some (.modern (bs.map (job p.request.parent.economics.cut u.signing)))
  source : PlanSource u.view u.action
  jobAt : (Acceptance.MixedShielded.jobs plan)[u.evidenceIndex]? = some (u.job p)
  evidenceAt : es[u.evidenceIndex]? = some u.evidence
  checked : checkAction u.evidence.derived u.action u.evidence.receipts = true
  accepted : ∀ receipt ∈ u.evidence.receipts, receipt.accepted = true
  native : ∀ receipt ∈ u.evidence.receipts, m.shielded.meaning (u.job p) receipt.call
  fold : (u.job p).BindingFold m.group u.evidence
  ephemerals : (u.job p).EphemeralMeaning
  sites : ∀ site ∈ (Bundle.protocol u.action).signed, SiteMeaning u.ordinal u.resolved u.view u.signing site

def AcceptedUse.rows {m p plan es u} (use : AcceptedUse m p plan es u) : CheckedRows u.action u.evidence :=
  checkedRows use.checked

def AcceptedUse.input {m p plan es u} (use : AcceptedUse m p plan es u) : Input :=
  use.rows.input p.flight.context

theorem AcceptedUse.supported {m p plan es u} (use : AcceptedUse m p plan es u) : Supported use.input :=
  use.rows.supported use.source

theorem AcceptedUse.proof_eq {m p plan es u} (use : AcceptedUse m p plan es u) :
    use.input.proof = u.action.source.body.auth.proof.extract u.tx.cursor.bytes := by
  change u.action.source.body.auth.proof.extract u.action.source.owner.envelope.cursor.bytes = _
  rw [use.source.owner.2.1, use.bounded]
  rfl

theorem AcceptedUse.aggregateAt {m p plan es u} (use : AcceptedUse m p plan es u) :
    (u.evidence.receipts.map Receipt.call)[0]? = some ⟨.aggregateProof,
      .proof (encodedRows use.input.actions) use.input.proof⟩ :=
  use.rows.aggregateAt

theorem AcceptedUse.actionAt {m p plan es u} (use : AcceptedUse m p plan es u)
    {j : Nat} {effect : Zcash.Pools.Orchard.WireV5.Action.View}
    (hit : u.action.source.body.effects.actions[j]? = some effect) :
    ∃ action input record, u.action.actions[j]? = some action ∧ action.effect = effect ∧
      u.action.source.body.auth.actionSigs[j]? = some record ∧
      action.auth.site = ⟨u.action.source.owner, .action j effect.span u.action.source.body.auth.proof, record⟩ ∧
      use.input.actions[j]? = some input ∧ RowSource u.action use.rows.flags action input ∧
      use.rows.rows[j]? = some (input.instanceValues.map encodeBase) ∧ input.instanceValues.length = 10 :=
  use.rows.actionAt use.source hit

theorem AcceptedUse.callMeaning {m p plan es u} (use : AcceptedUse m p plan es u) {call}
    (hit : call ∈ u.evidence.receipts.map Receipt.call) : m.shielded.meaning (u.job p) call := by
  obtain ⟨receipt, mem, rfl⟩ := List.mem_map.mp hit
  exact use.native receipt mem

theorem AcceptedUse.nativeAggregate {m p plan es u} (use : AcceptedUse m p plan es u) :
    m.shielded.meaning (u.job p) ⟨.aggregateProof, .proof (encodedRows use.input.actions) use.input.proof⟩ :=
  use.callMeaning (List.mem_of_getElem? use.aggregateAt)

theorem AcceptedUse.spendSite {m p plan es u} (use : AcceptedUse m p plan es u)
    {j : Nat} {a : Action} (hit : u.action.actions[j]? = some a) :
    SiteMeaning u.ordinal u.resolved u.view u.signing a.auth ∧
    m.shielded.meaning (u.job p) ⟨.actionSignature j, .signature a.effect.rk a.auth.message a.auth.signature⟩ := by
  constructor
  · exact use.sites _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_of_getElem? hit, rfl⟩))
  · exact use.callMeaning (List.mem_of_getElem? (use.rows.spendCallAt hit))

theorem AcceptedUse.bindingSite {m p plan es u} (use : AcceptedUse m p plan es u) :
    SiteMeaning u.ordinal u.resolved u.view u.signing u.action.binding ∧
    m.shielded.meaning (u.job p) ⟨.binding,
      .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ := by
  constructor
  · exact use.sites _ (List.mem_append_right _ List.mem_cons_self)
  · exact use.callMeaning (List.mem_of_getElem? use.rows.bindingCallAt)

private theorem dispatch_bound {cut i r tx v roots s out}
    (body : r.frame.body = .modern v roots)
    (success : Acceptance.MixedShielded.row cut i (.v7 tx) r (some s) = .ok out) :
    v.envelope = {tx with cursor := (Block.Wire.Tx.v7 tx).source} := by
  simp only [Acceptance.MixedShielded.row, body] at success
  split at success
  · contradiction
  · split at success
    · contradiction
    · rename_i h
      exact Decidable.not_not.mp (not_or.mp (not_or.mp h).2).1

private theorem schedule_counts {cut s jobs} (ok : schedule cut (some s) = .ok jobs) :
    ∀ t ∈ required s.view, t.Counts := by
  apply Decidable.byContradiction
  intro no
  by_cases allowed : CoinbaseAllowed s.view <;> simp [schedule, no, allowed] at ok

/-- Select any present original V7 Orchard or Ironwood bundle. The receipt is
read at the exact flattened job index, not searched for by proof bytes or
matrix equality. Nothing about SNARK extraction follows from this theorem. -/
theorem ofCoverage {m p plan es i tx r v roots pool source}
    (coverage : Acceptance.Coverage m p plan es)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.protocol pool = some source) :
    ∃ u, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = r ∧ u.view = v ∧ u.roots = roots ∧
      u.action.pool = pool ∧ u.action.source = source ∧ AcceptedUse m p plan es u := by
  obtain ⟨x, s, bs, bound, inv, scheduled⟩ := coverage.modern i tx r v roots hit resolved body
  obtain ⟨br, r', sig, row, atBlock, atResolved, atSig, atRow, ord, span, request, identity, original,
    aligned, dispatch⟩ := coverage.original i _ hit
  rw [resolved] at atResolved; cases atResolved
  rw [bound.signed] at atSig; cases atSig
  have bounded := dispatch_bound body dispatch
  obtain ⟨_, _, executed⟩ := Acceptance.MixedShielded.dispatch_modern body dispatch
  have counts := schedule_counts executed
  rw [bound.view] at counts
  have poolPresent : Required.protocol pool source ∈ required v := by
    cases pool <;> simp_all [required, Projection.protocol]
  rw [← inv.owners] at poolPresent
  obtain ⟨b, member, same⟩ := List.mem_map.mp poolPresent
  cases b with
  | sapling b => contradiction
  | protocol b =>
    simp only [Bundle.required, Required.protocol.injEq] at same
    obtain ⟨poolEq, sourceEq⟩ := same
    obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp member
    have atScheduled : ((bs.map (job p.request.parent.economics.cut s))[k]?) =
        some (job p.request.parent.economics.cut s (.protocol b)) := by simp [List.getElem?_map, slot]
    let index := ((plan.rows.take i).flatMap rowJobs).length + k
    have atJob : (Acceptance.MixedShielded.jobs plan)[index]? =
        some (.modern (job p.request.parent.economics.cut s (.protocol b))) :=
      mixedJobAt scheduled atScheduled
    obtain ⟨e, evidenceAt, checked, accepted⟩ := coverage.ordered.at atJob
    let u : Occurrence := ⟨i, tx, r, v, roots, s, b, k, index, e⟩
    refine ⟨u, rfl, rfl, rfl, rfl, rfl, poolEq, sourceEq, ?_⟩
    refine ⟨⟨br, atBlock, ord, span, by rw [span]; exact request, identity, original, aligned⟩,
      hit, resolved, bounded, ⟨x, bound⟩, ⟨bs, inv, slot, scheduled⟩, planSource_of_inventory bound inv counts member,
      atJob, evidenceAt, checked, accepted, meaningAt coverage.verified atJob evidenceAt,
      coverage.folds _ _ _ atJob evidenceAt, ?_, ?_⟩
    · exact coverage.encoding _ _ _ atJob evidenceAt checked (List.all_eq_true.mpr accepted)
    · intro site mem
      have all : site ∈ bs.flatMap Bundle.signed := List.mem_flatMap.mpr ⟨_, member, mem⟩
      obtain ⟨j, atSite⟩ := List.mem_iff_getElem?.mp all
      exact Acceptance.MixedShielded.modern_message_at bound inv atSite

theorem AcceptedUse.actionSource {m p plan es u inputs anchor} (use : AcceptedUse m p plan es u)
    (representation : ActionRepresentation m.group (actionAdapterFromRows use.rows.rows u.evidence.derived)
      u.action inputs anchor use.rows.flags) :
    ActionSource m.group (actionAdapterFromRows use.rows.rows u.evidence.derived)
      u.action inputs anchor use.rows.flags :=
  use.source.actionSource representation use.rows.flagsAt use.rows.shape

/-- Fill the existing Action-proof extraction field from the same ordered
success branch as the accepted occurrence. Signature extraction is retained. -/
def AcceptedUse.actionExtraction {m p plan es u inputs anchor primitives sem ws Transcript}
    {t : Transcript} (use : AcceptedUse m p plan es u)
    (represented : ActionSource m.group (actionAdapterFromRows use.rows.rows u.evidence.derived)
      u.action inputs anchor use.rows.flags)
    (ordered : OrderedActions (ActionRelation m.group primitives .postNu63) use.input.actions ws)
    (conditions : BindingConditions m.group primitives sem u.action
      (bindingKey m.group u.action use.input.actions) ws t) :
    ActionExtraction m.group primitives sem u.action inputs Transcript t := by
  have same : use.input.actions = u.action.actions.map inputs :=
    congrArg Input.actions (use.rows.matchesActionSource (ctx := p.flight.context) represented)
  exact actionExtractionOfOrdered (same ▸ ordered) (same ▸ conditions)

/-- Reuse the same source delta and selected formal witnesses. Converting
the native binding signature meaning to the mathematical predicate at the
actual fold remains separate from the formal proof check. -/
theorem AcceptedUse.hiddenBalance {m p plan es u} (use : AcceptedUse m p plan es u)
    {primitives sem ws Transcript} {t : Transcript}
    (ordered : OrderedActions (ActionRelation m.group primitives .postNu63) use.input.actions ws)
    (laws : GroupLaws m.group)
    (bindingMeaning : m.shielded.meaning (u.job p) ⟨.binding,
      .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
      sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
        u.action.binding.message u.action.binding.signature)
    (conditions : BindingConditions m.group primitives sem u.action
      (bindingKey m.group u.action use.input.actions) ws t) :
    Fees.delta u.view.envelope u.action.pool.typeId = totalNet ws := by
  rw [← use.source.balance]
  exact hiddenBalanceOfOrdered ordered use.supported.count.2 laws use.source.signed
    (bindingMeaning use.bindingSite.2) conditions

end Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
