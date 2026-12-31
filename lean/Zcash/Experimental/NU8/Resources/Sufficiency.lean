module

public import Zcash.Experimental.NU8.Resources.Resolution

@[expose] public section

namespace Zcash.Experimental.NU8.Resources
open Zcash.Encoding.Fields Zcash.Primitives Zcash.Validation.Historical Zcash.Chain.Historical
open Zcash.Commitments Acceptance Acceptance.AuthorizationProgress ShieldedState

/-- Semantic projections only. In particular no limits, padding operation,
successful decode, primitive answers, or backend result occur in this relation. -/
structure Projections (sha : Sha256.Interpretation) (job : Nat) (p : Block.Plan) (b : Block.Result) : Prop where
  view : b.view = p.view
  rows : b.rows = p.items.zipIdx.map (Block.project sha Blake2b256.Model.hash job)
  fingerprint : b.fingerprint = MixedBlockProjection.fingerprintValue
    (sha (BlockProjection.originalBlockBytes p.view))
  header : b.headerId = MixedBlockProjection.headerIdentity sha
    (BlockProjection.originalHeaderBytes p.view.header)
  transactionTree : TransactionMerkle.TreeSpec sha (b.rows.map Block.Row.txid) b.transactionTree
  authorizationTree : AuthorizationMerkle.TreeSpec Blake2b256.Model.hash
    (b.rows.map Block.Row.authorization) b.authorizationRoot

private theorem whole_bytes {raw : ByteArray} {v : Block.Wire.View}
    (wire : Block.Wire.ViewWireSpec ⟨raw,0,raw.size⟩ v ⟨raw,raw.size,raw.size⟩) :
    (BlockProjection.originalBlockBytes v).size = raw.size ∧
    (BlockProjection.originalHeaderBytes v.header).size ≤ raw.size := by
  obtain ⟨_,header,_⟩ := wire.2.2.2
  constructor
  · simp [BlockProjection.originalBlockBytes,wire.1,wire.2.1,wire.2.2.1]
  · simp only [BlockProjection.originalHeaderBytes,header.cursor_eq,Span.extract,ByteArray.size_extract]
    omega

/-- Independently prescribed original-wire, state and policy relations.
Message storage is derived separately; no fixed arena, measured trace or
successful execution is a premise. -/
structure Domain (m : Meaning) (s : Acceptance.State) (g : Nat) (raw : Branch.Input)
    (i : SourceHistory.Input) : Prop where
  within : Deployment.Within s.profile (s.height + 1)
  window : s.headers.size = Deployment.required s.profile.consensus (s.height + 1)
  history : s.history = some i.parent
  time : raw.receivedAt < 2 ^ 64
  frame : Capacity.Frame (s.deployment s.profile.consensus.nu8Stop) ⟨raw.raw,0,raw.raw.size⟩ i.flight
  commitment : Block.HeaderMatch Blake2b256.Model.hash i.flight.context.block i.block i.checked
  header : Header.Admissible m.equihash (scope s g raw) i.block i.header
  unchanged : s.sprout.valueBalance = i.proposal.economics.after.physical.sprout
  projections : Projections m.sha g i.flight.plan i.block
  resolution : ResolutionCost.SourceResolution (scope s g raw) i.flight i.block i.proposal
  coinbase : RecoveryCoinbase ((i.retained s).view (scope s g raw))
  paid : Economics.Payouts (resolutionSchedule (scope s g raw)).required i.proposal.rows
  effects : EffectsAdmission s ((i.retained s).view (scope s g raw)) i.fresh
  cache : ∀ trees, SourceHistory.Extension m s ((i.retained s).view (scope s g raw)) trees →
    History.CanonicalRequirements s i.block (i.proposal.rows.map events)
      (roots ((i.fill trees i.parent).after s).pools)

theorem Domain.selected {m s g raw i} (d : Domain m s g raw i) :
    let q := (scope s g raw).input
    Capacity.Budget.Extends ⟨q.countBudget,q.budget⟩ (Capacity.select q.cursor) := by
  have bytes := d.frame.policy.bytes
  change raw.raw.size - 0 ≤ 2000000 at bytes
  change (raw.raw.size - 0) / 10 ≤ 2000000 ∧ raw.raw.size - 0 ≤ 2000000
  omega

private theorem project_source (sha : Sha256.Interpretation) (job : Nat) (item : Block.Item) (n : Nat) :
    (Block.project sha Blake2b256.Model.hash job (item,n)).source = (itemTransaction item).source := by
  cases item with
  | old p => cases p <;> rfl
  | v7 => rfl

theorem Domain.facts {m s g raw i} (d : Domain m s g raw i) : SourceHistory.Facts m s g raw i := by
  obtain ⟨frame,inventory,each⟩ := Capacity.Frame.prepare (q := (scope s g raw).input) d.frame
    d.selected
  have extent : ∀ r ∈ i.block.rows, r.source.remaining ≤ (scope s g raw).input.budget := by
    intro r mem
    rw [d.projections.rows] at mem
    obtain ⟨⟨item,n⟩, atIdx, rfl⟩ := List.mem_map.mp mem
    have atItem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atIdx)
    have atTx : itemTransaction item ∈ i.flight.plan.view.transactions :=
      inventory ▸ List.mem_map.mpr ⟨item, atItem, rfl⟩
    rw [project_source]
    exact Nat.le_trans (d.frame.source_extent atTx) d.selected.2
  have count : i.flight.plan.items.length = i.flight.plan.view.transactions.length := by
    rw [←inventory,List.length_map]
  have rows : i.block.rows.length = i.flight.plan.view.transactions.length := by
    rw [d.projections.rows,List.length_map,List.length_zipIdx,count]
  have positive : i.flight.plan.view.transactions.length ≠ 0 :=
    fun empty => d.frame.policy.nonempty (List.length_eq_zero_iff.mp empty)
  have bytes := d.frame.policy.bytes
  change raw.raw.size - 0 ≤ 2000000 at bytes
  have small : raw.raw.size ≤ Sha256.Batch.maxInputBytes := by unfold Sha256.Batch.maxInputBytes; omega
  obtain ⟨full,header⟩ := whole_bytes d.frame.policy.wire
  refine ⟨d.within,d.window,d.history,d.time,frame,d.commitment,d.header,d.unchanged,?_,
    d.resolution.complete extent _,d.coinbase,d.paid,d.effects,d.cache⟩
  exact ⟨d.projections.view,inventory,count ▸ frame.count,d.projections.rows,
    d.projections.fingerprint,d.projections.header,Nat.le_trans (Nat.le_of_eq full) small,
    Nat.le_trans header small,fun item mem => (each item mem).1,fun item mem => (each item mem).2,
    d.projections.transactionTree,d.projections.authorizationTree,by
      intro empty; rw [empty,List.length_nil] at rows; exact positive rows.symm,
    by rw [AuthorizationMerkle.paddedLength,List.length_map,rows]; exact frame.padding⟩

/-- No executable success or observed cost is a hypothesis. The same source
prescription and answers work for every realizing backend. This eliminates
block framing, payload, root-message, SHA, padding, resolver read and signing
guards. Deployment, history, clock, and provider capabilities remain
explicit at their actual owners. This is not a bound on provider latency. -/
theorem sufficient {m s g raw i build} (d : Domain m s g raw i)
    (source : SourceReplies.Source m (scope s g raw) (i.retained s) build)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible (scope s g raw) i.block) :
    ∃ trees mmr plan answers, SourceHistory.Canonical m s g raw i trees mmr ∧
      ∀ b : Backend Id, b.build = build →
        Realizes m (scope s g raw) (i.fill trees mmr) plan answers b →
        ScopedProgress m (scope s g raw) (i.fill trees mmr) b answers := by
  obtain ⟨trees,mmr,plan,r,canonical,admission⟩ :=
    d.facts.admitted source config active generation prior initialS initialM
  refine ⟨trees,mmr,plan,r,canonical,?_⟩
  intro b eq available
  subst build
  exact scoped_complete admission prior initialS initialM eligible available

end Zcash.Experimental.NU8.Resources
