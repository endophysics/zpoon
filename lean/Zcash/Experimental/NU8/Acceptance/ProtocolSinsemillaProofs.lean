module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
public import Zcash.Experimental.NU8.Acceptance.RedPallas
public import Zcash.Chain.Historical.SinsemillaProtocol
public import Zcash.Primitives.Pallas.GroupHash.Bases

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Types Zcash.Primitives Zcash.Primitives.Pallas Zcash.Pools.Orchard
open Zcash.Validation.Historical

/-- The selected acceptance profile keeps the caller's unrelated meanings,
and fixes tree compression, point arithmetic and per-role RedPallas. -/
def meaning (m : Meaning) : Meaning := RedPallas.meaning {m with sinsemilla := Sinsemilla.tree}

/-- Select the protocol realization at the Orchard statement interface as
well. This is not a Poseidon or aggregate proof realization. -/
def primitives (other : Statement.Primitives) : Statement.Primitives :=
  GroupHash.specialize (Sinsemilla.specialize other)

theorem tree_meaning (m : Meaning) : Sinsemilla.TreeMeaning GroupHash.hash (meaning m).sinsemilla :=
  Sinsemilla.protocol.compression

theorem initial_root (m : Meaning) : NoteTreeValidation.InitialRootAgreement (meaning m).sinsemilla :=
  Sinsemilla.initialRoot

theorem protocol_bases (other : Statement.Primitives) : (primitives other).ProtocolBases Pallas.group :=
  GroupHash.protocolBases _

/-- Original level and children are interpreted by the GroupHash-derived Q
and indexed S. `some none` still means a successful exchange at bottom. -/
theorem exchange_protocol (observe : ActionObserver Id) (request : NoteTreeStaged.Request) :
    let c := request.call
    ∃ output,
      (Sinsemilla.derivedPoint GroupHash.hash Zcash.Pools.Orchard.NoteTree.domain
        (Zcash.Pools.Orchard.NoteTree.packedBits c.level c.left c.right) (by decide)).map
        (Option.map Statement.Point.extract) = some output ∧
      action (m := Id) observe request = .ok [⟨request, output⟩] :=
  by rw [action_id]; exact Zcash.Chain.Historical.Sinsemilla.protocolExchange.2 request

/-- Only external calls carry a provider premise. In particular neither an
Action-compression provider nor an externally asserted fold is present. -/
structure Providers (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ c plan r, b.collect c plan = .ok r → RedPallas.Residual m b.build plan r
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling

private theorem residual_tree {m build plan r} (h : RedPallas.Residual m build plan r) :
    RedPallas.Residual {m with sinsemilla := Sinsemilla.tree} build plan r :=
  ⟨h.transparent,h.shielded,h.recovery⟩

theorem Providers.localTree {m q b} (p : Providers m q b) (observe : ActionObserver Id := fun _ _ => ()) :
    RedPallas.Providers {m with sinsemilla := Sinsemilla.tree} q (withLocalTree b observe) := by
  obtain ⟨send,header,build,collect,sapling,_,_,_⟩ := preserved b observe
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [send]; exact p.hashes
  · rw [header]; exact p.header
  · rw [build,collect]; exact fun c plan r ok => residual_tree (p.observations c plan r ok)
  · rw [sapling]; exact p.sapling
  · change NoteTreeStaged.Truthful Sinsemilla.tree (action observe)
    rw [action_id]; exact ConcreteSinsemilla.truthful

abbrev Installed (m : Meaning) (q : Scope) (s : State) :=
  RedPallas.Installed {m with sinsemilla := Sinsemilla.tree} q s

theorem validate_installed {m : Meaning} {q : Scope} {header r build out}
    (prior : Fidelity (meaning m) q.before)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w →
      RedPallas.Residual m build w.plan r)
    (ok : validate m.sha m.pedersen build q header r = .ok out) : Installed m q out.after :=
  RedPallas.validate_installed prior honest (fun c w prepared opened => residual_tree (obs c w prepared opened)) ok

theorem validateM_installed {m q b out} (prior : Fidelity (meaning m) q.before)
    (providers : Providers m q b) {observeAction : ActionObserver Id}
    {observeRedPallas : List RedPallas.Observation → Id Unit}
    (ok : validateM b q observeAction observeRedPallas = .ok out) : Installed m q out.after :=
  RedPallas.validateM_installed prior (providers.localTree observeAction) ok

theorem Providers.faithful {m q b} (p : Providers m q b) : Faithful (meaning m) q (backend b) :=
  (p.localTree).faithful

/-- The source-indexed leaf stream, the installed tree triple (including
empty appends), and the MMR producer are consequences of this same step. -/
theorem installed_trees {m q s} (h : Installed m q s) :
    ∃ build c w r a trees mmr, Transition (meaning m) q s build c w r a trees mmr ∧
      ShieldedState.Trees.prepare q.before.asState (c.prepared.proposal.rows.map ShieldedState.events) =
        .ok w.effects.inputs ∧
      TreeLeafSource c.prepared w.effects.inputs ∧
      (∀ (i : Nat) row, c.prepared.proposal.rows[i]? = some row →
        w.effects.rows[i]? = some (ShieldedState.events row) ∧
          ShieldedState.EventReadback row (ShieldedState.events row)) := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,_⟩ := h
  refine ⟨build,c,w,r,a,trees,mmr,step,?_,?_,?_⟩
  · rw [← step.events]; exact step.contextual.trees
  · unfold TreeLeafSource
    rw [← step.events]
    exact ⟨step.contextual.sapling,step.contextual.orchardLeaves,step.contextual.ironwood⟩
  · rw [step.events]; exact fun _ _ => ShieldedState.events_index _

/-- Distinguish occurrences even if the same canonical bytes recur, and bind
their append positions to the retained count of the owning pool. -/
theorem action_at {s : Zcash.Validation.Historical.State} {rows inputs}
    (prepared : ShieldedState.Trees.prepare s rows = .ok inputs) (ironwood : Bool)
    {i : Nat} {site : ShieldedState.Site}
    (atSite : (ShieldedState.commitments (if ironwood then .ironwood else .orchard) rows)[i]? = some site) :
    let pool : ShieldedState.Pool := if ironwood then .ironwood else .orchard
    let leaves := if ironwood then inputs.ironwood.leaves else inputs.orchard.leaves
    ∃ node, leaves[i]? = some node ∧ Statement.encodeBase node = site.field.value ∧
      (ShieldedState.Trees.positioned s pool rows)[i]? = some (site, (pool.parent s).current.leafCount + i) := by
  let pool : ShieldedState.Pool := if ironwood then .ironwood else .orchard
  have pos := ShieldedState.Trees.positioned_of_at s pool rows i site atSite
  have h := ShieldedState.Trees.prepare_sources prepared
  have encoded : (if ironwood then inputs.ironwood.leaves else inputs.orchard.leaves).map
      Statement.encodeBase = (ShieldedState.commitments pool rows).map (·.field.value) := by
    cases ironwood
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨node,leaf,value⟩ := ShieldedState.Trees.decoded_site_at _ encoded atSite
  exact ⟨node,leaf,value,pos⟩

/-- The existing preparation bounds cover the actual local Action schedule.
Sapling here is ideal; this is neither native liveness nor an OS deadline. -/
theorem prepared_run {m : Meaning} (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64) {s rows inputs trees}
    (prepared : ShieldedState.Trees.prepare s rows = .ok inputs)
    (built : ShieldedState.Trees.construct m.pedersen Sinsemilla.tree inputs = .ok trees) :
    ShieldedState.Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
      ConcreteSinsemilla.exchange sc mc inputs = .ok trees := by
  rw [show ConcreteSinsemilla.exchange = NoteTreeStaged.idealExchange Sinsemilla.tree from
    funext ConcreteSinsemilla.exchange_eq]
  exact ShieldedState.Trees.run_ideal_construct _ _ _ _ jobS jobM prepared built

/-- No role/base agreement comes from the caller. -/
theorem operation_protocol (other : Statement.Primitives) (op : RedPallas.Operation) :
    op.verify = true ↔ Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
      op.key.toWireBytes op.message.val op.signature :=
  op.protocol_iff (GroupHash.fixedBaseAgreement _)

/-- The *value* base is subtracted in the installed binding key. The
verification of that key uses the distinct *randomness* base. -/
theorem fold_protocol (other : Statement.Primitives) {raws : List Hash32} {balance : Int} {derived : Hash32}
    (fold : MixedShielded.ActionFold Pallas.group raws balance derived) :
    ∃ points : List Statement.Point, MixedShielded.ActionCommitments raws points ∧
      (Pallas.bindingKey points balance).representation = derived ∧
      toSW (Pallas.bindingKey points balance) = (points.map toSW).sum -
        balance • toSW ((primitives other).groupHash "z.cash:Orchard-cv" "v") := by
  obtain ⟨points,decoded,key⟩ := fold
  exact ⟨points,decoded,by rw [Pallas.bindingKey_eq]; exact key,GroupHash.bindingKey_spec _ _ _⟩

/-- Read the actual positive invocation at its exact list index. Neither the
role nor the key, message or signature can be supplied out of band. -/
theorem executed_at_protocol (other : Statement.Primitives) {n j e x} (ran : RedPallas.Executed n j e x)
    {k : Nat} {op : RedPallas.Operation} (selected : (RedPallas.operations n j x.calls)[k]? = some op) :
    (RedPallas.checkJob n j e).observations[k]? = some ⟨op,true,true⟩ ∧
      Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
        op.key.toWireBytes op.message.val op.signature :=
  let ⟨atOp,valid⟩ := ran.at selected
  ⟨atOp,(operation_protocol other op).mp (op.verify_iff.mpr valid)⟩

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
