module

public import Zcash.Chain.Historical.Lifecycle.Action
public import Zcash.Chain.Historical.Lifecycle.Path
public import Zcash.Chain.Historical.Lifecycle.Structural

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical ShieldedHistory ShieldedEvents
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.NoteTree (Node capacity depth uncommitted)
open ActionAuthorization UtxoProvenance

variable {h : Branch.Interpreters} {parent : Branch.Path} {pool : Pool} {k : Nat} {anchor : Hash32}
  {m : Model} {call : Call} {w : AuxiliaryInputs} {assign : Assignment}

/-- The creating block is a retained, observed edge of the spender's parent,
not a free historical transaction or an occurrence on a compatible fork. -/
structure Creator (pool : Pool) where
  blockIndex : Nat
  edge : Branch.Edge
  site : Site edge pool

def cutScope (h : Branch.Interpreters) (parent : Branch.Path) (pool : Pool) (k : Nat) : Witness.Scope h.sinsemilla :=
  ⟨parent.state.profile, pool, (Branch.occurrences parent).take k⟩

/-- Physical owner and canonical witness of a leaf in a given parent cut.
Accepted-edge provenance is supplied separately by the owning history. -/
structure Located (h : Branch.Interpreters) (parent : Branch.Path) (pool : Pool) (k : Nat)
    (w : AuxiliaryInputs) (c : Creator pool) : Prop where
  beforeCut : c.blockIndex < k
  owned : parent.records.reverse[c.blockIndex]? = some c.edge
  located : (events pool ((Branch.occurrences parent).take k))[w.path.position.toNat]? = some c.site.event
  commitment : c.site.action.commitment = encodeBase w.cmOld.extract
  tracked : ∃ t, Witness.track (cutScope h parent pool k) w.path.position.toNat = some t ∧
    t.witness.event = c.site.event ∧ t.witness.path.leaf = w.cmOld.extract

structure Earlier (h : Branch.Interpreters) (parent : Branch.Path) (pool : Pool) (k : Nat)
    (w : AuxiliaryInputs) (c : Creator pool) : Prop where
  beforeCut : c.blockIndex < k
  owned : parent.records.reverse[c.blockIndex]? = some c.edge
  observed : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen c.edge
  prior : ∃ xs, MixedExecutionHistory h.sha h.blake xs c.edge.before
  located : (events pool ((Branch.occurrences parent).take k))[w.path.position.toNat]? = some c.site.event
  commitment : c.site.action.commitment = encodeBase w.cmOld.extract
  tracked : ∃ t, Witness.track (cutScope h parent pool k) w.path.position.toNat = some t ∧
    t.witness.event = c.site.event ∧ t.witness.path.leaf = w.cmOld.extract

/-- Only the historical source queried by this path is in scope. -/
def OriginFailure (h : Branch.Interpreters) (p : Primitives) (parent : Branch.Path) (pool : Pool)
    (k : Nat) (w : AuxiliaryInputs) : Prop :=
  w.oldCommitment p = none ∨
    ∃ leaves : List Node, leaves.map encodeBase = commitments pool ((Branch.occurrences parent).take k) ∧
      ((w.cmOld.extract = uncommitted ∧ leaves.length ≤ w.path.position.toNat) ∨
        PathFailure h.sinsemilla p leaves w.path w.cmOld.extract)

private theorem retained {edge : Branch.Edge} (history : Branch.Certified h parent)
    (member : edge ∈ parent.records) :
    Branch.Observed h.sha h.blake h.sinsemilla h.pedersen edge ∧
    ∃ xs, MixedExecutionHistory h.sha h.blake xs edge.before := by
  induction history with
  | genesis _ => contradiction
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨observed, _, prior.mixed⟩
    · exact ih earlier

private theorem from_leaf {leaves : List Node}
    (encoded : leaves.map encodeBase = commitments pool ((Branch.occurrences parent).take k))
    (bound : leaves.length ≤ capacity depth) (atLeaf : leaves[w.path.position.toNat]? = some w.cmOld.extract) :
    ∃ c, Located h parent pool k w c := by
  let scope := cutScope h parent pool k
  have length : leaves.length = (events scope.pool scope.blocks).length := by
    simpa [commitments, scope, cutScope] using congrArg List.length encoded
  obtain ⟨t, issued⟩ := Witness.track_complete (scope := scope) (i := w.path.position.toNat) encoded
    ⟨length ▸ (List.getElem?_eq_some_iff.mp atLeaf).1, length ▸ bound⟩
  have canonical := (Witness.track_iff.mp issued).2.2
  obtain ⟨hit, same⟩ := canonical.origin
  have strict : hit.blockIndex < k := by
    have lt := hit.upper
    simp only [Witness.Scope.cut, scope, cutScope, List.length_take] at lt
    omega
  have prior : (Branch.occurrences parent)[hit.blockIndex]? = some hit.occurrence := by
    rw [← List.getElem?_take_of_lt (l := Branch.occurrences parent) strict]
    exact hit.atBlock
  rw [Branch.occurrences, List.getElem?_map] at prior
  obtain ⟨edge, selected, eq⟩ := Option.map_eq_some_iff.mp prior
  obtain ⟨owner, height, tx, bundle, atTx, present, atAction⟩ := hit.coordinates
  rw [← eq] at atTx height
  let s : Site edge pool := ⟨hit.event.transactionIndex, hit.event.actionIndex, tx, bundle, hit.event.action,
    atTx, present, atAction⟩
  have eventEq : hit.event = s.event := by
    have eh : hit.event.height = edge.before.height + 1 := height
    have ep : hit.event.pool = pool := owner
    simp only [Site.event, s, ← ep, ← eh]
  have original := canonical.1
  rw [← same, eventEq] at original
  have cmx := congrArg (fun ys => ys[w.path.position.toNat]?) encoded
  simp only [commitments, List.getElem?_map, atLeaf, Option.map_some] at cmx
  change (events pool ((Branch.occurrences parent).take k))[w.path.position.toNat]? = some s.event at original
  rw [original, Option.map_some, Option.some.injEq] at cmx
  have event : t.witness.event = s.event := same.symm.trans eventEq
  have leaf := canonical.2.1
  rw [event, ← cmx] at leaf
  have point : t.witness.path.leaf = w.cmOld.extract := by
    have eq := congrArg decodeBase leaf
    simpa only [decodeBase_encodeBase, Option.some.injEq] using eq
  exact ⟨⟨hit.blockIndex, edge, s⟩, strict, selected, original, cmx.symm, t, issued, event, point⟩

/-- Resolve an extracted path against the fixed tree of its owning cut,
independently of the mode used to authorize the creating edge. -/
theorem locate_or_failure {p : Primitives} {g : GroupOps} {revision} {inputs : PublicInputs}
    (tree : ∃ leaves : List Node,
      leaves.map encodeBase = commitments pool ((Branch.occurrences parent).take k) ∧
      leaves.length ≤ capacity depth ∧
      encodeBase (Zcash.Pools.Orchard.NoteTree.interval
        (Zcash.Pools.Orchard.NoteTree.referenceMerge h.sinsemilla) uncommitted depth leaves) = anchor)
    (decoded : decodeBase anchor = some inputs.anchor) (compatible : CompressionAgreement h.sinsemilla p)
    (relation : ActionRelation g p revision inputs w) (positive : w.oldValue ≠ 0) :
    (∃ c, Located h parent pool k w c) ∨ OriginFailure h p parent pool k w := by
  obtain ⟨leaves, encoded, bound, root⟩ := tree
  rw [← root, decodeBase_encodeBase, Option.some.injEq] at decoded
  have valid := relation.path_of_nonzero positive
  rw [← decoded] at valid
  rcases relation.oldNoteCommitmentIntegrity with _ | escaped
  · rcases path_origin compatible bound valid with found | failure
    · exact .inl (from_leaf encoded bound found)
    · exact .inr (.inr ⟨leaves, encoded, failure⟩)
  · exact .inr (.inl escaped)

/-- The native-history corollary adds the creating edge's original native
observation to the physical location. -/
theorem origin_or_failure {p : Primitives} {g : GroupOps} {revision} {inputs : PublicInputs}
    (history : Branch.Certified h parent) (cut : ParentCut h parent pool anchor k)
    (decoded : decodeBase anchor = some inputs.anchor) (compatible : CompressionAgreement h.sinsemilla p)
    (relation : ActionRelation g p revision inputs w) (positive : w.oldValue ≠ 0) :
    (∃ c, Earlier h parent pool k w c) ∨ OriginFailure h p parent pool k w := by
  rcases locate_or_failure cut.tree decoded compatible relation positive with ⟨c, located⟩ | failure
  · have member := List.mem_reverse.mp (List.mem_of_getElem? located.owned)
    obtain ⟨observed, context⟩ := retained history member
    exact .inl ⟨c, located.beforeCut, located.owned, observed, context, located.located,
      located.commitment, located.tracked⟩
  · exact .inr failure

/-- Creator verification is obtained only *after* identifying its block and
ordinals. In particular the later spender's revision is never reused. -/
theorem Earlier.authorize {c : Creator pool} (creation : Earlier h parent pool k w c)
    {native} (meaning : Meanings h m c.site native) : ∃ checked, Authorized h m c.site checked := by
  obtain ⟨_, history⟩ := creation.prior
  exact Lifecycle.authorize history creation.observed meaning

/-- A historical trusted-prefix use must independently supply the intended
ordered creator relations. This lower-level result does not assume an extractor
for the insecure circuit. The supported extraction route is `matchCreator`. -/
theorem Earlier.opening {c : Creator pool} (creation : Earlier h parent pool k w c)
    {revision inputs} (spender : ActionRelation m.group m.primitives revision inputs w)
    (creator : Authorized h m c.site call)
    (order : OrderedActions (ActionRelation m.group m.primitives call.source.revision)
      (call.plan.actions.map ActionUse.inputs) (c.site.rows assign)) :
    ∃ aux, (c.site.rows assign)[c.site.index]? = some aux ∧
      ActionRelation m.group m.primitives call.source.revision call.use.inputs aux ∧
      ((created call.use.inputs aux = old w ∧ w.oldCommitment m.primitives = some w.cmOld ∧
        decodeBase c.site.action.nullifier = some w.rhoOld) ∨ OpeningFailure m.primitives call.use.inputs aux w) := by
  obtain ⟨aux, atRow, rel⟩ := ordered_action_at order creator.selected
  have cmx := creator.commitment
  rw [creation.commitment, decodeBase_encodeBase, Option.some.injEq] at cmx
  refine ⟨aux, atRow, rel, ?_⟩
  rcases opening_or_failure rel spender cmx.symm with ⟨same, defined, rho⟩ | failure
  · exact .inl ⟨same, defined, by rw [rho]; exact creator.key⟩
  · exact .inr failure

end Zcash.Chain.Historical.Lifecycle
