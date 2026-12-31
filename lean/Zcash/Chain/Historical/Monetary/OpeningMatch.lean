module

public import Zcash.Chain.Historical.Monetary.OpeningOrigin

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open UtxoProvenance
open Zcash.Pools.Sapling.Statement (SpendInputs SpendWitness OutputWitness)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs)

/-- Identifies the exact original creation witness in its creator's block
family by pool, original block, and allocated position, not by commitment
alone. -/
inductive CreationAuthority {e : Branch.Edge} {p : Primitives} {hash}
    (family : BlockOpenings e Pallas.group p hash) (n : Note) : InitialWitness → Prop where
  | sapling {ordinal index : Nat} {tx : Transaction} {ws : SaplingAuthorization.Witnesses}
      {output : OutputWitness} {inputs : SpendInputs} {canonical : SpendWitness} :
      e.result.commitments.projection.block.transactions[ordinal]? = some tx →
      tx.saplingCommitments[index]? = some n.commitment →
      family.sapling.selected ordinal = some ws →
      ws.outputs[index]? = some output →
      n.occurrence = ⟨.sapling, e.result.commitments.projection.block.hash,
        ShieldedPool.sapling.leafCount e.before +
          ((e.result.commitments.projection.block.transactions.take ordinal).flatMap (PoolOutputKeys .sapling)).length + index⟩ →
      n.value = output.value.toNat →
      CreationAuthority family n (.sapling output inputs canonical)
  | action {pool : ActionAuthorization.Pool} {ordinal index : Nat} {tx : Transaction}
      {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
      {src : ActionAuthorization.Occurrence} {plan : ActionAuthorization.Plan}
      {ws : List AuxiliaryInputs} {use : ActionAuthorization.ActionUse} {w : AuxiliaryInputs}
      {nk : Zcash.Pools.Orchard.Statement.BaseField} {cm : Zcash.Pools.Orchard.Statement.Point} :
      e.result.commitments.projection.block.transactions[ordinal]? = some tx →
      pool.projected tx = some bundle →
      bundle.actions[index]? = some action →
      action.commitment = n.commitment →
      family.actions.selected pool ordinal = some (src, plan, ws) →
      plan.actions[index]? = some use →
      ws[index]? = some w →
      n.occurrence = ⟨actionPool pool, e.result.commitments.projection.block.hash,
        (actionPool pool).leafCount e.before +
          ((e.result.commitments.projection.block.transactions.take ordinal).flatMap (PoolOutputKeys (actionPool pool))).length +
          index⟩ →
      n.value = w.newValue.toNat →
      CreationAuthority family n (.action (Lifecycle.created use.inputs w) nk cm)

/-- The retained creator and the registered authority need not use the same
raw Output witness. They must describe the same normalized note opening
and full commitment. -/
structure SaplingAuthorityMatches (selected registered : OutputWitness) : Prop where
  opening : SaplingOpening.outputOpening selected = SaplingOpening.outputOpening registered
  point : SaplingOpening.outputCommitment selected = SaplingOpening.outputCommitment registered

theorem SaplingAuthorityMatches.ofAgrees {a b : OutputWitness} {w : SpendWitness}
    (selected : SaplingOpening.Agrees a w) (registered : SaplingOpening.Agrees b w) :
    SaplingAuthorityMatches a b :=
  ⟨selected.opening.trans registered.opening.symm, selected.point.trans registered.point.symm⟩

/-- An alternate representative of the same opening can be matched to the
same registered authority without changing the registered witness. -/
theorem SaplingAuthorityMatches.trans {a b c : OutputWitness}
    (ab : SaplingAuthorityMatches a b) (bc : SaplingAuthorityMatches b c) :
    SaplingAuthorityMatches a c :=
  ⟨ab.opening.trans bc.opening, ab.point.trans bc.point⟩

theorem SaplingAuthorityMatches.agrees {a b : OutputWitness} {w : SpendWitness}
    (same : SaplingAuthorityMatches a b) (agrees : SaplingOpening.Agrees a w) :
    SaplingOpening.Agrees b w :=
  ⟨same.opening.symm.trans agrees.opening, same.point.symm.trans agrees.point⟩

theorem SaplingAuthorityMatches.value {a b : OutputWitness} (same : SaplingAuthorityMatches a b) :
    a.value.toNat = b.value.toNat :=
  congrArg (fun o : SaplingOpening.Normalized => o.message.value.toNat) same.opening

/-- Selected openings indexed by their original block index. Missing indices
include the pre-cut history; these slots cannot be filled with new witnesses. -/
abbrev OpeningLookup (p : Primitives) (hash : Blake2b256.Interpretation) :=
  Nat → Option ((e : Branch.Edge) × BlockOpenings e Pallas.group p hash)

def OpeningLookup.push {p hash} (prior : OpeningLookup p hash) (index : Nat)
    {e : Branch.Edge} (family : BlockOpenings e Pallas.group p hash) : OpeningLookup p hash :=
  fun i => if i = index then some ⟨e, family⟩ else prior i

/-- Resolve the registered authority to the exact selected creator row.
Sapling may use a different raw Output representative, but not a different
normalized opening or full point. For an Action, the normalized opening is
the selected row's `created`; it is paired with the authority's point and key. -/
inductive SelectedCreation {p hash} (lookup : OpeningLookup p hash) (n : Note) :
    InitialWitness → Prop where
  | sapling {idx creator family output registered oi canonical} :
      lookup idx = some ⟨creator, family⟩ →
      CreationAuthority family n (.sapling output oi canonical) →
      SaplingAuthorityMatches output registered →
      SelectedCreation lookup n (.sapling registered oi canonical)
  | action {idx creator family opening nk cm} :
      lookup idx = some ⟨creator, family⟩ →
      CreationAuthority family n (.action opening nk cm) →
      opening.commit p = some cm →
      SelectedCreation lookup n (.action opening nk cm)

theorem SelectedCreation.saplingLookup {p hash} {lookup : OpeningLookup p hash}
    {n registered oi canonical} (found : SelectedCreation lookup n (.sapling registered oi canonical)) :
    ∃ idx creator family output, lookup idx = some ⟨creator, family⟩ ∧
      CreationAuthority family n (.sapling output oi canonical) ∧ SaplingAuthorityMatches output registered := by
  cases found with
  | sapling hit row matched => exact ⟨_, _, _, _, hit, row, matched⟩

theorem SelectedCreation.actionLookup {p hash} {lookup : OpeningLookup p hash}
    {n opening nk cm} (found : SelectedCreation lookup n (.action opening nk cm)) :
    ∃ idx creator family, lookup idx = some ⟨creator, family⟩ ∧
      CreationAuthority family n (.action opening nk cm) ∧ opening.commit p = some cm := by
  cases found with
  | action hit row point => exact ⟨_, _, _, hit, row, point⟩

/-- Keep the source Spend and its registered key together with the opening
obligation at the selected creator. The initial-opening-only route requires
an actual initial inventory member with provenance in the cut itself. -/
structure SelectedConsumption {e : Branch.Edge} {p hash}
    (lookup : OpeningLookup p hash) (base : Branch.Path) (initial : List Note)
    (family : BlockOpenings e Pallas.group p hash) (parent : Branch.Path)
    (authority : Occurrence → InitialWitness) (s : Spend) (n : Note) : Prop where
  source : SourceOpenedConsumption family parent authority s n
  creation : (n ∈ initial ∧ CreationAt (Branch.occurrences base) n) ∨
    SelectedCreation lookup n (authority n.occurrence)

theorem SelectedConsumption.opened {e : Branch.Edge} {p hash} {lookup : OpeningLookup p hash}
    {base initial} {family : BlockOpenings e Pallas.group p hash} {parent authority s n}
    (linked : SelectedConsumption lookup base initial family parent authority s n) :
    OpenedConsumption (fun id => (authority id).key p) s n :=
  linked.source.opened

theorem SelectedConsumption.creator {e : Branch.Edge} {p hash} {lookup : OpeningLookup p hash}
    {base initial} {family : BlockOpenings e Pallas.group p hash} {parent authority s n}
    (linked : SelectedConsumption lookup base initial family parent authority s n)
    (postCut : (n.occurrence.pool.commitments (Branch.occurrences base)).length ≤ n.occurrence.position) :
    SelectedCreation lookup n (authority n.occurrence) :=
  linked.creation.resolve_left fun preCut => (Nat.not_lt_of_ge postCut) preCut.2.position_lt

-- A registered Sapling opening (including its spend relation and key) is
-- insufficient once the creator is past the cut and no selected row matches
-- the registered opening and full point.
example {e : Branch.Edge} {p hash} {lookup : OpeningLookup p hash}
    {base initial} {family : BlockOpenings e Pallas.group p hash} {parent authority s n}
    {registered oi canonical}
    (source : SourceOpenedConsumption family parent authority s n)
    (owner : authority n.occurrence = .sapling registered oi canonical)
    (postCut : (n.occurrence.pool.commitments (Branch.occurrences base)).length ≤ n.occurrence.position)
    (different : ∀ idx creator f output, lookup idx = some ⟨creator, f⟩ →
      CreationAuthority f n (.sapling output oi canonical) → ¬ SaplingAuthorityMatches output registered) :
    OpenedConsumption (fun id => (authority id).key p) s n ∧
      ¬ SelectedConsumption lookup base initial family parent authority s n := by
  refine ⟨source.opened, fun linked => ?_⟩
  have found := linked.creator postCut
  rw [owner] at found
  obtain ⟨idx, creator, f, output, hit, row, matched⟩ := found.saplingLookup
  exact different idx creator f output hit row matched

/-- Construct the conditioned Sapling consumption from the earlier *selected*
creator and the actual spender. Apply the two opening exclusions to that
exact creator witness, then transport its agreement to the registered
authority. The caller does not supply the matched value or same-nullifier
condition. -/
theorem SourceOpenedConsumption.saplingOfCreator {e earlier : Branch.Edge} {p : Primitives} {sha hash}
    {family : BlockOpenings e Pallas.group p hash} {parent : Branch.Path} {authority : Occurrence → InitialWitness}
    {row : Spend} {i oi : SpendInputs} {w old : SpendWitness} {o registeredOutput : OutputWitness}
    {k : Nat} {anchor : Hash32} {site : SaplingOutputCoordinate} {ws : SaplingAuthorization.Witnesses}
    (parent_eq : parent.state = e.before)
    (registered : (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor)
    (decoded : Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor)
    (origin : SaplingOutputAt sha hash ((Branch.occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site)
    (selected : SaplingSpendSource family.sapling row i w)
    (older : SaplingFamily earlier) (before : Branch.occurrence earlier = site.block)
    (chosen : older.selected site.ordinal = some ws) (atOpening : ws.outputs[site.index]? = some o)
    (rowOrigin : row.origin = some ⟨.sapling, site.block.block.hash, w.path.position.toNat⟩)
    (owner : authority ⟨.sapling, site.block.block.hash, w.path.position.toNat⟩ = .sapling registeredOutput oi old)
    (certified : InitialOpening p ⟨⟨.sapling, site.block.block.hash, w.path.position.toNat⟩, site.cmu, o.value.toNat⟩
      (.sapling registeredOutput oi old))
    (same : SaplingAuthorityMatches o registeredOutput)
    (unambiguous : ¬ SaplingOpening.ExtractionAmbiguity o w)
    (binding : ¬ SaplingOpening.BindingFailure o w) (key : SaplingNullifier.KeyConsistent w old) :
    SourceOpenedConsumption family parent authority row
      ⟨⟨.sapling, site.block.block.hash, w.path.position.toNat⟩, site.cmu, o.value.toNat⟩ := by
  have atTx : earlier.result.commitments.projection.block.transactions[site.ordinal]? = some site.tx := by
    change (Branch.occurrence earlier).block.transactions[site.ordinal]? = some site.tx
    simpa only [before] using origin.atTx
  have present : semanticHasSaplingBundle site.tx = true := by
    have output := origin.atOutput
    cases h : site.tx.saplingCommitments with
    | nil => simp [h] at output
    | cons => simp [semanticHasSaplingBundle, h]
  have opened := older.valid atTx
  simp only [chosen, present] at opened
  obtain ⟨_, _, _, _, _, _, _, _, _, relation, _, _, _⟩ := selected.selected
  have agrees := (SaplingMatch.creator opened before rfl rfl origin atOpening relation unambiguous binding).1
  exact .sapling parent_eq (.ofOutput o.value.toNat registered decoded origin) selected rowOrigin rfl owner certified
    (same.agrees agrees) key

/-- The placed Action creator can be native or local independently of the
spender. The caller excludes the scoped opening failure, not the desired
matched-amount equality. -/
theorem SourceOpenedConsumption.actionOfCreator {e : Branch.Edge} {p : Primitives} {sha hash}
    {family : BlockOpenings e Pallas.group p hash} {parent : Branch.Path} {authority : Occurrence → InitialWitness}
    {row : Spend} {note : Note} {pool} {r : Zcash.Pools.Orchard.Historical.CircuitRevision}
    {i : Zcash.Pools.Orchard.Statement.PublicInputs} {w : AuxiliaryInputs}
    {h : Branch.Interpreters} {k} {creator : Lifecycle.Creator pool} {source plan ws}
    {o : AuxiliaryInputs} {nk cm}
    (parent_eq : parent.state = e.before) (atAnchor : ActionCreatorAtAnchor parent pool i note)
    (selected : ActionSpendSource family.actions pool row r i w)
    (location : Lifecycle.Located h parent pool k w creator)
    (opened : ActionOpened Pallas.group p h.blake creator.edge pool creator.site.txIndex creator.site.tx
      creator.site.bundle source plan ws)
    (projection : MixedBlockProjection.Source sha h.blake ⟨creator.edge.source.raw, 0, creator.edge.source.raw.size⟩
      creator.edge.result.commitments.projection)
    (atOpening : ws[creator.site.index]? = some o)
    (same : note.occurrence = ⟨actionPool pool, creator.edge.result.commitments.projection.block.hash, w.path.position.toNat⟩)
    (rowOrigin : row.origin = some note.occurrence)
    (owner : ∀ use, plan.actions[creator.site.index]? = some use →
      authority note.occurrence = .action (Lifecycle.created use.inputs o) nk cm)
    (certified : ∀ use, plan.actions[creator.site.index]? = some use →
      InitialOpening p note (.action (Lifecycle.created use.inputs o) nk cm))
    (binding : ∀ use, plan.actions[creator.site.index]? = some use → ¬ Lifecycle.OpeningFailure p use.inputs o w)
    (key : w.nk = nk) : SourceOpenedConsumption family parent authority row note := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, relation, _, _, _⟩ := selected.selected
  obtain ⟨use, atUse, related, defined, _⟩ := ActionMatch.creator opened projection rfl location relation atOpening binding
  exact .action parent_eq atAnchor selected (congrArg Occurrence.pool same) rowOrigin
    (congrArg Occurrence.position same).symm (owner use atUse) (certified use atUse) related.symm
    (by simp [defined]) key

end Zcash.Chain.Historical.Monetary
