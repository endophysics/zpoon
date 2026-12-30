module

public import Zcash.Chain.Historical.Monetary.OpeningSource

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open UtxoProvenance
open Zcash.Pools.Sapling.Statement (SpendInputs SpendWitness)
open Zcash.Primitives.Pedersen.Protocol (tree)
open CheckedHistory (AcceptedOccurrence)

/-- The selected Sapling row supplies the path and its decoded anchor. The
route supplies the actual eligible cut, commitment tree and original
ancestry, but no assertion of a creator or its value. -/
theorem SaplingSpendSource.origin {e : Branch.Edge} {sha hash} {family : SaplingFamily e}
    {s : Spend} {i : SpendInputs} {w : SpendWitness} (selected : SaplingSpendSource family s i w)
    {parent : Branch.Path} {k : Nat} {cut : State}
    (_registered : (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? =
      some cut.sapling.current.root)
    (decoded : Zcash.Pools.Sapling.Statement.decodeBase cut.sapling.current.root = some i.anchor)
    (treeAt : SaplingTreeAt tree ((Branch.occurrences parent).take k) cut)
    (originalAt : ∀ {index : Nat} {block : AcceptedOccurrence}, ((Branch.occurrences parent).take k)[index]? = some block →
      ∃ projection, projection.block = block.block ∧
        MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection)
    (positive : w.value ≠ 0) (binding : ¬ SaplingPathCollision ((Branch.occurrences parent).take k) w) :
    ∃ site, SaplingOutputAt sha hash ((Branch.occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site := by
  obtain ⟨_, _, _, _, _, _, _, _, _, meaning, _, _, _⟩ := selected.selected
  exact (saplingOriginOrCollision treeAt decoded originalAt meaning positive).resolve_right binding

/-- The canonical note label uses the earlier block's original identity and
the authenticated position, rather than a key deduplication by `cmu`. -/
theorem saplingCreationAt {sha hash blocks position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site) (value : Nat) :
    CreationAt blocks ⟨⟨.sapling, site.block.block.hash, position⟩, site.cmu, value⟩ := by
  obtain ⟨bound, atBlock⟩ := List.getElem?_eq_some_iff.mp origin.atBlock
  let early := blocks.take site.blockIndex
  let late := blocks.drop (site.blockIndex + 1)
  let offset := ((site.block.block.transactions.take site.ordinal).flatMap Transaction.saplingCommitments).length + site.index
  refine ⟨early, site.block, late, offset, ?_, rfl, ?_, ?_⟩
  · change blocks = blocks.take site.blockIndex ++ site.block :: blocks.drop (site.blockIndex + 1)
    rw [← atBlock, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  · simpa [saplingPosition, ShieldedPool.commitments, early, offset, Nat.add_assoc] using origin.positionEq.symm
  · have found := SaplingHistory.commitment_at_next (blocks := []) (next := site.block) origin.atTx origin.atOutput
    simpa [ShieldedPool.commitments, offset, SaplingHistory.commitments] using found

theorem SaplingCreatorAtAnchor.ofOutput {sha hash k anchor} {parent : Branch.Path} {i : SpendInputs} {w : SpendWitness}
    {site : SaplingOutputCoordinate} (value : Nat)
    (registered : (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor)
    (decoded : Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor)
    (origin : SaplingOutputAt sha hash ((Branch.occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site) :
    SaplingCreatorAtAnchor parent i ⟨⟨.sapling, site.block.block.hash, w.path.position.toNat⟩, site.cmu, value⟩ :=
  ⟨k, anchor, registered, decoded, saplingCreationAt origin value⟩

open Zcash.Pools.Orchard.Statement (AuxiliaryInputs PublicInputs encodeBase decodeBase)
open Zcash.Pools.Orchard.NoteTree (Node capacity depth uncommitted referenceMerge interval)

/-- The Action producer cannot supply an `Earlier` record in lieu of opening
its selected path. In the nonexceptional case the origin lookup selects the
actual creator edge of the anchored parent. -/
theorem ActionSpendSource.origin {e : Branch.Edge} {p hash} {family : ActionFamily e Pallas.group p hash}
    {pool s r} {i : PublicInputs} {w : AuxiliaryInputs} (selected : ActionSpendSource family pool s r i w)
    {h : Branch.Interpreters} {parent : Branch.Path} {k : Nat} {anchor : Hash32}
    (_eligible : Lifecycle.AnchorPolicy parent pool anchor k)
    (treeAt : ∃ leaves : List Node,
      leaves.map encodeBase = ShieldedHistory.commitments pool ((Branch.occurrences parent).take k) ∧
      leaves.length ≤ capacity depth ∧ encodeBase (interval (referenceMerge h.sinsemilla) uncommitted depth leaves) = anchor)
    (decoded : decodeBase anchor = some i.anchor)
    (compatible : Lifecycle.CompressionAgreement h.sinsemilla p) (positive : w.oldValue ≠ 0)
    (binding : ¬ Lifecycle.OriginFailure h p parent pool k w) :
    ∃ creator, Lifecycle.Located h parent pool k w creator := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, relation, _, _, _⟩ := selected.selected
  exact (Lifecycle.locate_or_failure treeAt decoded compatible relation positive).resolve_right binding

end Zcash.Chain.Historical.Monetary
