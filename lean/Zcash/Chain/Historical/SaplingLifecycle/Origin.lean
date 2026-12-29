module

public import Zcash.Chain.Historical.SaplingLifecycle.Path
public import Zcash.Chain.Historical.SaplingAuthorityProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical SaplingHistory
open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling.NoteTree (Node PathCollision concreteCompression)
open Zcash.Primitives.Pedersen.Protocol (tree onCurve_ne_uncommitted)
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization (Occurrence Plan)
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)

/-- Independent of amount, wire format, and the number of Spends in the
transaction. Equal `cmu` values need not have the same coordinates. -/
structure SaplingOutputCoordinate where
  blockIndex : Nat
  block : AcceptedOccurrence
  ordinal : Nat
  tx : Transaction
  index : Nat
  cmu : Hash32

/-- Original-byte provenance for the commitment at a global note position.
This level includes V4 but does not assert Output verification. -/
structure SaplingOutputAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (position : Nat) (leaf : Node) (site : SaplingOutputCoordinate) : Prop where
  atBlock : blocks[site.blockIndex]? = some site.block
  atTx : site.block.block.transactions[site.ordinal]? = some site.tx
  atOutput : site.tx.saplingCommitments[site.index]? = some site.cmu
  positionEq : saplingPosition (blocks.take site.blockIndex) site.block.block site.ordinal site.index = position
  encoded : site.cmu = encodeBase leaf
  original : ∃ projection, projection.block = site.block.block ∧
    MixedBlockProjection.Source sha hash ⟨site.block.raw, 0, site.block.raw.size⟩ projection ∧
    OutputSite site.block.raw projection.view site.ordinal site.index site.cmu

def SaplingByteOrigin (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (position : Nat) (leaf : Node) : Prop :=
  ∃ site, SaplingOutputAt sha hash blocks position leaf site

private theorem locate_flatMap {f : α → List β} {xs : List α} {i : Nat} {y : β}
    (found : (xs.flatMap f)[i]? = some y) :
    ∃ j x k, xs[j]? = some x ∧ (f x)[k]? = some y ∧ ((xs.take j).flatMap f).length + k = i := by
  induction xs generalizing i with
  | nil => simp at found
  | cons x more ih =>
    rw [List.flatMap_cons] at found
    by_cases inHead : i < (f x).length
    · rw [List.getElem?_append_left inHead] at found
      exact ⟨0, x, i, rfl, found, by simp⟩
    · have lo := Nat.le_of_not_gt inHead
      rw [List.getElem?_append_right lo] at found
      obtain ⟨j, creator, k, row, leaf, position⟩ := ih found
      refine ⟨j + 1, creator, k, row, leaf, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {source : Occurrence} {receipt : Receipt} {plan : Plan} {inputs : SpendInputs} {proof signature : Span}

/-- Invert the ordered source lookup, never membership of a matching value. -/
theorem saplingByteOrigin_of_lookup {position : Nat} {leaf : Node}
    (originalAt : ∀ {index : Nat} {block : AcceptedOccurrence}, blocks[index]? = some block →
      ∃ projection, projection.block = block.block ∧
        MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection)
    (found : (commitments blocks)[position]? = some (encodeBase leaf)) : SaplingByteOrigin sha hash blocks position leaf := by
  obtain ⟨n, block, offset, atBlock, inBlock, blockPos⟩ :=
    locate_flatMap (f := fun b : AcceptedOccurrence => b.block.transactions.flatMap Transaction.saplingCommitments) found
  obtain ⟨ord, tx, i, atTx, selected, txPos⟩ := locate_flatMap inBlock
  have positionEq : saplingPosition (blocks.take n) block.block ord i = position := by
    unfold saplingPosition commitments
    omega
  obtain ⟨projection, same, source⟩ := originalAt atBlock
  exact ⟨⟨n, block, ord, tx, i, encodeBase leaf⟩, atBlock, atTx, selected, positionEq, rfl,
    projection, same, source, outputReadback source (by simpa only [same] using atTx) selected⟩

theorem FixedSaplingHistory.byteOrigin {p : Zcash.Pools.Sapling.NoteTree.Pedersen} {position : Nat} {leaf : Node}
    (history : FixedSaplingHistory sha hash p blocks before)
    (found : (commitments blocks)[position]? = some (encodeBase leaf)) : SaplingByteOrigin sha hash blocks position leaf :=
  saplingByteOrigin_of_lookup (fun atBlock => history.mixed.sourceShieldedHistory.originalAt atBlock) found

/-- A choice of eligible anchor occurrence in this very parent. Both the
index and the installed prefix are retained even if the root repeats. -/
structure RetainedSaplingAnchor (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (anchor : Hash32) (field : BaseField)
    (n : Nat) (cut : State) : Prop where
  registered : (anchorValues before.profile blocks)[n]? = some anchor
  history : FixedSaplingHistory sha hash tree (blocks.take n) cut
  profile : cut.profile = before.profile
  height : cut.height = n
  root : cut.sapling.current.root = anchor
  inventory : SaplingHistory.Inventory (blocks.take n) cut
  treeAt : SaplingTreeAt tree (blocks.take n) cut
  decoded : decodeBase cut.sapling.current.root = some field

theorem ConcreteSpendAt.anchorChoice
    (selected : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (history : FixedSaplingHistory sha hash tree blocks before) (initial : InitialRootAgreement tree before.profile)
    {n : Nat} (registered : (anchorValues before.profile blocks)[n]? = some spend.anchor) :
    ∃ cut, RetainedSaplingAnchor sha hash blocks before spend.anchor inputs.anchor n cut := by
  obtain ⟨cut, h, profile, height, root, inv, rep, decoded⟩ := selected.retainedAnchor history initial registered
  exact ⟨cut, registered, h, profile, height, root, inv, rep, decoded⟩

theorem ConcreteSpendAt.someAnchor
    (selected : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature) :
    ∃ n cut, RetainedSaplingAnchor sha hash blocks before spend.anchor inputs.anchor n cut := by
  obtain ⟨n, cut, registered, h, profile, height, root, inv, rep⟩ := selected.state.2.2.1
  exact ⟨n, cut, registered, h, profile, height, root, inv, rep, root.symm ▸ selected.anchor⟩

/-- The exception concerns the used path and the ordered commitments at the
selected cut, not another cut with the same root. -/
def SaplingPathCollision (blocks : List AcceptedOccurrence) (w : SpendWitness) : Prop :=
  ∃ leaves : List Node, leaves.map encodeBase = commitments blocks ∧
    PathCollision tree Concrete.primitives leaves w.path w.oldCommitment.u

/-- On the concrete curve no well-formed commitment can have u=1, so the
geometric padding branch is ruled out without a security premise. -/
theorem saplingOriginOrCollision {cut w}
    (treeAt : SaplingTreeAt tree blocks cut)
    (decoded : decodeBase cut.sapling.current.root = some inputs.anchor)
    (originalAt : ∀ {index : Nat} {block : AcceptedOccurrence}, blocks[index]? = some block →
      ∃ projection, projection.block = block.block ∧
        MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) (positive : w.value ≠ 0) :
    SaplingByteOrigin sha hash blocks w.path.position.toNat w.oldCommitment.u ∨ SaplingPathCollision blocks w := by
  obtain ⟨leaves, encoded, _, _, _, represented, root⟩ := treeAt
  have anchorEq : Zcash.Pools.Sapling.NoteTree.referenceRoot tree leaves = inputs.anchor := by
    simpa only [root, decodeBase_encodeBase, Option.some.injEq] using decoded
  have valid := meaning.2.2.pathValidity.resolve_left positive
  rw [← anchorEq] at valid
  rcases Zcash.Pools.Sapling.NoteTree.pathOrigin concreteCompression
      (represented.length.symm ▸ Zcash.Pools.Orchard.NoteTree.Frontier.count_le _) valid with
    allocated | collision | padding
  · have found : (commitments blocks)[w.path.position.toNat]? = some (encodeBase w.oldCommitment.u) := by
      rw [← encoded, List.getElem?_map, allocated.leaf, Option.map_some]
    exact .inl (saplingByteOrigin_of_lookup originalAt found)
  · exact .inr ⟨leaves, encoded, collision⟩
  · exact (onCurve_ne_uncommitted meaning.2.1.2.2.1.1 padding.2).elim

theorem RetainedSaplingAnchor.originOrCollision {anchor n cut w}
    (selected : RetainedSaplingAnchor sha hash blocks before anchor inputs.anchor n cut)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) (positive : w.value ≠ 0) :
    SaplingByteOrigin sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u ∨
      SaplingPathCollision (blocks.take n) w :=
  saplingOriginOrCollision selected.treeAt selected.decoded
    (fun atBlock => selected.history.mixed.sourceShieldedHistory.originalAt atBlock) meaning positive

theorem RetainedSaplingAnchor.ordinaryOrigin {anchor n cut w}
    (selected : RetainedSaplingAnchor sha hash blocks before anchor inputs.anchor n cut)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (blocks.take n) w) :
    SaplingByteOrigin sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u :=
  (selected.originOrCollision meaning positive).resolve_right noCollision

end Zcash.Validation.Historical.UtxoProvenance
