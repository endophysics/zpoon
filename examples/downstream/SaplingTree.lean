module

public import Zcash.Chain.Historical.SaplingTreeProofs

public section

namespace Downstream.SaplingTree

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Sapling.Statement (decodeBase)
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open SaplingTreeValidation (TreeRepresents InitialRootAgreement initialTree)
open SaplingTreeOccurrences (Occurrence fromOriginal)

/-- The selected profile must agree with the interpreted recurrence and
empty writer. This proves an empty base, not ancestry of a supplied cache. -/
theorem emptyBase (p : Pedersen) (profile : Zcash.Network.Historical.Profile)
    (agreement : InitialRootAgreement p profile) : TreeRepresents p [] (initialTree profile) :=
  SaplingTreeValidation.initialTree_represents p profile agreement

/-- Use a real nonempty stream, selected from the exact raw block, not a
list supplied by the caller. Even the first commitment is identified by its
position and source span rather than by a hash lookup. -/
theorem firstInstalled {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation}
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Pedersen}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {receipts : Zcash.Validation.Historical.Prepared → List Receipt}
    (accepted : validateExact sha blake sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result)
    (parent : TreeRepresents pedersen earlier before.sapling.current) {event : Occurrence}
    (first : (fromOriginal before.sapling.current.leafCount result.commitments.projection)[0]? = some event) :
    ∃ node rest, TreeRepresents pedersen (earlier ++ node :: rest) result.after.sapling.current ∧
      event.position = earlier.length ∧ decodeBase event.value = some node ∧
      event.cmuSpan.ValidFor raw ∧ event.cmuSpan.extract raw = nodeBytes node := by
  obtain ⟨installed, _⟩ := validateExact_saplingTree accepted parent
  obtain ⟨_, position, valid, appended, node, tree, placed, decoded, original⟩ := installed.atOutput parent first
  obtain ⟨_, _, count, _⟩ := parent
  simp only [Nat.add_zero, count] at position
  rw [position, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at placed
  cases appended with
  | nil => cases placed
  | cons head rest =>
    have same : head = node := by simpa using placed
    subst head
    exact ⟨node, rest, tree, position, decoded, valid, original⟩

end Downstream.SaplingTree
