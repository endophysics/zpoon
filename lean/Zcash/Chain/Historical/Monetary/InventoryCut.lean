module

public import Zcash.Chain.Historical.Monetary.Inventory
public import Zcash.Chain.Historical.SaplingLifecycle.Opening
public import Zcash.Chain.Historical.Lifecycle.Identity
public import Zcash.Chain.Historical.ShieldedCheckedTreeProofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Validation.Historical
open CheckedHistory (AcceptedOccurrence)
open UtxoProvenance (SaplingTreeAt CheckedTree)
open Zcash.Validation.Historical.UtxoProvenance.SaplingOpening (Agrees outputCommitment)

namespace ShieldedPool

def nullifiers : ShieldedPool → State → HashSet
  | .sapling => (·.sapling.nullifiers)
  | .orchard => (·.orchard.nullifiers)
  | .ironwood => (·.ironwood.nullifiers)

def commitments (pool : ShieldedPool) (blocks : List AcceptedOccurrence) : List Hash32 :=
  match pool with
  | .sapling => SaplingHistory.commitments blocks
  | .orchard => ShieldedHistory.commitments .orchard blocks
  | .ironwood => ShieldedHistory.commitments .ironwood blocks

theorem commitments_append (pool : ShieldedPool) (early late : List AcceptedOccurrence) :
    pool.commitments (early ++ late) = pool.commitments early ++ pool.commitments late := by
  cases pool <;>
    simp [commitments, SaplingHistory.commitments, ShieldedHistory.commitments, ShieldedHistory.events]

end ShieldedPool

/-- The creating block is selected in its own branch, and the position in its
pool tree is derived from the exact earlier stream and a block-local ordinal.
This includes structural rows that carry no accounting value. -/
def CreationAt (blocks : List AcceptedOccurrence) (note : Note) : Prop :=
  ∃ (early : List AcceptedOccurrence) (block : AcceptedOccurrence) (late : List AcceptedOccurrence) (i : Nat),
    blocks = early ++ block :: late ∧
    note.occurrence.creator = block.block.hash ∧
    note.occurrence.position = (note.occurrence.pool.commitments early).length + i ∧
    (note.occurrence.pool.commitments [block])[i]? = some note.commitment

theorem CreationAt.atCommitment {blocks : List AcceptedOccurrence} {note : Note}
    (source : CreationAt blocks note) :
    (note.occurrence.pool.commitments blocks)[note.occurrence.position]? = some note.commitment := by
  obtain ⟨early, block, late, i, history, _, position, atRow⟩ := source
  have split : block :: late = [block] ++ late := rfl
  rw [position, history, note.occurrence.pool.commitments_append, split,
    note.occurrence.pool.commitments_append,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp atRow).1]
  exact atRow

theorem CreationAt.position_lt {blocks : List AcceptedOccurrence} {note : Note}
    (source : CreationAt blocks note) :
    note.occurrence.position < (note.occurrence.pool.commitments blocks).length :=
  (List.getElem?_eq_some_iff.mp source.atCommitment).1

theorem CreationAt.next {blocks : List AcceptedOccurrence} {block : AcceptedOccurrence}
    {note : Note} {i : Nat} (creator : note.occurrence.creator = block.block.hash)
    (position : note.occurrence.position = (note.occurrence.pool.commitments blocks).length + i)
    (atRow : (note.occurrence.pool.commitments [block])[i]? = some note.commitment) :
    CreationAt (blocks ++ [block]) note := ⟨blocks, block, [], i, rfl, creator, position, atRow⟩

theorem CreationAt.extend {blocks : List AcceptedOccurrence} {note : Note}
    (source : CreationAt blocks note) (later : List AcceptedOccurrence) : CreationAt (blocks ++ later) note := by
  obtain ⟨early, block, late, i, history, creator, position, atRow⟩ := source
  exact ⟨early, block, late ++ later, i, by simp [history, List.append_assoc], creator, position, atRow⟩

open Zcash.Pools.Orchard.Statement (Primitives BaseField Point NonidentityPoint ScalarBits)
open Zcash.Primitives.Pallas (group)

/-- A supplied initial-cut opening and nullifier authority, not recovered
from a tree leaf. Later opens of the same initial occurrence must be
consistent with this selected witness. -/
inductive InitialWitness where
  | sapling (creator : Zcash.Pools.Sapling.Statement.OutputWitness)
      (inputs : Zcash.Pools.Sapling.Statement.SpendInputs)
      (spender : Zcash.Pools.Sapling.Statement.SpendWitness)
  | action (opening : Lifecycle.Opening) (nk : BaseField) (cm : Point)

def InitialWitness.key (w : InitialWitness) (p : Primitives) : Hash32 :=
  match w with
  | .sapling _ _ spender => (Zcash.Pools.Sapling.Statement.Concrete.derive spender).nullifier
  | .action opening nk cm => (Lifecycle.Preimage.mk nk opening.rho opening.psi cm).key group p

open Zcash.Pools.Sapling.Statement (SpendMeaning)
open Zcash.Pools.Sapling.Statement.Coordinates renaming group → saplingGroup

/-- The certified initial value comes from the actual commitment opening.
Sapling additionally fixes the authenticated position and consistent
spending authority. Action validity at creation is an initial-cut burden,
not asserted as a consequence of knowing the note commitment preimage. -/
inductive InitialOpening (p : Primitives) (note : Note) : InitialWitness → Prop where
  | sapling {creator : Zcash.Pools.Sapling.Statement.OutputWitness}
      {inputs : Zcash.Pools.Sapling.Statement.SpendInputs}
      {spender : Zcash.Pools.Sapling.Statement.SpendWitness} :
      note.occurrence.pool = .sapling →
      note.commitment = Zcash.Pools.Sapling.Statement.encodeBase (outputCommitment creator).u →
      note.value = creator.value.toNat →
      Agrees creator spender →
      spender.path.position.toNat = note.occurrence.position →
      SpendMeaning saplingGroup Zcash.Pools.Sapling.Statement.Concrete.primitives inputs spender →
      InitialOpening p note (.sapling creator inputs spender)
  | action {opening : Lifecycle.Opening} {nk : BaseField} {cm : Point} :
      (note.occurrence.pool = .orchard ∨ note.occurrence.pool = .ironwood) →
      note.commitment = Zcash.Pools.Orchard.Statement.encodeBase cm.extract →
      note.value = opening.value.toNat →
      opening.commit p = some cm →
      (∃ (ak : NonidentityPoint) (rivk : ScalarBits) (ivk : BaseField),
        p.commitIvk rivk ak.val.extract nk = some ivk ∧
        opening.transmission.val = group.scale ivk.canonicalScalar opening.base.val) →
      InitialOpening p note (.action opening nk cm)

/-- A non-genesis cut may carry arbitrary nonzero inventory, but not an
unopened positive row or one with an already inserted canonical nullifier.
The selected ancestry, the authority/binding exclusions and any initial
asset bound or discrepancy are separate from this opening certificate. -/
structure InitialCut (p : Primitives) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (blocks : List AcceptedOccurrence) (state : State) (notes : List Note)
    (witnesses : Occurrence → InitialWitness) : Prop where
  recorded : ∀ (i : Nat) (block : AcceptedOccurrence), blocks[i]? = some block →
    state.prefix[block.height]? = some
      { height := block.height, blockHash := block.block.hash, rawSha256 := block.block.rawSha256 }
  sapling : SaplingHistory.Inventory blocks state
  orchard : ShieldedHistory.Inventory .orchard blocks state
  ironwood : ShieldedHistory.Inventory .ironwood blocks state
  saplingTree : SaplingTreeAt pedersen blocks state
  orchardTree : CheckedTree sinsemilla .orchard blocks state
  ironwoodTree : CheckedTree sinsemilla .ironwood blocks state
  unique : (notes.map Note.occurrence).Nodup
  created : ∀ n ∈ notes, CreationAt blocks n
  opened : ∀ n ∈ notes, InitialOpening p n (witnesses n.occurrence) ∧
    (n.occurrence.pool.nullifiers state)[(witnesses n.occurrence).key p]? = none

namespace InitialCut

variable {p pedersen sinsemilla blocks state notes witnesses}

theorem valid (cut : InitialCut p pedersen sinsemilla blocks state notes witnesses) :
    (Inventory.initial notes).Valid := Inventory.initial_valid cut.unique

theorem commitment (cut : InitialCut p pedersen sinsemilla blocks state notes witnesses)
    {note : Note} (member : note ∈ (Inventory.initial notes).outstanding) :
    (note.occurrence.pool.commitments blocks)[note.occurrence.position]? = some note.commitment := by
  rw [Inventory.outstanding_initial] at member
  exact (cut.created note member).atCommitment

end InitialCut
end Zcash.Chain.Historical.Monetary
