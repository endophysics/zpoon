module

public import Zcash.Chain.Historical.ShieldedHistorySpec
public import Zcash.Chain.Historical.Witness.IntervalSpec
public import Zcash.Pools.Orchard.NoteTree.Witness.Spec

@[expose] public section

-- Exact original equality is needed only by the observer, not by the MMR
-- cache or the validation and formal-verifier imports of HistoryChainSpec.
deriving instance DecidableEq for Zcash.Validation.Historical.CheckedHistory.AcceptedOccurrence

namespace Zcash.Chain.Historical.Witness

open Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.NoteTree (Node Sinsemilla depth capacity uncommitted referenceMerge)
open Zcash.Pools.Orchard.Statement (encodeBase)
open ShieldedHistory
open CheckedHistory (AcceptedOccurrence)
open ActionAuthorization (Pool)
open ShieldedEvents (Event)

/-- Logical identity, independent of liveness. `blocks` includes every original after
prescribed genesis through the selected cut, not just blocks with Actions. The
interpretation is a type index, not a string or a collision assumption. Source
inputs can also be studied conditionally; `Accepted` supplies provenance. -/
structure Scope (s : Sinsemilla) where
  profile : Profile
  pool : Pool
  blocks : List AcceptedOccurrence
  deriving DecidableEq

def Scope.cut (scope : Scope s) : Nat := scope.blocks.length

/-- Availability domain of a full-source request. A cached frontier alone isn't
this input. The geometric bound is independent of the path algorithm. -/
def Supported (scope : Scope s) (i : Nat) : Prop :=
  i < (events scope.pool scope.blocks).length ∧
  (events scope.pool scope.blocks).length ≤ capacity depth

/-- The selected original event travels with its global position, not just its cmx. -/
structure Located where
  event : Event
  path : NoteTree.Witness.Path Node
  deriving DecidableEq

/-- Relate a public occurrence to independent padded subintervals of the
validator tree. The actual accepted root/register is related separately. -/
def Canonical {s : Sinsemilla} (scope : Scope s) (i : Nat) (w : Located) : Prop :=
  (events scope.pool scope.blocks)[i]? = some w.event ∧
  encodeBase w.path.leaf = w.event.action.commitment ∧
  ∃ leaves : List Node, leaves.map encodeBase = commitments scope.pool scope.blocks ∧
    NoteTree.Witness.Inclusion (referenceMerge s) uncommitted depth leaves i w.path

/-- The entire requested prefix must be shared, including the original raw
buffers, actual projections, coordinates and installed roots, in the same
profile and pool. The surrounding suffix and live generation may differ. -/
def Shared (left right : Scope s) (k : Nat) : Prop :=
  left.profile = right.profile ∧ left.pool = right.pool ∧
    k ≤ left.cut ∧ k ≤ right.cut ∧ left.blocks.take k = right.blocks.take k

instance (left right : Scope s) (k : Nat) : Decidable (Shared left right k) := by
  unfold Shared
  infer_instance

end Zcash.Chain.Historical.Witness
