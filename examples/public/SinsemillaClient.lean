module

import Zcash.Chain.Historical.SinsemillaConsumer
import Zcash.Primitives.Sinsemilla.Protocol
meta import Zcash.Primitives.Sinsemilla.Concrete

open Zcash.Chain.Historical Zcash.Chain.Historical.Sinsemilla
open Zcash.Validation.Historical Zcash.Pools.Orchard Zcash.Primitives.Historical
open Zcash.Validation.Historical.ActionAuthorization (Pool)
open Zcash.Pools.Orchard.Statement (encodeBase)
open Zcash.Primitives.Sinsemilla (tree Domain)

/-- Use both original indices, not a search for a matching leaf value. -/
example {sha hash pedersen} {parent : Branch.Path} {issued input result}
    (history : History sha hash pedersen parent)
    (step : Observed sha hash pedersen ⟨issued, input, parent.state, result⟩) (pool : Pool)
    {txIndex actionIndex : Nat} {tx : Transaction} {bundle : Historical.Bundle} {action : Historical.Action}
    (atTx : result.commitments.projection.block.transactions[txIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action) :
    ∃ t : Witness.Tracked tree, encodeBase t.witness.path.leaf = action.commitment ∧
      encodeBase t.witness.path.root = (ShieldedHistory.poolState pool result.after).current.root := by
  obtain ⟨t, _, _, leaf, root, _⟩ := indexedLeafAtInstalledAnchor history step pool atTx selected atAction
  exact ⟨t, leaf, root⟩

example (level : NoteTree.Level) (left right : NoteTree.Node) :
    (Zcash.Primitives.Sinsemilla.derivedPoint Zcash.Primitives.Pallas.GroupHash.hash
      NoteTree.domain (NoteTree.packedBits level left right) (by decide)).map
      (Option.map Zcash.Pools.Orchard.Statement.Point.extract) =
      some (Zcash.Primitives.Sinsemilla.tree NoteTree.domain
        (NoteTree.sourceMessage (NoteTree.layer level) left right)) :=
  Zcash.Primitives.Sinsemilla.protocol.compression level left right

public def main : IO Unit := do
  -- Orchard 0.16.0 commitment_tree::empty_roots[1], as a little-endian integer.
  let first := NoteTree.combine tree ⟨0, by decide⟩ NoteTree.uncommitted NoteTree.uncommitted
  unless first.val == 0x11f4976cde2d797fccb9514e3858c906cbbd9f5e520f003c71c209c80725abd1 do
    throw (IO.userError "Orchard first empty hash differs")
  let changed := NoteTree.combine tree ⟨1, by decide⟩ NoteTree.uncommitted NoteTree.uncommitted
  if changed == first then throw (IO.userError "level change not distinguished")
  let domain := Domain.merkle.label
  match Zcash.Primitives.Sinsemilla.hash domain (0 : BitVec 0) with
  | .ok (some _) => pure ()
  | _ => throw (IO.userError "admitted empty hash refused or undefined")
  match Zcash.Primitives.Sinsemilla.hash (domain ++ " ") (0 : BitVec 0),
        Zcash.Primitives.Sinsemilla.hash domain (0 : BitVec 2531) with
  | .error .unsupportedDomain, .error .overlength => pure ()
  | _, _ => throw (IO.userError "incorrect label or width admission")
  unless (Zcash.Primitives.Sinsemilla.incomplete Domain.merkle.initial Domain.merkle.initial).isNone do
    throw (IO.userError "incomplete addition accepted equal operands")
  IO.println "ok: defined hash, exact label and width errors, mathematical bottom and Orchard tree"
