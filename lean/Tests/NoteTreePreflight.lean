module

import Zcash.Validation.Historical.NoteTreeValidation
meta import Zcash.Validation.Historical.NoteTreeValidation

namespace Tests.NoteTreePreflight

open Zcash.Validation.Historical
open Zcash.Validation.Historical.NoteTreeValidation
open Zcash.Validation.Historical.NoteTreeOccurrences (Pool)
open Zcash.Pools.Orchard.NoteTree

private def activeEmpty : NotePoolState := { emptyOrchardState with active := true }
private def withCount (count : Nat) : NotePoolState :=
  { activeEmpty with current := { activeEmpty.current with leafCount := count } }
private def malformed : NotePoolState :=
  { activeEmpty with current := { activeEmpty.current with frontier := ByteArray.empty } }

private def fullTip : (height : Nat) → Tip Node height
  | 0 => .leaf uncommitted
  | h + 1 => .right uncommitted (fullTip h)

private def nearTip : (height : Nat) → Tip Node (height + 1)
  | 0 => .left (.leaf uncommitted)
  | h + 1 => .right uncommitted (nearTip h)

private def parentFor (frontier : Frontier Node depth) : NotePoolState :=
  { activeEmpty with current := { activeEmpty.current with
      frontier := Codec.encode frontier, leafCount := frontier.count } }

private def checked (pool : Pool) (parent : NotePoolState) : Bool :=
  match checkParent pool parent with
  | .ok _ => true
  | .error _ => false
private def wrongCount (pool : Pool) (parent : NotePoolState) : Bool :=
  match checkParent pool parent with
  | .error (.parentCount owner) => decide (owner = pool)
  | _ => false

private def badEncoding (pool : Pool) (parent : NotePoolState) : Bool :=
  match checkParent pool parent with
  | .error (.parentEncoding owner _) => decide (owner = pool)
  | _ => false
private def badActivation (pool : Pool) : Bool :=
  let parent := { emptyOrchardState with
    current := { emptyOrchardState.current with leafCount := 1 } }
  match checkParent pool parent with
  | .error (.activationParent owner) => decide (owner = pool)
  | _ => false

example (state : State) : preflight state false false = .ok () := rfl

private def merge (_ : Level) (left _right : Node) : Node := left

private def lastLeaf (pool : Pool) : Bool :=
  let frontier : Frontier Node depth := some (nearTip 31)
  match Plan.eval merge (appendMany (NoteTreeStaged.Site.append pool) frontier [uncommitted]) with
  | some next => Frontier.count next == capacity depth
  | none => false

private def fullRejectsLeaf (pool : Pool) : Bool :=
  let frontier : Frontier Node depth := some (fullTip depth)
  match Plan.eval merge (appendMany (NoteTreeStaged.Site.append pool) frontier [uncommitted]) with
  | none => true
  | some _ => false

private def fullEmptyPreserved (pool : Pool) : Bool :=
  let frontier : Frontier Node depth := some (fullTip depth)
  let empty := Plan.eval merge emptyRoots
  let root := Plan.eval merge (frontier.root (NoteTreeStaged.Site.parent pool (frontier.count - 1)) empty)
  let parent : TreeState := ⟨Zcash.Pools.Orchard.Statement.encodeBase root,
    Codec.encode frontier, frontier.count⟩
  match Plan.eval merge (buildPool empty ⟨pool, parent, frontier, []⟩) with
  | .ok result => result == parent
  | .error _ => false



#guard checked .orchard emptyOrchardState
#guard checked .ironwood emptyOrchardState
#guard checked .orchard activeEmpty
#guard checked .ironwood activeEmpty
#guard badActivation .orchard
#guard badActivation .ironwood
#guard wrongCount .orchard (withCount (2 ^ 32))
#guard wrongCount .ironwood (withCount (2 ^ 32))
#guard wrongCount .orchard (withCount 1)
#guard wrongCount .ironwood (withCount 1)
#guard badEncoding .orchard malformed
#guard badEncoding .ironwood malformed
#guard checked .orchard (parentFor (some (fullTip depth)))
#guard checked .ironwood (parentFor (some (fullTip depth)))
#guard checked .orchard (parentFor (some (nearTip 31)))
#guard checked .ironwood (parentFor (some (nearTip 31)))
#guard Frontier.count (some (fullTip depth) : Frontier Node depth) == 2 ^ 32
#guard Frontier.count (some (nearTip 31) : Frontier Node depth) == 2 ^ 32 - 1
#guard lastLeaf .orchard
#guard lastLeaf .ironwood
#guard fullRejectsLeaf .orchard
#guard fullRejectsLeaf .ironwood
#guard fullEmptyPreserved .orchard
#guard fullEmptyPreserved .ironwood

end Tests.NoteTreePreflight
