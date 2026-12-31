module

import Zcash.Runtime.Historical.NoteTree
meta import Zcash.Runtime.Historical.NoteTree

namespace Tests.NU8AttemptCapacityTransitions

open Zcash.Runtime
open Zcash.Runtime.Historical

private def newRounds : IO (Nat × Nat) := do
  -- Round allocation doesn't start either external provider.
  let sapling ← NoteTree.Backend.createSapling ""
  let action ← NoteTree.Backend.create ""
  let pair : IO Nat := do
    let .ok s ← sapling.allocateJob | throw (IO.userError "Sapling round refused")
    let .ok a ← action.allocateJob | throw (IO.userError "Action round refused")
    unless s == a do throw (IO.userError "unpaired tree round")
    return s
  return (← pair, ← pair)

-- Actual consecutive allocations have different owner coordinates on both channels.
#eval do
  let (first, next) ← newRounds
  unless next == first + 1 do throw (IO.userError "tree round was reused")

end Tests.NU8AttemptCapacityTransitions
