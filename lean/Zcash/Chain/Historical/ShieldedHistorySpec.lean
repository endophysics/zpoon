module

public import Zcash.Validation.Historical.ShieldedEvents
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Chain.Historical.ShieldedHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical ShieldedEvents
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- The selected pool owns its state even when raw keys or roots are equal. -/
def poolState : Pool → State → NotePoolState
  | .orchard => State.orchard
  | .ironwood => State.ironwood

def supported : Pool → Era → Bool
  | .orchard => Era.hasOrchard
  | .ironwood => Era.hasIronwood

def poolRoot : Pool → PoolRoots → Hash32
  | .orchard => PoolRoots.orchard
  | .ironwood => PoolRoots.ironwood

/-- All positive-height occurrences, not the current MMR epoch. -/
def events (pool : Pool) (blocks : List AcceptedOccurrence) : List Event :=
  blocks.flatMap fun block => blockEvents pool block.height block.block

def commitments (pool : Pool) (blocks : List AcceptedOccurrence) : List Hash32 :=
  (events pool blocks).map (fun event => event.action.commitment)

def registration (pool : Pool) (consensus : Consensus) (occurrence : AcceptedOccurrence) : Option Hash32 :=
  match sourceEraAt consensus occurrence.height with
  | none => none
  | some era => if supported pool era then some (poolRoot pool occurrence.roots) else none

/-- A list of registration values, not an assertion that the runtime map has
one entry per cut. Repeated values need not have unique origins. -/
def anchorValues (pool : Pool) (consensus : Consensus) (blocks : List AcceptedOccurrence) : List Hash32 :=
  emptyOrchardState.current.root :: blocks.filterMap (registration pool consensus)

end Zcash.Chain.Historical.ShieldedHistory
