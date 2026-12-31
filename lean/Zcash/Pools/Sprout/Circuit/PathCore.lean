module

public import Zcash.Pools.Sprout.Circuit.PathExec
public import Zcash.Pools.Sprout.Circuit.Hash

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling.Circuit.R1CS

/-- The selected archive's exact authentication-path synthesis. -/
def pathProgram (anchor leaf : Vector Bit 256) (value : LC)
    (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool) (enforce : Bool) :
    Program PathPorts :=
  pathProgramWith sha256Block anchor leaf value sibling position enforce

end Zcash.Pools.Sprout.Circuit
