module

public import Zcash.Pools.Sprout.Circuit.System

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS

def projectOld (get : Lookup) (ports : OldPorts) : OldNote where
  note := ⟨readHash get ports.address, readAmount get ports.value, readHash get ports.rho,
    readHash get ports.trapdoor⟩
  secret := readSecret get ports.secret
  path := readPath get ports.path
  enforcePath := ports.path.enforce.read get

def projectNew (get : Lookup) (ports : NewPorts) : Note :=
  ⟨readHash get ports.address, readAmount get ports.value, readHash get ports.rho,
    readHash get ports.trapdoor⟩

/-- All witness fields come from the assigned wires, not from caller inputs,
    the witness producer or a catalogue. Both old and new slots always exist. -/
def projectWitness (ports : Layout) (get : Lookup) : Witness where
  old i := projectOld get (ports.old.get i)
  new i := projectNew get (ports.new.get i)
  phi := readSecret get ports.phi

def project (assignment : Assignment) : Witness := projectWitness (selected ()).1 assignment.get

end Zcash.Pools.Sprout.Circuit.JoinSplit
