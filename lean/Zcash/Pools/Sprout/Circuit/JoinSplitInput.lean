module

public import Zcash.Pools.Sprout.Circuit.Amount
public import Zcash.Pools.Sprout.Circuit.NoteEncoding

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

/-- `none` is the row-recording mode. Values affect only allocation callbacks;
    they never select a branch of the synthesis schedule. -/
abbrev Source := Option (PublicInputs × Witness)

@[inline] def Source.read (source : Source) (fallback : α) (get : PublicInputs × Witness → α) : α :=
  match source with
  | none => fallback
  | some d => get d

structure Header where
  vpubOld : Vector Bit 64
  vpubNew : Vector Bit 64
  anchor : Vector Bit 256
  hSig : Vector Bit 256
  phi : Vector Bit 252

def headerProgram (source : Source) : Program Header := do
  let vpubOld ← valueProgram (source.read 0 fun d => d.1.vpubOld)
  let vpubNew ← valueProgram (source.read 0 fun d => d.1.vpubNew)
  let anchor ← allocBits (hashWord (source.read 0 fun d => d.1.anchor))
  let hSig ← allocBits (hashWord (source.read 0 fun d => d.1.hSig))
  let phi ← allocBits (secretWord (source.read 0 fun d => d.2.phi))
  return ⟨vpubOld, vpubNew, anchor, hSig, phi⟩

/-- Bellman's public-bit order, before its little-weight 254-bit multipack. -/
def publicWires (layout : Layout) : List Bit :=
  layout.anchor.toList ++ layout.hSig.toList ++
  (layout.old.get 0).nullifier.toList ++ (layout.old.get 0).mac.toList ++
  (layout.old.get 1).nullifier.toList ++ (layout.old.get 1).mac.toList ++
  (layout.new.get 0).commitment.toList ++ (layout.new.get 1).commitment.toList ++
  (valueMSB layout.vpubOld).toList ++ (valueMSB layout.vpubNew).toList

/-- Recover exactly the logical fields from the actual public-bit lanes. -/
def projectInputs (ports : Layout) (get : Lookup) : PublicInputs where
  anchor := readHash get ports.anchor
  hSig := readHash get ports.hSig
  nullifier0 := readHash get (ports.old.get 0).nullifier
  mac0 := readHash get (ports.old.get 0).mac
  nullifier1 := readHash get (ports.old.get 1).nullifier
  mac1 := readHash get (ports.old.get 1).mac
  commitment0 := readHash get (ports.new.get 0).commitment
  commitment1 := readHash get (ports.new.get 1).commitment
  vpubOld := readAmount get ports.vpubOld
  vpubNew := readAmount get ports.vpubNew

end Zcash.Pools.Sprout.Circuit.JoinSplit
