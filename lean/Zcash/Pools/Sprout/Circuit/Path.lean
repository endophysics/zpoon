module

public import Zcash.Pools.Sprout.Circuit.PathCore
public import Zcash.Pools.Sprout.Circuit.PathCompose
public import Zcash.Pools.Sprout.Circuit.HashProofs
public import Zcash.Pools.Sprout.Circuit.Sha256Shape

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling.Circuit.R1CS

set_option maxRecDepth 4096

attribute [local irreducible] PathImplementation.layerProgram PathImplementation.rootPrefix
  PathImplementation.selectPairs PathImplementation.pairBlock sha256Block pathProgramWith

namespace PathImplementation

def selectedBlock : BlockCircuit where
  program := sha256Block
  verified := fun s hw input hb => sha256Block_verified s hw input hb
  inBounds := fun s input hb i => sha256Block_inBounds s input hb i
  shape := sha256Block_shape
  primaryCount := sha256Block_primaryCount

end PathImplementation

theorem pathProgram_shape (anchor leaf : Vector Bit 256) (value : LC)
    (sib sib' : Fin 29 → Vector Bool 256) (pos pos' : Fin 29 → Bool) (flag flag' : Bool) :
    Program.ShapeEq (pathProgram anchor leaf value sib pos flag)
      (pathProgram anchor leaf value sib' pos' flag') :=
  pathProgramWith_shape PathImplementation.selectedBlock anchor leaf value sib sib' pos pos' flag flag'

theorem pathProgram_sound (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    ∀ get, get (.primary 0) = 1 →
      let run := (pathProgram anchor leaf value sib pos flag).run s
      run.2.RowsHold get → BitsValid get anchor ∧ BitsValid get leaf → run.1.Holds get anchor leaf value :=
  pathProgramWith_sound PathImplementation.selectedBlock s hw anchor leaf value ha hl hv sib pos flag

theorem pathProgram_inBounds (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    let run := (pathProgram anchor leaf value sib pos flag).run s; run.1.InBounds run.2 :=
  pathProgramWith_inBounds PathImplementation.selectedBlock s hw anchor leaf value ha hl hv sib pos flag

theorem pathProgram_verified (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (path : Statement.AuthenticationPath) (flag : Bool) :
    Program.Verified s
      (pathProgram anchor leaf value (fun i => hashWord path.siblings[i])
        (fun i => path.position.val.testBit i.val) flag)
      (fun g => BitsValid g anchor ∧ BitsValid g leaf ∧ PathWitnessHolds g anchor leaf value path flag)
      (fun ports g => ports.Holds g anchor leaf value) :=
  pathProgramWith_verified PathImplementation.selectedBlock s hw anchor leaf value ha hl hv path flag

theorem pathProgram_read (s : Build) (hw : s.system.WellFormed) (anchor leaf : Vector Bit 256)
    (value : LC) (ha : BitsBounds s anchor) (hl : BitsBounds s leaf)
    (hv : value.InBounds s.primaryCount s.auxCount)
    (path : Statement.AuthenticationPath) (flag : Bool) (hs : s.Fits) :
    let run := (pathProgram anchor leaf value (fun i => hashWord path.siblings[i])
      (fun i => path.position.val.testBit i.val) flag).run s
    readPath run.2.assignment.get run.1 = path ∧ run.1.enforce.read run.2.assignment.get = flag :=
  pathProgramWith_read PathImplementation.selectedBlock s hw anchor leaf value ha hl hv path flag hs

theorem pathProgram_primaryCount (s : Build) (anchor leaf : Vector Bit 256) (value : LC)
    (sib : Fin 29 → Vector Bool 256) (pos : Fin 29 → Bool) (flag : Bool) :
    ((pathProgram anchor leaf value sib pos flag).run s).2.primaryCount = s.primaryCount :=
  pathProgramWith_primaryCount PathImplementation.selectedBlock s anchor leaf value sib pos flag

end Zcash.Pools.Sprout.Circuit
