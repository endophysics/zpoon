module

public import Zcash.Pools.Sprout.Circuit.Layout
public import Zcash.Pools.Sprout.Circuit.PathTerminal
public import Zcash.Pools.Sapling.Circuit.BlakeWord
public import Zcash.Pools.Sprout.Circuit.NoteEncoding
public import Zcash.Pools.Sprout.Circuit.AmountBits

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.Blake (fromBits fromBits_get)
open PathImplementation
open Zcash.Types Zcash.Primitives.Sha256.Fips

set_option maxRecDepth 4096

namespace PathImplementation

variable (blockProgram : Vector Bit 512 → Program (Vector Bit 256))

structure Layers (n : Nat) where
  cur : Vector Bit 256
  path : Vector (Bit × Vector Bit 256) n

def layerProgram (leaf : Vector Bit 256)
    (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool) :
    (n : Nat) → n ≤ 29 → Program (Layers n)
  | 0, _ => pure ⟨leaf, #v[]⟩
  | n + 1, hn => do
    let prev ← layerProgram leaf sibling position n (by omega)
    let level : Fin 29 := ⟨n, by omega⟩
    let side ← Bit.alloc fun _ => position level
    let siblingBits ← allocBits (sibling level)
    let block ← selectBlock prev.cur siblingBits side
    let cur ← blockProgram block
    pure ⟨cur, prev.path.push (side, siblingBits)⟩

def pathPrefix (leaf : Vector Bit 256) (sibling : Fin 29 → Vector Bool 256)
    (position : Fin 29 → Bool) (enforce : Bool) : Program (Layers 29 × Bit) := do
  let layers ← layerProgram blockProgram leaf sibling position 29 (by decide)
  let flag ← Bit.alloc fun _ => enforce
  pure (layers, flag)

def pathPorts (stage : Layers 29 × Bit) : PathPorts :=
  ⟨stage.1.path.map Prod.snd, stage.1.path.map Prod.fst, stage.2⟩

@[simp] theorem pathPorts_sibling (w : Layers 29 × Bit) (i : Fin 29) :
    (pathPorts w).siblings[i] = w.1.path[i].2 := by
  simp only [pathPorts, Fin.getElem_fin, Vector.getElem_map]

@[simp] theorem pathPorts_position (w : Layers 29 × Bit) (i : Fin 29) :
    (pathPorts w).positions[i] = w.1.path[i].1 := by
  simp only [pathPorts, Fin.getElem_fin, Vector.getElem_map]

end PathImplementation

variable (blockProgram : Vector Bit 512 → Program (Vector Bit 256))

/-- Membership is checked bottom-up using the archived swap and raw SHA-256
compression. The witness flag is independent at zero amount; the last 257 rows
are the amount condition followed by the root conditions in digest bit order. -/
def pathProgramWith (anchor leaf : Vector Bit 256) (value : LC)
    (sibling : Fin 29 → Vector Bool 256) (position : Fin 29 → Bool) (enforce : Bool) :
    Program PathPorts := do
  let stage ← pathPrefix blockProgram leaf sibling position enforce
  emit (flagRow value stage.2)
  rootChecks anchor stage.1.cur stage.2
  pure (pathPorts stage)

/-- This interprets the leaf layer as bit zero of the historical position. -/
def readPath (get : Lookup) (ports : PathPorts) : Statement.AuthenticationPath :=
  ⟨ports.siblings.map (readHash get), (fromBits fun i : Fin 29 => ports.positions[i].read get).toFin⟩

def PathPorts.Valid (ports : PathPorts) (get : Lookup) : Prop :=
  (∀ i : Fin 29, BitsValid get ports.siblings[i]) ∧ BitsValid get ports.positions ∧
    ports.enforce.Valid get

def PathPorts.InBounds (ports : PathPorts) (s : Build) : Prop :=
  (∀ i : Fin 29, BitsBounds s ports.siblings[i]) ∧ BitsBounds s ports.positions ∧
    ports.enforce.InBounds s

/-- The two clauses supplied by the path gadget, parameterized by the field
linear combination for the independently range-checked amount. -/
def PathPorts.Holds (ports : PathPorts) (get : Lookup) (anchor leaf : Vector Bit 256)
    (value : LC) : Prop :=
  ports.Valid get ∧
    (value.eval get ≠ 0 → ports.enforce.read get = true) ∧
    (ports.enforce.read get = true → (readPath get ports).root (readHash get leaf) = readHash get anchor)

/-- The independent membership and enforcement clauses under which the
witness-supplied path can be constructed. -/
def PathWitnessHolds (get : Lookup) (anchor leaf : Vector Bit 256) (value : LC)
    (path : Statement.AuthenticationPath) (enforce : Bool) : Prop :=
  (value.eval get ≠ 0 → enforce = true) ∧
    (enforce = true → path.root (readHash get leaf) = readHash get anchor)

@[simp] theorem readPath_sibling (get : Lookup) (ports : PathPorts) (i : Fin 29) :
    (readPath get ports).siblings[i] = readHash get ports.siblings[i] := by
  change (ports.siblings.map (readHash get))[i.val]'i.isLt = readHash get ports.siblings[i.val]
  rw [Vector.getElem_map]

@[simp] theorem readPath_position (get : Lookup) (ports : PathPorts) (i : Fin 29) :
    (readPath get ports).position.val.testBit i.val = ports.positions[i].read get := by
  change (fromBits fun j : Fin 29 => ports.positions[j].read get).toNat.testBit i.val = _
  rw [BitVec.testBit_toNat, fromBits_get]

end Zcash.Pools.Sprout.Circuit
