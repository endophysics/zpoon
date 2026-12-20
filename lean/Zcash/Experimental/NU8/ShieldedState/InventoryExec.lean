module

public import Zcash.Experimental.NU8.ShieldedState.Types

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState.Inventory

open Zcash.Types Zcash.Validation.Historical

inductive Error where
  | anchor (p : Pool)
  | duplicate (p : Pool)
  deriving DecidableEq, Repr

/-- Anchor membership uses the owning parent, never a candidate tree. -/
def checkAnchors (parent : NotePoolState) (keys : List Hash32) : Bool :=
  keys.all fun key => (parent.anchors[key]?).isSome

/-- A modern bundle always carries an anchor; Sapling requires one when it
contains spends. Absence of a bundle imposes no anchor obligation. -/
def anchorsPresent (p : Pool) (rows : List Events) : Bool :=
  rows.all fun row =>
    match row.bundle p with
    | none => true
    | some bundle =>
      match p with
      | .sapling => bundle.nullifiers.isEmpty || bundle.anchor.isSome
      | .orchard | .ironwood => bundle.anchor.isSome

/-- Ordered insertion retains all existing values and stores each new key as itself. -/
def insertFresh (table : HashSet) : List Hash32 → Option HashSet
  | [] => some table
  | key :: keys =>
      if (table[key]?).isSome then none
      else insertFresh (table.insert key key) keys

def keys (p : Pool) (rows : List Events) : List Hash32 :=
  (nullifiers p rows).map fun site => site.field.value

def checkedInsert (p : Pool) (table : HashSet) (ks : List Hash32) : Except Error HashSet :=
  match insertFresh table ks with
  | none => .error (.duplicate p)
  | some result => .ok result

def check (s : State) (rows : List Events) : Except Error (Triple HashSet) := do
  if !(anchorsPresent .sapling rows && checkAnchors s.sapling (anchors .sapling rows)) then throw (.anchor .sapling)
  if !(anchorsPresent .orchard rows && checkAnchors s.orchard (anchors .orchard rows)) then throw (.anchor .orchard)
  if !(anchorsPresent .ironwood rows && checkAnchors s.ironwood (anchors .ironwood rows)) then throw (.anchor .ironwood)
  let sapling ← checkedInsert .sapling s.sapling.nullifiers (keys .sapling rows)
  let orchard ← checkedInsert .orchard s.orchard.nullifiers (keys .orchard rows)
  let ironwood ← checkedInsert .ironwood s.ironwood.nullifiers (keys .ironwood rows)
  pure ⟨sapling, orchard, ironwood⟩

def register (parent : NotePoolState) (tree : TreeState) : HashSet :=
  parent.anchors.insert tree.root tree.root

end Zcash.Experimental.NU8.ShieldedState.Inventory
