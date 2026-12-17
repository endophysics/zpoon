module

public import Zcash.Pools.Sapling.Statement.Spec
public import Zcash.Pools.Orchard.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree

open Zcash.Pools.Orchard.NoteTree (interval)

/-- Canonical validator nodes are Jubjub base elements. The protocol's
255-bit input alphabet is larger; in particular this is not the Spend
circuit's path representation relation. -/
abbrev Node := Statement.BaseField

def depth : Nat := 32
abbrev Level := Fin depth
abbrev Layer := Fin depth

def layer (level : Level) : Layer :=
  ⟨depth - 1 - level.val, by have := level.isLt; unfold depth at *; omega⟩

def uncommitted : Node := ⟨1, by decide⟩
def domain : String := "Zcash_PH"

def leBits (width value : Nat) : List Bool :=
  List.ofFn fun i : Fin width => value.testBit i.val

/-- `saplingmerklecrh`, with layer zero at the root. The prefix and
children are bit strings, not three independently padded octet strings. -/
def sourceMessage (h : Layer) (left right : Node) : List Bool :=
  leBits 6 (depth - 1 - h.val) ++ leBits 255 left.val ++ leBits 255 right.val

/-- PedersenHashToPoint followed by ExtractJ. Truth at the prescribed
personalization and messages is a primitive premise, not a tree oracle. -/
abbrev Pedersen := String → List Bool → Node

def combine (pedersen : Pedersen) (level : Level) (left right : Node) : Node :=
  pedersen domain (sourceMessage (layer level) left right)

/-- Extend the height-indexed merge to Nat for the generic interval
recursion. Only the first 32 heights are used in a Sapling tree. -/
def referenceMerge (pedersen : Pedersen) (level : Nat) (left right : Node) : Node :=
  if h : level < depth then combine pedersen ⟨level, h⟩ left right else uncommitted

/-- Independent fixed-depth ordered tree, padded at all unoccupied positions.
The representation relation separately bounds the number of leaves. -/
def referenceRoot (pedersen : Pedersen) (leaves : List Node) : Node :=
  interval (referenceMerge pedersen) uncommitted depth leaves

end Zcash.Pools.Sapling.NoteTree
