module

import Lean
import Zcash.Pools.Sapling.NoteTree.Compression
meta import Zcash.Pools.Sapling.NoteTree.Compression

open Lean (Json toJson)
open Zcash.Pools.Sapling.NoteTree

/-- Fixed literal inputs; the independent expectation is not derived from this witness. -/
public def main : IO Unit := do
  let left : Node := ⟨2, by decide⟩
  let right : Node := ⟨3, by decide⟩
  let level : Level := ⟨1, by decide⟩
  let h : Layer := ⟨30, by decide⟩
  let source := (sourceMessage h left right).map fun bit => if bit then (1 : Nat) else 0
  let packed := (packedMessage level left right).data.toList.map UInt8.toNat
  IO.println (Json.mkObj [("source", toJson source), ("packed", toJson packed),
    ("uncommitted", toJson uncommitted.val)]).compress
