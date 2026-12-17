module

public import Zcash.Pools.Sapling.NoteTree.CodecProofs

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree.Codec

open Zcash.Pools.Orchard.NoteTree (Tip Frontier capacity)

/-- The writer removes a suffix, never an interior absent parent. -/
theorem slots_shortest_decomposition (tip : Tip Node (h + 1)) :
    slots tip = shortestSlots tip ++ ((slots tip).reverse.takeWhile Option.isNone).reverse := by
  unfold shortestSlots
  calc
    slots tip = (slots tip).reverse.reverse := (List.reverse_reverse _).symm
    _ = (((slots tip).reverse.takeWhile Option.isNone) ++
          ((slots tip).reverse.dropWhile Option.isNone)).reverse :=
      congrArg List.reverse (List.takeWhile_append_dropWhile
        (p := Option.isNone) (l := (slots tip).reverse)).symm
    _ = _ := List.reverse_append

/-- Every omitted parent is absent. -/
theorem shortest_omitted_absent (tip : Tip Node (h + 1)) :
    (((slots tip).reverse.takeWhile Option.isNone).reverse).all Option.isNone = true := by
  simp

/-- Each emitted parent slot represents exactly its associated position bit. -/
theorem shortestSlots_position (tip : Tip Node (h + 1)) (i : Nat)
    (bound : i < (shortestSlots tip).length) :
    ((shortestSlots tip)[i]?).join.isSome = tip.position.testBit (i + 1) := by
  have full : i < h := Nat.lt_of_lt_of_le bound (shortestSlots_length tip)
  have pos := slots_position tip i full
  rw [slots_shortest_decomposition, List.getElem?_append_left bound] at pos
  exact pos


end Zcash.Pools.Sapling.NoteTree.Codec
