module

public import Tests.NU8Witness.Originals

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Primitives Zcash.Experimental.NU8.Acceptance
open Zcash.Commitments.History

def oldEpoch : Epoch := ⟨.v3, 0x77190ad9⟩
def oldLeaf : Node := sourceLeafFields
  ⟨498,498,bits,498,⟨saplingRoot,0⟩,some ⟨action.root,0⟩,some ⟨action.root,0⟩⟩ 17
def oldFrontier : Frontier := ⟨1,1,[⟨⟨0,0,0⟩,oldLeaf⟩]⟩
def firstLeaf : Node := sourceLeafFields
  ⟨headerId false,499,bits,499,⟨saplingRoot,0⟩,some ⟨action.root,0⟩,some ⟨action.root,0⟩⟩ 17
def firstFrontier : Frontier := ⟨1,1,[⟨⟨0,0,0⟩,firstLeaf⟩]⟩

end Tests.NU8Witness
