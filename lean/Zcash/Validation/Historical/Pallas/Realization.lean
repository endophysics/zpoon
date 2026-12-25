module

public import Zcash.Validation.Historical.Pallas.Interface
public import Zcash.Primitives.Pallas

public section

namespace Zcash.Validation.Historical.Pallas

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization
open Zcash.Primitives.Pallas

@[expose]
def decoder : PointDecoder := fun word => .ok (decode word)

theorem faithful : FaithfulPointDecoder decoder := by
  intro word p
  simp only [decoder, Except.ok.injEq, decode_iff]

theorem refused (word : Hash32) :
    decoder word = .ok none ↔ ¬ ∃ p, Point.Decodes word p := by
  simp only [decoder, Except.ok.injEq, decode_none_iff]

@[expose]
def realization : Realization := ⟨group, decoder, faithful, laws⟩

end Zcash.Validation.Historical.Pallas
