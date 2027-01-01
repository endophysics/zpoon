module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Residual
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Pools.Orchard.Statement Zcash.Types

/-- The selected original randomized key does not represent a nonidentity
    Pallas point. This includes a canonical identity encoding as well as a
    malformed point encoding, but not a failed key-reading service. -/
def Group.InvalidOriginalKey (g : Group p) (i : Nat) : Prop :=
  ∃ a, g.bundle.actions[i]? = some a ∧ ¬ ∃ rk, Point.Decodes a.effect.rk rk ∧ rk ≠ .identity

/-- The owner's key gate reads the same bytes as the source occurrence, not
    key data supplied by a successful residual or a service reply. -/
theorem Group.invalidOriginalKey_iff_member (g : Group p) (i : Nat) :
    g.InvalidOriginalKey i ↔ ∃ m, g.members[i]? = some m ∧ ¬ m.ActionKeyAdmitted := by
  simp only [Group.InvalidOriginalKey, g.member_at, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, original, invalid⟩
    exact ⟨_, ⟨a, original, rfl⟩, by
      simpa [Member.ActionKeyAdmitted, Member.ofAction, Zcash.Primitives.Pallas.decodeBytes,
        Hash32.ofWireBytes_toWireBytes, Zcash.Primitives.Pallas.decode_iff] using invalid⟩
  · rintro ⟨_, ⟨a, original, rfl⟩, invalid⟩
    exact ⟨a, original, by
      simpa [Member.ActionKeyAdmitted, Member.ofAction, Zcash.Primitives.Pallas.decodeBytes,
        Hash32.ofWireBytes_toWireBytes, Zcash.Primitives.Pallas.decode_iff] using invalid⟩

theorem Group.InvalidOriginalKey.member {g : Group p} {i : Nat} (bad : g.InvalidOriginalKey i) :
    ∃ m, g.members[i]? = some m ∧ ¬ m.ActionKeyAdmitted :=
  (g.invalidOriginalKey_iff_member i).mp bad

end Zcash.Experimental.NU8.Parallel.SpendBatch
