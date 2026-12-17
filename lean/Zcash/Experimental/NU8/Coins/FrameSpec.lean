module

public import Zcash.Experimental.NU8.Coins.Types
public import Zcash.Encoding.Fields.LittleEndian
public import Zcash.Transaction.Identity.V5.Spec
public import Zcash.Transaction.Identity.V6.Spec
public import Zcash.Primitives.Blake2b256.Model

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives.Blake2b256

/-- The version word dispatches the V7 envelope before parsing its payload. -/
def modernFrameAt (c : Cursor) : Bool :=
  decide (c.Valid ∧ 4 ≤ c.remaining ∧ littleEndianValue c.bytes c.position 4 = 0x80000007)

def digestPoint (d : Digest) : Hash32 := Hash32.ofWireBytes32 d.val d.property

/-- Exact old source and independent identity meaning; the interval is the
entire bounded cursor, and the selected component epoch is not inferred from it. -/
inductive OriginalOld (p : Parameters) (x : Occurrence) : Frame → Prop where
  | v5 (v : Zcash.Transaction.V5.View) (id : Zcash.Transaction.Identity.V5.TxId)
      (marker : modernFrameAt x.source = false) (budget : x.source.remaining ≤ p.budget)
      (selection : x.selection = .all) (epoch : p.epoch ≠ 0)
      (branch : v.branchId.toNat = p.epoch)
      (source : Zcash.Transaction.Identity.V5.ExactDigest Model.hash x.source id v) :
      OriginalOld p x ⟨x, digestPoint id.raw,
        .old (.v5 (Zcash.Validation.Historical.V5Projection.fields v))⟩
  | v6 (v : Zcash.Transaction.V6.View) (id : Zcash.Transaction.Identity.V6.TxId)
      (marker : modernFrameAt x.source = false) (budget : x.source.remaining ≤ p.budget)
      (selection : x.selection = .all) (epoch : p.epoch ≠ 0)
      (branch : v.branchId.toNat = p.epoch)
      (earlier : ¬ ∃ v5, Zcash.Transaction.V5.ViewWireSpec x.source v5
        { x.source with position := x.source.limit })
      (source : Zcash.Transaction.Identity.V6.ExactDigest Model.hash x.source id v) :
      OriginalOld p x ⟨x, digestPoint id.raw,
        .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v))⟩

end Zcash.Experimental.NU8.Coins
