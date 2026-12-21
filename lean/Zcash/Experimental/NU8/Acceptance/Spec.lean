module

public import Zcash.Experimental.NU8.Policy.Spec
public import Zcash.Experimental.NU8.ShieldedState.Spec
public import Zcash.Experimental.NU8.Coins.InventorySpec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Network.Historical Zcash.Primitives
open Zcash.Validation.Historical (HeaderRecord SproutState NotePoolState PrefixEntry)

/-- The extension replaces the old table; it is not a second store beside it.
`entries` is the canonical ordered enumeration at a block boundary. Candidate
creator indices are local to the resolver and never cross that boundary. -/
structure State where
  profile : Profile
  height : Nat
  tip : Hash32
  chainWork : Nat
  headers : Array HeaderRecord
  entries : List (OutPoint × Coins.Coin)
  sprout : SproutState
  sapling : NotePoolState
  orchard : NotePoolState
  ironwood : NotePoolState
  history : Option Zcash.Commitments.Historical.History
  transparentValueBalance : Int
  deferredValueBalance : Int
  fdldf : Int
  nsmValueBalance : Int
  «prefix» : Std.TreeMap Nat PrefixEntry

/-- Source-only cut for the public catalog. This reads the original wire
window and the retained parent. The stronger `Source` additionally exposes
all resolved authorization, recovery, resource, effect and history witnesses. -/
def Recorded (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (stop : Option Nat) (source : Zcash.Encoding.Fields.Cursor) (after : State) : Prop :=
  ∃ (b : Block.Result) (ctx : Policy.Context) (xs : List Policy.Tx) (roots : Block.Checked),
    Policy.Conditions ⟨⟨before.profile,before.height,before.tip,before.history.map (·.root)⟩,stop⟩
      source b.view ctx xs ∧ Block.Commitments sha hash source b ∧
    Block.HeaderMatch hash ctx.block b roots ∧ (b.rows.map Block.Row.txid).Nodup ∧
    after.profile = before.profile ∧ after.height = before.height + 1 ∧ after.tip = b.headerId ∧
    after.sprout = before.sprout ∧ after.history.isSome = true ∧
    after.prefix = before.prefix.insert (before.height + 1) ⟨before.height + 1,b.headerId,b.fingerprint⟩

end Zcash.Experimental.NU8.Acceptance
