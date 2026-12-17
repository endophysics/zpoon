module

public import Zcash.Commitments.AuthorizationMerkle.Spec

@[expose] public section

namespace Zcash.Commitments.HistoryAuthorization

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

/-- ZIP 244's block-header commitment personalization. -/
def personalization : Personalization :=
  ⟨ByteArray.mk #[0x5a, 0x63, 0x61, 0x73, 0x68, 0x42, 0x6c, 0x6f,
    0x63, 0x6b, 0x43, 0x6f, 0x6d, 0x6d, 0x69, 0x74], by decide⟩

/-- The exact raw parent-history, authorization-root, zero-terminator message.
The final zero is a protocol field, not an omitted optional value. -/
def Input (parent authorization : Hash32) : ByteArray :=
  parent.toWireBytes ++ authorization.toWireBytes ++ Hash32.zero.toWireBytes

/-- Independent source relation for the selected history-and-authorization
header commitment. -/
def Spec (hash : Interpretation) (parent authorization result : Hash32) : Prop :=
  result = Zcash.Commitments.AuthorizationMerkle.digestHash
    (hash personalization (Input parent authorization))

end Zcash.Commitments.HistoryAuthorization
