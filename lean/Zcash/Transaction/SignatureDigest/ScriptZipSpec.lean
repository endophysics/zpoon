module

public import Zcash.Transaction.SignatureDigest.V3.Spec
public import Zcash.Transaction.SignatureDigest.V4.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.ScriptZip

open Zcash.Primitives.Blake2b256

/-- The original transaction view is retained rather than coerced to another format. -/
inductive View where
  | v3 (view : Zcash.Transaction.V3.View)
  | v4 (view : Zcash.Transaction.V4.View)

def View.Wire : View → Prop
  | .v3 view => Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next
  | .v4 view => Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next

def DigestSpec (hash : Interpretation) (view : View) (ctx : Context) (d : Digest) : Prop :=
  match view with
  | .v3 view => V3.DigestSpec hash view ctx d
  | .v4 view => V4.DigestSpec hash view ctx d

def ContextValid (view : View) (ctx : Context) : Prop :=
  match view with
  | .v3 view => V3.ContextValid view ctx
  | .v4 view => V4.ContextValid view ctx

end Zcash.Transaction.SignatureDigest.ScriptZip
