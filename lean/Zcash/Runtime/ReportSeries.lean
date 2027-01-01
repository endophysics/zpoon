module

public import Zcash.Runtime.Report
import Zcash.Runtime.LegacyIdentity.Sha256

public section
namespace Zcash.Runtime.Report
open Lean
open Zcash.Runtime.LegacyIdentity (encodeHex)

/-- The deterministic part of a document. `later` suspends the rest of a
list or byte range; writing never constructs the tail or collects its bytes.
The effectful snapshot and file readers continue to use `Document`. -/
inductive Series where
  | empty
  | bytes (fragment : ByteArray)
  | seq (left right : Series)
  | later (next : Unit → Series)

namespace Series

def document : Series → Document
  | .empty => fun _ => pure ()
  | .bytes fragment => fun write => write fragment
  | .seq left right => fun write => left.document write >>= fun _ => right.document write
  | .later next => fun write => (next ()).document write

@[inline] def text (s : String) : Series := .bytes s.toUTF8

/-- Bounded scalar observations only. Lists, proofs and scripts instead
use `arrayList`, `arrayIndexed` and `hex`. -/
@[inline] def json (scalar : Json) : Series := text scalar.compress
@[inline] def value [ToJson α] (scalar : α) : Series := json (toJson scalar)

private def delimited (first : Bool) (x : Series) : Series :=
  if first then x else .seq (text ",") x

private def entries (render : α → Series) : List α → Bool → Series
  | [], _ => .empty
  | x :: xs, first => .seq (delimited first (render x)) (.later fun _ => entries render xs false)

def arrayList (xs : List α) (render : α → Series) : Series :=
  .seq (text "[") (.seq (.later fun _ => entries render xs true) (text "]"))

def object (fields : List (String × Series)) : Series :=
  .seq (text "{") (.seq (.later fun _ => entries
    (fun field => .seq (value field.1) (.seq (text ":") field.2)) fields true) (text "}"))

private def range (render : Nat → Series) : Nat → Nat → Series
  | 0, _ => .empty
  | n+1, i => .seq (render i) (.later fun _ => range render n (i+1))

private def indexed {n : Nat} (render : Fin n → Series) : (count start : Nat) → start + count ≤ n → Series
  | 0, _, _ => .empty
  | k+1, i, bound => .seq (delimited (i == 0) (render ⟨i, by omega⟩))
      (.later fun _ => indexed render k (i+1) (by omega))

def arrayIndexed (n : Nat) (render : Fin n → Series) : Series :=
  .seq (text "[") (.seq (.later fun _ => indexed render n 0 (by omega)) (text "]"))

def hex (data : ByteArray) : Series :=
  let piece := fun i => text (encodeHex (data.extract (i * 256) ((i + 1) * 256)))
  .seq (text "\"") (.seq (.later fun _ => range piece ((data.size + 255) / 256) 0) (text "\""))

end Series
end Zcash.Runtime.Report
