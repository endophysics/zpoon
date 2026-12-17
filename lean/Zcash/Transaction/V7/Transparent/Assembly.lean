module

public import Zcash.Transaction.V7.Transparent.Projection
public import Zcash.Transaction.V7.Transparent.Writer
public import Zcash.Transaction.V7.Envelope.Writer

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields

def Understood (k : Envelope.Key) : Prop := k.typeId = 0 ∧ k.variant = 0
instance (k : Envelope.Key) : Decidable (Understood k) := by unfold Understood; infer_instance

def opaqueEntries {α} (xs : List (Envelope.Located α)) : List (Occurrence α) :=
  xs.zipIdx.filterMap fun (x, i) => if Understood x.item.key then none else some (i,x)

/-- Deltas are never rewritten, including the selected type-0 delta. -/
def untouchedEntries {α} (xs : List (Envelope.Located α)) : List (Occurrence α) :=
  xs.zipIdx.map fun (x, i) => (i,x)

structure Remainder where
  deltas : List (Occurrence Int)
  effects : List (Occurrence Span)
  auths : List (Occurrence Span)

def Projection.remainder (p : Projection) : Remainder :=
  ⟨untouchedEntries p.envelope.deltas, opaqueEntries p.envelope.effects, opaqueEntries p.envelope.auths⟩

namespace Assembly

def written (p : Projection) : Option Payloads :=
  match p.selection with
  | .projected x => (encode (x.body.materialize x.owner.effectCursor.bytes
      (x.owner.authCursor.elim .empty Cursor.bytes))).toOption
  | _ => none

def rebuild (w : Option Payloads) (bytes : ByteArray) (pick : Payloads → Option ByteArray)
    (x : Envelope.Located Span) : Option (Envelope.Entry ByteArray) :=
  if Understood x.item.key then
    (w.bind pick).map fun b => ⟨x.item.key, b⟩
  else some (Envelope.materializeBundle bytes x)

end Assembly

def Projection.reassemble (p : Projection) : Option ByteArray := do
  let v := p.envelope
  let w := Assembly.written p
  let es ← v.effects.mapM (Assembly.rebuild w v.cursor.bytes (fun b => some b.effect))
  let as_ ← v.auths.mapM (Assembly.rebuild w v.cursor.bytes Payloads.auth)
  (Envelope.encode ⟨v.header, v.deltas.map Envelope.Located.item, es, as_⟩).toOption

end Zcash.Transaction.V7.Transparent
