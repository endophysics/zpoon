module

public import Zcash.Transaction.V7.Shielded.Projection
public import Zcash.Transaction.V7.Shielded.Writer
public import Zcash.Transaction.V7.Envelope.Writer

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

structure Materialized (α : Type) where
  physicalDelta : Option Int
  body : α

def Owned.materialize {α β} (mat : ByteArray → ByteArray → α → β) (x : Owned α) : Materialized β :=
  ⟨x.owner.physical, mat x.owner.effectCursor.bytes x.owner.authCursor.bytes x.body⟩

namespace Assembly

/-- Freshly encoded pairs, never slices of known payloads. -/
structure Written where
  sapling : Option Payloads
  orchard : Option Payloads
  ironwood : Option Payloads

def writePair {α β} (mat : ByteArray → ByteArray → α → β)
    (encode : β → Except DecodeError Payloads) (x : Option (Owned α)) : Option Payloads :=
  x.bind fun a => (encode (a.materialize mat).body).toOption

def writeAll (p : Projection) : Written :=
  ⟨writePair Sapling.View.materialize Sapling.encode p.sapling,
   writePair Protocol.View.materialize (Protocol.encode .orchard) p.orchard,
   writePair Protocol.View.materialize (Protocol.encode .ironwood) p.ironwood⟩

def Written.get (w : Written) (t : Nat) : Option Payloads :=
  if t = 2 then w.sapling else if t = 3 then w.orchard else if t = 4 then w.ironwood else none

def rebuild (w : Written) (bytes : ByteArray) (pick : Payloads → ByteArray)
    (x : Envelope.Located Span) : Option (Envelope.Entry ByteArray) :=
  if Understood x.item.key then
    (w.get x.item.key.typeId).map fun b => ⟨x.item.key, pick b⟩
  else some (Envelope.materializeBundle bytes x)

end Assembly
open Assembly

/-- Replay a result of `decodeWithBudget`, not a writer for fabricated views.
Only unsupported entries read their entire payload from the backing buffer.
The original ordered delta map retains physical absence and all signed values. -/
def Projection.reassemble (p : Projection) : Option ByteArray := do
  let v := p.envelope
  let w := writeAll p
  let es ← v.effects.mapM (rebuild w v.cursor.bytes Payloads.effect)
  let as_ ← v.auths.mapM (rebuild w v.cursor.bytes Payloads.auth)
  (Envelope.encode ⟨v.header, v.deltas.map Envelope.Located.item, es, as_⟩).toOption

end Zcash.Transaction.V7.Shielded
