module

public import Zcash.Experimental.NU8.Zip219.ModernSpec
public import Zcash.Transaction.V7.Shielded.Projection

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Encoding.Fields Zcash.Transaction.V7

def coinbase7 (v : Envelope.View) : Bool :=
  v.effects.any (fun e => e.item.key.typeId == 1)

def facts7 (v : Envelope.View) : Option SaplingEntry → Facts
  | none => ⟨7, v.header.branch, false, none, 0, 0, coinbase7 v, none⟩
  | some s => ⟨7, v.header.branch, true, s.owner.physical,
      s.body.effects.spends.length, s.body.effects.outputs.length, coinbase7 v, none⟩

def error7 : Shielded.Error → SourceError
  | .envelope e => if e.reason = "resourceRefused" then .resource else .malformed
  | .payload _ (.effect .resourceRefused) | .payload _ (.auth .resourceRefused) => .resource
  | _ => .malformed

def decode7 (c : Cursor) : Except SourceError Facts := do
  let (v, _) ← (Envelope.decodeExact c).mapError (fun e => error7 (.envelope e))
  -- The authoritative join covers the union, even a delta without a body.
  if (v.join 2).variant.all (· == 0) then
    let s ← (Shielded.select v 2 (Shielded.Sapling.decode c.remaining)).mapError error7
    return facts7 v s
  else .error .unsupportedSapling

end Zcash.Experimental.NU8.Zip219
