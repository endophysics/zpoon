module

import Zcash.Runtime.WireV7.Transport
import Zcash.Transaction.V7.Transparent.Assembly
import Zcash.Transaction.V7.Transparent.Sites
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Transaction.V7.Transparent.Assembly
meta import Zcash.Transaction.V7.Transparent.Sites

namespace Zcash.Runtime.WireV7.TransparentProbe
open Lean Transport Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Transaction.V7.Transparent

private def hex (b : ByteArray) := toJson (encodeHex b)
private def field (b : ByteArray) (s : Span) := toJson [dec s.start, dec s.stop, hex (s.extract b)]
private def count (b : ByteArray) (p n : Nat) := field b ⟨p, p + compactSizeWidth n⟩
private def hashField (p : Nat) (x : Zcash.Types.Hash32) :=
  toJson [dec p, dec (p+32), hex x.toWireBytes]
private def occurrence (x : Occurrence Span) :=
  toJson [dec x.1, span ⟨x.2.start, x.2.item.body.stop⟩, span x.2.lengthSpan, span x.2.item.body]
private def delta (x : Occurrence Int) :=
  toJson [dec x.1, span ⟨x.2.start, x.2.valueSpan.stop⟩, span x.2.valueSpan]
private def numberField (b : ByteArray) (n : Nat) (s : Span) := toJson [dec n, field b s]
private def signedField (b : ByteArray) (n : Int) (s : Span) := toJson [signed n, field b s]

private def input (u : Site) :=
  let b := u.owner.effectCursor.bytes
  let ab := u.owner.envelope.cursor.bytes
  let p := u.input.start
  let x := u.input.data
  let r := u.record
  Json.mkObj [("kind", toJson (match u.kind with | .legacy => "legacy" | .pq => "pq")),
    ("index", dec u.index), ("span", span ⟨p,p+40⟩), ("hash", hashField p x.previousOutput.hash),
    ("prevoutIndex", numberField b x.previousOutput.index.toNat ⟨p+32,p+36⟩),
    ("sequence", numberField b x.sequence.toNat ⟨p+36,p+40⟩),
    ("auth", Json.mkObj [("span", span r.span), ("infoLength", field ab (lengthSpan r.info)),
      ("info", field ab r.info), ("variant", optional (dec ∘ UInt8.toNat) u.variant),
      ("associatedData", field ab u.associatedData), ("scriptLength", field ab (lengthSpan r.scriptSig)),
      ("scriptSig", field ab r.scriptSig)])]

private def output (b : ByteArray) (u : OutputSite) :=
  match u.output with
  | .legacy x =>
    let p := (lengthSpan x.scriptPubKey).start - 8
    Json.mkObj [("kind", toJson "legacy"), ("index", dec u.index), ("ordinal", dec u.ordinal),
      ("span", span ⟨p,x.scriptPubKey.stop⟩), ("value", signedField b x.value ⟨p,p+8⟩),
      ("scriptLength", field b (lengthSpan x.scriptPubKey)), ("scriptPubKey", field b x.scriptPubKey)]
  | .pq x =>
    let p := x.start
    Json.mkObj [("kind", toJson "pq"), ("index", dec u.index), ("ordinal", dec u.ordinal),
      ("span", span ⟨p,p+42⟩), ("value", signedField b x.data.value ⟨p,p+8⟩),
      ("format", numberField b x.data.format.toNat ⟨p+8,p+9⟩),
      ("scheme", numberField b x.data.scheme.toNat ⟨p+9,p+10⟩),
      ("commitment", hashField (p+10) x.data.commitment)]

private def projected (x : Owned) :=
  let o := x.owner
  let e := x.body.effects
  let b := o.effectCursor.bytes
  let p := o.effectCursor.position
  let p1 := p + compactSizeWidth e.inputs.length + 40 * e.inputs.length
  let p2 := p1 + compactSizeWidth e.outputs.length + e.outputs.foldl (fun n o => n + o.wireLength) 0
  let p3 := p2 + compactSizeWidth e.pqInputs.length + 40 * e.pqInputs.length
  let endOut := p3 + compactSizeWidth e.pqOutputs.length + 42 * e.pqOutputs.length
  let checks := localChecks x
  Json.mkObj [("type", dec 0), ("variant", dec 0), ("status", toJson "projected"),
    ("effect", occurrence o.effect), ("auth", optional occurrence o.auth),
    ("delta", optional delta o.delta), ("balance", signed o.balance), ("coinbase", toJson o.coinbase),
    ("counts", toJson [count b p e.inputs.length, count b p1 e.outputs.length,
      count b p2 e.pqInputs.length, count b p3 e.pqOutputs.length]),
    ("lockTime", optional (fun t => numberField b t.toNat ⟨endOut,endOut+4⟩) e.lockTime),
    ("inputs", toJson ((sites x .legacy).map input)), ("pqInputs", toJson ((sites x .pq).map input)),
    ("outputs", toJson ((outputs x).map (output b))),
    ("checks", Json.mkObj [("legacyValues", toJson checks.legacyValues),
      ("pqCreation", toJson checks.pqCreation), ("pqNonNull", toJson checks.pqNonNull),
      ("coinbaseInputs", toJson checks.coinbaseInputs), ("pqVariants", toJson checks.pqVariants),
      ("legacyVariants", toJson checks.legacyVariants)])]

private def opaqueRow {α} (b : ByteArray) (role : String) (stop : Envelope.Located α → Nat)
    (x : Occurrence α) := toJson [toJson role, dec x.1, dec x.2.item.key.typeId,
      dec x.2.item.key.variant, field b ⟨x.2.start, stop x.2⟩]

private def success (p : Projection) :=
  let r := p.remainder
  let c := p.envelope.cursor
  let rows := r.deltas.map (opaqueRow c.bytes "delta" (·.valueSpan.stop)) ++
    r.effects.map (opaqueRow c.bytes "effect" (·.item.body.stop)) ++
    r.auths.map (opaqueRow c.bytes "auth" (·.item.body.stop))
  let t := match p.selection with
    | .absent => Json.mkObj [("type", dec 0), ("variant", Json.null), ("status", toJson "absent")]
    | .opaque k => Json.mkObj [("type", dec 0), ("variant", dec k), ("status", toJson "opaque")]
    | .projected x => projected x
  Json.mkObj [("start", dec c.position), ("stop", dec p.envelope.stop), ("transparent", t),
    ("opaque", toJson rows), ("reconstructed", optional hex p.reassemble)]

private def failure (c : Cursor) (err : Error) :=
  let (stage, reason) := match err with
    | .envelope e => ("envelope", e.reason)
    | .missingEffect => ("pair", "missingEffect")
    | .payload (.effect e) => ("effect", (Envelope.fieldError c e).reason)
    | .payload (.auth e) => ("auth", (Envelope.fieldError c e).reason)
    | .payload .empty => ("shape", "empty")
    | .payload .missingAuth => ("pair", "missingAuth")
    | .payload .surplusAuth => ("pair", "surplusAuth")
  Json.mkObj [("stage", toJson stage), ("error", toJson reason)]

private def evaluate (j : Json) : Except String Json := do
  let b ← j.getObjVal? "budget"
  let budget : Budget := ⟨⟨← fieldNat b "perMap", ← fieldNat b "entries",
    ← fieldNat b "payload", ← fieldNat b "totalPayload"⟩, ← fieldNat b "items"⟩
  let c : Cursor := ⟨← decodeHex (← j.getObjVal? "bytes"), ← fieldNat j "start", ← fieldNat j "limit"⟩
  return match decodeWithBudget budget c with
    | .error e => failure c e
    | .ok p => success p

def run : IO Unit := runBatch evaluate
end Zcash.Runtime.WireV7.TransparentProbe

public def main : IO Unit := Zcash.Runtime.WireV7.TransparentProbe.run
