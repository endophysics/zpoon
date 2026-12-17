module

import Zcash.Runtime.WireV7.Transport
import Zcash.Transaction.V7.Shielded.Assembly
import Zcash.Transaction.V7.Shielded.Sites
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Transaction.V7.Shielded.Assembly
meta import Zcash.Transaction.V7.Shielded.Sites

namespace Zcash.Runtime.WireV7.ShieldedProbe
open Lean Transport Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Transaction.V7.Shielded

private def hex (b : ByteArray) := toJson (encodeHex b)
private def field (bytes : ByteArray) (s : Span) := toJson [dec s.start, dec s.stop, hex (s.extract bytes)]

private def scalar (start : Nat) (x : Zcash.Types.Hash32) :=
  toJson [dec start, dec (start + 32), hex (x.appendWireBytes .empty)]

private def count (bytes : ByteArray) (p k : Nat) := field bytes ⟨p, p + compactSizeWidth k⟩

private def spend (x : Zcash.Pools.Sapling.WireV5.Spend.View) :=
  let p := x.span.start
  toJson [span x.span, toJson [scalar p x.cv, scalar (p+32) x.nullifier, scalar (p+64) x.rk]]

private def output (bytes : ByteArray) (x : Zcash.Pools.Sapling.WireV5.Output.View) :=
  let p := x.span.start
  toJson [span x.span, toJson [scalar p x.cv, scalar (p+32) x.cmu, scalar (p+64) x.ephemeralKey,
    field bytes x.encCiphertextSpan, field bytes x.outCiphertextSpan]]

private def action (bytes : ByteArray) (x : Zcash.Pools.Orchard.WireV5.Action.View) :=
  let p := x.span.start
  toJson [span x.span, toJson [scalar p x.cv, scalar (p+32) x.nullifier, scalar (p+64) x.rk,
    scalar (p+96) x.cmx, scalar (p+128) x.ephemeralKey, field bytes x.encCiphertext, field bytes x.outCiphertext]]

private def site (u : UseSite) :=
  let bytes := u.owner.authCursor.bytes
  let r := u.record
  let role := match u.role with | .spend .. => "spend" | .action .. => "action" | .binding => "binding"
  Json.mkObj [("type", dec u.owner.key.typeId), ("variant", dec u.owner.key.variant),
    ("role", toJson role), ("index", optional dec u.role.index), ("context", optional hex u.context),
    ("record", span r.span), ("length", field bytes (lengthSpan r.info)), ("info", field bytes r.info),
    ("sighashVariant", optional (dec ∘ UInt8.toNat) u.variant), ("associatedData", field bytes r.associatedData),
    ("signature", field bytes r.signature), ("effect", span u.effect), ("proof", optional span u.proof)]

private def occurrence (x : Occurrence Span) :=
  toJson [dec x.1, span ⟨x.2.start, x.2.item.body.stop⟩, span x.2.lengthSpan, span x.2.item.body]

private def delta (x : Occurrence Int) :=
  toJson [dec x.1, span ⟨x.2.start, x.2.valueSpan.stop⟩, span x.2.valueSpan]

private def header (o : Owner) : List (String × Json) :=
  [("type", dec o.key.typeId), ("variant", dec o.key.variant), ("status", toJson "projected"),
   ("effect", occurrence o.effect), ("auth", occurrence o.auth), ("delta", optional delta o.delta),
   ("balance", signed o.balance)]

private def notSelected (v : Envelope.View) (t : Nat) :=
  let variant := (v.join t).variant
  Json.mkObj [("type", dec t), ("variant", optional dec variant),
    ("status", toJson (if variant.isSome then "opaque" else "absent"))]

private def sapling (p : Projection) : Json := Id.run do
  let some x := p.sapling | return notSelected p.envelope 2
  let b := x.owner.effectCursor.bytes
  let e := x.body.effects
  let a := x.body.auth
  let start := x.owner.effectCursor.position
  let mid := start + compactSizeWidth e.spends.length + 96 * e.spends.length
  return Json.mkObj (header x.owner ++ [("spendCount", count b start e.spends.length),
    ("outputCount", count b mid e.outputs.length), ("spends", toJson (e.spends.map spend)),
    ("outputs", toJson (e.outputs.map (output b))), ("anchor", optional (field b) a.anchor),
    ("spendProofs", toJson (a.spendProofs.map (field b))), ("outputProofs", toJson (a.outputProofs.map (field b))),
    ("signatures", toJson ((spendSites x).map site)), ("binding", site (saplingBinding x))])

private def protocol (p : Projection) (pool : Pool) : Json := Id.run do
  let some x := p.protocol pool | return notSelected p.envelope pool.typeId
  let c := x.owner.effectCursor
  let e := x.body.effects
  let a := x.body.auth
  let some flags := e.flags | return Json.null
  return Json.mkObj (header x.owner ++ [("actionCount", count c.bytes c.position e.actions.length),
    ("actions", toJson (e.actions.map (action c.bytes))), ("flags", field c.bytes ⟨c.limit-1,c.limit⟩),
    ("enableSpends", toJson (Protocol.enableSpends flags)), ("enableOutputs", toJson (Protocol.enableOutputs flags)),
    ("enableCrossAddress", toJson (Protocol.enableCrossAddress flags)), ("anchor", field c.bytes a.anchor),
    ("proofSize", field c.bytes (lengthSpan a.proof)), ("proof", field c.bytes a.proof),
    ("signatures", toJson ((actionSites x).map site)), ("binding", site (protocolBinding x))])

private def opaqueRow {α} (b : ByteArray) (role : String) (stop : Envelope.Located α → Nat)
    (x : Occurrence α) := toJson [toJson role, dec x.1, dec x.2.item.key.typeId,
      dec x.2.item.key.variant, field b ⟨x.2.start, stop x.2⟩]

private def success (p : Projection) (encoded : Option ByteArray) :=
  let r := p.remainder
  let c := p.envelope.cursor
  let rows := r.deltas.map (opaqueRow c.bytes "delta" (·.valueSpan.stop)) ++
    r.effects.map (opaqueRow c.bytes "effect" (·.item.body.stop)) ++
    r.auths.map (opaqueRow c.bytes "auth" (·.item.body.stop))
  Json.mkObj [("start", dec c.position), ("stop", dec p.envelope.stop),
    ("pools", toJson [sapling p, protocol p .orchard, protocol p .ironwood]),
    ("opaque", toJson rows), ("reconstructed", optional hex encoded)]

private def failure (c : Cursor) (err : Shielded.Error) :=
  let (t, stage, reason) := match err with
    | .envelope e => (Json.null, "envelope", e.reason)
    | .missingCounterpart t => (dec t, "pair", "missingCounterpart")
    | .payload t (.effect e) => (dec t, "effect", (Envelope.fieldError c e).reason)
    | .payload t (.auth e) => (dec t, "auth", (Envelope.fieldError c e).reason)
    | .payload t .empty => (dec t, "shape", "empty")
    | .payload t .flags => (dec t, "shape", "flags")
    | .payload t .proofSize => (dec t, "shape", "proofSize")
  Json.mkObj [("error", toJson reason), ("stage", toJson stage), ("pool", t)]

private def evaluate (j : Json) : Except String Json := do
  let b ← j.getObjVal? "budget"
  let budget : Budget := ⟨⟨← fieldNat b "perMap", ← fieldNat b "entries",
    ← fieldNat b "payload", ← fieldNat b "totalPayload"⟩, ← fieldNat b "items"⟩
  let c : Cursor := ⟨← decodeHex (← j.getObjVal? "bytes"), ← fieldNat j "start", ← fieldNat j "limit"⟩
  return match decodeWithBudget budget c with
    | .error e => failure c e
    | .ok p => success p p.reassemble

def run : IO Unit := runBatch evaluate
end Zcash.Runtime.WireV7.ShieldedProbe

public def main : IO Unit := Zcash.Runtime.WireV7.ShieldedProbe.run
