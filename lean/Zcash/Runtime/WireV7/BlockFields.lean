module

public import Zcash.Runtime.WireV7.Transport
public import Zcash.Transaction.V7.Envelope.Exec
public import Zcash.Transaction.V7.Envelope.Layout
public import Zcash.Transaction.V7.Envelope.Payload
public import Zcash.Transaction.V7.Envelope.Writer
public import Zcash.Transaction.V7.Transparent.Assembly
public import Zcash.Transaction.V7.Transparent.Sites
public import Zcash.Transaction.V7.Shielded.Assembly
public import Zcash.Transaction.V7.Shielded.Sites
public import Zcash.Runtime.Historical.Protocol

public section

namespace Zcash.Runtime.WireV7.BlockFields.Envelope
open Lean Zcash.Encoding.Fields Zcash.Transaction.V7.Envelope Zcash.Runtime.WireV7.Transport

private def valueJson (v : Value) : Json := Json.mkObj [
  ("header", toJson [dec v.header.word, dec v.header.group, dec v.header.branch, dec v.header.expiry]),
  ("deltas", toJson (v.deltas.map fun e => toJson [dec e.key.typeId, dec e.key.variant, signed e.body])),
  ("effects", toJson (v.effects.map fun e => toJson [dec e.key.typeId, dec e.key.variant, toJson (encodeHex e.body)])),
  ("auths", toJson (v.auths.map fun e => toJson [dec e.key.typeId, dec e.key.variant, toJson (encodeHex e.body)]))]

private def scope (v : View) (l : Located Span) : Json :=
  let exact : Cursor → Except DecodeError (Unit × Cursor) := fun c => do
    let (_, next) ← readBytes c.remaining c
    pure ((), next)
  let under : Cursor → Except DecodeError (Unit × Cursor) := fun c => .ok ((), c)
  let over : Cursor → Except DecodeError (Unit × Cursor) := fun c => do
    let (_, next) ← readLE (c.remaining + 1) c
    pure ((), next)
  let wrongSource : Cursor → Except DecodeError (Unit × Cursor) := fun c =>
    .ok ((), {c with bytes := ByteArray.empty, position := c.limit})
  let wrongLimit : Cursor → Except DecodeError (Unit × Cursor) := fun c =>
    .ok ((), {c with position := c.limit, limit := c.limit + 1})
  let c := payloadCursor v l
  Json.mkObj [("start", dec c.position), ("limit", dec c.limit),
    ("exact", toJson (runPayload v l exact).isOk), ("under", toJson (runPayload v l under).isOk),
    ("over", toJson (runPayload v l over).isOk),
    ("wrongSource", toJson (runPayload v l wrongSource).isOk),
    ("wrongLimit", toJson (runPayload v l wrongLimit).isOk)]

private def deltaRecord (i : Nat) (l : Located Int) : Json := Json.mkObj [
  ("ordinal", dec i), ("span", span ⟨l.start, l.valueSpan.stop⟩),
  ("typeSpan", span l.typeSpan), ("variantSpan", span l.variantSpan), ("valueSpan", span l.valueSpan)]

private def bundleRecord (v : View) (i : Nat) (l : Located Span) : Json := Json.mkObj [
  ("ordinal", dec i), ("span", span ⟨l.start, l.item.body.stop⟩),
  ("typeSpan", span l.typeSpan), ("variantSpan", span l.variantSpan),
  ("lengthSpan", span l.lengthSpan), ("payloadSpan", span l.item.body),
  ("length", dec (l.item.body.stop - l.item.body.start)), ("scope", scope v l)]

private def mapJson (v : View) (r : Role) (name : String) (rows : List Json) : Json := Json.mkObj [
  ("role", toJson name), ("span", span (v.mapSpan r)),
  ("countSpan", span (v.countSpan r)), ("records", toJson rows)]

private def joinJson (v : View) (t : Nat) : Json :=
  let j := v.join t
  Json.mkObj [("typeId", dec t), ("variant", optional dec j.variant),
    ("delta", optional (dec ∘ Prod.fst) j.delta),
    ("effect", optional (dec ∘ Prod.fst) j.effect),
    ("auth", optional (dec ∘ Prod.fst) j.auth), ("deltaValue", signed j.deltaValue)]

def success (v : View) (queries : List Nat) : List (String × Json) :=
  let value := v.materialize
  [("value", valueJson value), ("intrinsic", toJson (decide v.header.Intrinsic)),
   ("headerSpans", toJson (v.headerSpans.map span)),
   ("maps", toJson [mapJson v .delta "delta" (v.deltas.zipIdx.map fun (l, i) => deltaRecord i l),
     mapJson v .effect "effect" (v.effects.zipIdx.map fun (l, i) => bundleRecord v i l),
     mapJson v .auth "auth" (v.auths.zipIdx.map fun (l, i) => bundleRecord v i l)]),
   ("stop", dec v.stop), ("effectEnd", dec v.effectEnd),
   ("joins", toJson (queries.map (joinJson v))),
   ("reconstructed", match encode value with
     | .ok bytes => toJson (encodeHex bytes)
     | .error _ => Json.null)]

end Zcash.Runtime.WireV7.BlockFields.Envelope

namespace Zcash.Runtime.WireV7.BlockFields.Transparent
open Lean Zcash.Runtime.WireV7.Transport Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Transaction.V7.Transparent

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

def success (p : Projection) :=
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

end Zcash.Runtime.WireV7.BlockFields.Transparent

namespace Zcash.Runtime.WireV7.BlockFields.Shielded
open Lean Zcash.Runtime.WireV7.Transport Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Transaction.V7.Shielded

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

def success (p : Projection) (encoded : Option ByteArray) :=
  let r := p.remainder
  let c := p.envelope.cursor
  let rows := r.deltas.map (opaqueRow c.bytes "delta" (·.valueSpan.stop)) ++
    r.effects.map (opaqueRow c.bytes "effect" (·.item.body.stop)) ++
    r.auths.map (opaqueRow c.bytes "auth" (·.item.body.stop))
  Json.mkObj [("start", dec c.position), ("stop", dec p.envelope.stop),
    ("pools", toJson [sapling p, protocol p .orchard, protocol p .ironwood]),
    ("opaque", toJson rows), ("reconstructed", optional hex encoded)]

end Zcash.Runtime.WireV7.BlockFields.Shielded

namespace Zcash.Runtime.WireV7.BlockFields.Old
open Lean Zcash.Types Zcash.Validation.Historical

private def hashText (h : Hash32) : String := h.displayHex
private def hex (b : ByteArray) : String := Zcash.Runtime.WireV7.Transport.encodeHex b
private def outputJson (v : Output) : Json := Json.mkObj [("value", toJson v.value), ("scriptPubKey", toJson (hex v.scriptPubKey))]
private def inputJson (v : TxInput) : Json := Json.mkObj [("prevHash", toJson (hashText v.point.hash)),
  ("index", toJson v.point.index.toNat), ("sequence", toJson v.sequence), ("scriptSig", toJson (hex v.scriptSig))]
private def hashPair (v : Hash32 × Hash32) : Json := toJson #[hashText v.1, hashText v.2]
private def joinSplit (v : Zcash.Pools.Sprout.JoinSplit) : Json := Json.mkObj [
  ("vpubOld", toJson v.vpubOld), ("vpubNew", toJson v.vpubNew), ("anchor", toJson (hashText v.anchor)),
  ("nullifiers", hashPair v.nullifiers), ("commitments", hashPair v.commitments)]
private def saplingSpend (v : Zcash.Pools.Sapling.Spend) : Json := Json.mkObj [
  ("anchor", toJson (hashText v.anchor)), ("nullifier", toJson (hashText v.nullifier))]
private def actionBundle (v : Zcash.Pools.Orchard.Historical.Bundle) : Json := Json.mkObj [
  ("enableSpends", toJson v.enableSpends), ("enableOutputs", toJson v.enableOutputs),
  ("enableCrossAddress", toJson v.enableCrossAddress), ("valueBalance", toJson v.valueBalance),
  ("anchor", toJson (hashText v.anchor)), ("actions", toJson (v.actions.map fun a =>
    Json.mkObj [("nullifier", toJson (hashText a.nullifier)), ("commitment", toJson (hashText a.commitment))])),
  ("proofLength", toJson v.proofLength)]
private def optionField (key : String) (f : α → Json) : Option α → List (String × Json)
  | none => []
  | some v => [(key, f v)]

def transaction (v : Transaction) : Json := Json.mkObj ([
  ("hash", toJson (hashText v.hash)), ("version", toJson v.version), ("overwintered", toJson v.overwintered),
  ("versionGroupId", toJson v.versionGroupId), ("expiryHeight", toJson v.expiryHeight),
  ("rawSize", toJson v.rawSize), ("lockTime", toJson v.lockTime),
  ("inputs", toJson (v.inputs.map inputJson)), ("outputs", toJson (v.outputs.map outputJson)),
  ("joinSplits", toJson (v.joinSplits.map joinSplit)), ("saplingBalance", toJson v.saplingBalance),
  ("saplingSpends", toJson (v.saplingSpends.map saplingSpend)),
  ("saplingCommitments", toJson (v.saplingCommitments.map hashText))] ++
  optionField "consensusBranchId" toJson v.consensusBranchId ++
  optionField "authDigest" (toJson ∘ hashText) v.authDigest ++
  optionField "orchard" actionBundle v.orchard ++ optionField "ironwood" actionBundle v.ironwood)

end Zcash.Runtime.WireV7.BlockFields.Old
