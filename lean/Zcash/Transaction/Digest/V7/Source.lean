module

public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.V7.Transparent.Projection
public import Zcash.Transaction.V7.Shielded.Projection
public import Zcash.Transaction.V7.Coinbase.Raw

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Encoding.Fields

def effectSupported (k : Envelope.Key) : Bool :=
  k.variant == 0 && k.typeId ≤ 4

def authSupported (k : Envelope.Key) : Bool :=
  k.variant == 0 && decide (k.typeId ≤ 4 ∧ k.typeId ≠ 1)

def firstUnsupported {α} (supported : Envelope.Key → Bool)
    (xs : List (Envelope.Located α)) : Option Envelope.Key :=
  (xs.find? fun x => !(supported x.item.key)).map (·.item.key)

def checkSupported {α} (supported : Envelope.Key → Bool)
    (xs : List (Envelope.Located α)) : Except SourceError Unit :=
  match firstUnsupported supported xs with
  | none => .ok ()
  | some k => .error (.unsupported k)

def coinbase (v : Envelope.View) : Except SourceError (Option Coinbase.View) := do
  if (v.join 1).auth.isSome then throw .payload
  match (v.join 1).effect with
  | none => pure none
  | some (_, x) =>
    match Coinbase.decodeRaw (Envelope.payloadCursor v x) with
    | none => throw .payload
    | some body => pure (some body)

def transparent (cap : Nat) (v : Envelope.View) : Except SourceError (Option Transparent.Owned) := do
  let t ← (Transparent.select cap v).mapError (fun _ => .payload)
  match t with
  | .absent => pure none
  | .projected x => pure (some x)
  | .opaque _ => pure none

def TransparentSelection (v : Envelope.View) : Option Transparent.Owned → Prop
  | none => (v.join 0).variant ≠ some 0
  | some x => x.owner.Original v ∧ Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body

def CoinbaseSelection (v : Envelope.View) (x : Option Coinbase.View) : Prop :=
  (v.join 1).auth = none ∧
    match x with
    | none => (v.join 1).effect = none
    | some body => ∃ occurrence, (v.join 1).effect = some occurrence ∧
        Coinbase.RawSource (Envelope.payloadCursor v occurrence.2) body

/-- Exact source relations, not economic or contextual transaction validity. -/
structure Source (c : Cursor) (v : Joined) : Prop where
  envelope : ∃ n, Envelope.ViewWireSpec c v.envelope n ∧ n.position = c.limit
  supportedEffects : ∀ x ∈ v.envelope.effects, effectSupported x.item.key = true
  supportedAuths : ∀ x ∈ v.envelope.auths, authSupported x.item.key = true
  transparentSelection : TransparentSelection v.envelope v.transparent
  coinbaseSelection : CoinbaseSelection v.envelope v.coinbase
  shieldedEnvelope : v.shielded.envelope = v.envelope
  shielded : Shielded.Source c v.shielded

def Allowed (cap : Nat) (v : Joined) : Prop :=
  let c := v.envelope.cursor
  c.remaining ≤ cap ∧ (Envelope.Budget.forCursor c).Allows v.envelope ∧
  (v.transparent.elim 0 (fun x => x.body.effects.cost)) ≤ c.remaining ∧
  Shielded.cost Shielded.saplingCost v.shielded.sapling ≤ c.remaining ∧
  Shielded.cost Shielded.protocolCost v.shielded.orchard ≤ c.remaining ∧
  Shielded.cost Shielded.protocolCost v.shielded.ironwood ≤ c.remaining

theorem Source.transparent {c v} (h : Source c v) :
    ∀ x, v.transparent = some x →
      x.owner.Original v.envelope ∧ Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body := by
  intro x hx
  simpa [TransparentSelection, hx] using h.transparentSelection

/-- Parse one exact bounded transaction. Unsupported tags are checked before
any payload parser is invoked; unknown delta-only tags remain intact. -/
def decode (cap : Nat) (c : Cursor) : Except SourceError Joined := do
  if c.remaining > cap then throw .budget
  let (v, _) ← (Envelope.decodeExactWithBudget (.forCursor c) c).mapError (fun _ => .envelope)
  checkSupported effectSupported v.effects
  checkSupported authSupported v.auths
  let t ← transparent c.remaining v
  let cb ← coinbase v
  let s ← (Shielded.select v 2 (Shielded.Sapling.decode c.remaining)).mapError (fun _ => .payload)
  let o ← (Shielded.select v 3 (Shielded.Protocol.decode .orchard c.remaining)).mapError (fun _ => .payload)
  let i ← (Shielded.select v 4 (Shielded.Protocol.decode .ironwood c.remaining)).mapError (fun _ => .payload)
  pure ⟨v, t, cb, ⟨v, s, o, i⟩⟩

def transparentValue (x : Transparent.Owned) : Transparent.Value :=
  x.body.materialize x.owner.effectCursor.bytes (x.owner.authCursor.elim .empty Cursor.bytes)

def saplingValue (x : Shielded.Owned Shielded.Sapling.View) : Shielded.Sapling.Value :=
  x.body.materialize x.owner.effectCursor.bytes x.owner.authCursor.bytes

def protocolValue (x : Shielded.Owned Shielded.Protocol.View) : Shielded.Protocol.Value :=
  x.body.materialize x.owner.effectCursor.bytes x.owner.authCursor.bytes

def effectAt (v : Joined) (k : Envelope.Key) : Option Effect :=
  if k.variant ≠ 0 then none else
  match k.typeId with
  | 0 => v.transparent.map fun x =>
      let b := transparentValue x
      .transparent ⟨b.inputs, b.outputs, b.pqInputs, b.pqOutputs, b.lockTime⟩
  | 1 => v.coinbase.map fun x => .coinbase ⟨x.height, x.subsidy, x.deposits,
      x.minerData.extract v.envelope.cursor.bytes, x.signals,
      x.pollDigest.map (·.extract v.envelope.cursor.bytes)⟩
  | 2 => v.shielded.sapling.map fun x =>
      let b := saplingValue x
      .sapling b.spends b.outputs
  | 3 => v.shielded.orchard.map fun x =>
      let b := protocolValue x
      .protocol .orchard b.actions b.flags
  | 4 => v.shielded.ironwood.map fun x =>
      let b := protocolValue x
      .protocol .ironwood b.actions b.flags
  | _ => none

def authAt (v : Joined) (k : Envelope.Key) : Option Authorization :=
  if k.variant ≠ 0 then none else
  match k.typeId with
  | 0 => v.transparent.bind fun x => (transparentValue x).auth.map .transparent
  | 2 => v.shielded.sapling.map fun x => .sapling (saplingValue x).auth
  | 3 => v.shielded.orchard.map fun x => .protocol .orchard (protocolValue x).auth
  | 4 => v.shielded.ironwood.map fun x => .protocol .ironwood (protocolValue x).auth
  | _ => none

/-- Traverse the original map order and retain the original tags. -/
def fields (v : Joined) : Fields :=
  ⟨⟨v.envelope.header, v.envelope.deltas.map Envelope.Located.item,
      v.envelope.effects.filterMap fun x => (effectAt v x.item.key).map (⟨x.item.key, ·⟩)⟩,
    v.envelope.auths.filterMap fun x => (authAt v x.item.key).map (⟨x.item.key, ·⟩)⟩

end Zcash.Transaction.Digest.V7
