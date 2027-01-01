module

public import Zcash.Experimental.NU8.Policy.Types
public import Zcash.Experimental.NU8.Fees.ModernSpec
public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Transaction.V7 Zcash.Encoding.Fields

/-- Distinguish the non-normative illustrative pairs from completely unknown
identifiers. Neither counts as a registered, active bundle. -/
def knownKey (k : Envelope.Key) : Bool :=
  (k.typeId ≤ 6 && k.variant == 0) ||
  (k.typeId == 2 && k.variant == 1) ||
  (k.typeId == 3 && (k.variant == 1 || k.variant == 2)) ||
  (k.typeId == 4 && k.variant == 1)

def activeKey (k : Envelope.Key) : Bool := k.typeId ≤ 6 && k.variant == 0

def allKeys (v : Envelope.View) : List Envelope.Key :=
  Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths

def mapsAllowed (v : Envelope.View) : Bool :=
  v.effects.all (fun e => e.item.key.typeId ≤ 4) &&
  v.auths.all (fun e => e.item.key.typeId ≤ 4 && e.item.key.typeId != 1)

def companionsAllowed (v : Envelope.View) : Bool :=
  v.deltas.all (fun e => e.item.key.typeId > 4 || (v.join e.item.key.typeId).effect.isSome) &&
  v.auths.all (fun e => (v.join e.item.key.typeId).effect.isSome) &&
  [2, 3, 4].all (fun t => (v.join t).effect.isSome == (v.join t).auth.isSome)

def EnvelopeAllowed (v : Envelope.View) : Prop :=
  (allKeys v).all knownKey = true ∧ (allKeys v).all activeKey = true ∧
  mapsAllowed v = true ∧ companionsAllowed v = true

def present (v : Envelope.View) (t : Nat) : Bool := (v.join t).effect.isSome

def shieldedOwnerAllowed {α} (v : Envelope.View) (t : Nat)
    (x : Shielded.Owned α) : Bool :=
  decide (x.owner.envelope = v) &&
  decide ((v.join t).effect = some x.owner.effect) &&
  decide ((v.join t).auth = some x.owner.auth) &&
  decide ((v.join t).delta = x.owner.delta)

def typedAllowed (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  (present v.envelope 0 == v.transparent.isSome) &&
  (present v.envelope 1 == v.coinbase.isSome) &&
  (present v.envelope 2 == v.shielded.sapling.isSome) &&
  (present v.envelope 3 == v.shielded.orchard.isSome) &&
  (present v.envelope 4 == v.shielded.ironwood.isSome) &&
  decide (v.shielded.envelope = v.envelope) &&
  v.transparent.all (fun x => decide (x.owner.envelope = v.envelope) &&
    decide ((v.envelope.join 0).effect = some x.owner.effect) &&
    decide ((v.envelope.join 0).auth = x.owner.auth) &&
    decide ((v.envelope.join 0).delta = x.owner.delta) &&
    (x.body.auth.isSome == (x.body.effects.inputs.length + x.body.effects.pqInputs.length > 0)) &&
    x.body.auth.all (fun a => a.legacy.length == x.body.effects.inputs.length &&
      a.pq.length == x.body.effects.pqInputs.length)) &&
  v.shielded.sapling.all (shieldedOwnerAllowed v.envelope 2) &&
  v.shielded.orchard.all (shieldedOwnerAllowed v.envelope 3) &&
  v.shielded.ironwood.all (shieldedOwnerAllowed v.envelope 4)

def metadataSpan (bytes : ByteArray) (s : Span) : Bool :=
  s.length == 1 && byteAt bytes s.start == some 0

/-- Inspect records themselves, not a zip-based signature-site selection:
binding signatures and unused/extra records must not disappear. -/
def metadataAllowed (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  let bytes := v.envelope.cursor.bytes
  v.transparent.all (fun t => t.body.auth.all fun a =>
    a.legacy.all (fun r => metadataSpan bytes r.info) &&
    a.pq.all (fun r => metadataSpan bytes r.info)) &&
  v.shielded.sapling.all (fun s =>
    s.body.auth.spendSigs.all (fun r => metadataSpan bytes r.info) &&
    metadataSpan bytes s.body.auth.binding.info) &&
  v.shielded.orchard.all (fun s =>
    s.body.auth.actionSigs.all (fun r => metadataSpan bytes r.info) &&
    metadataSpan bytes s.body.auth.binding.info) &&
  v.shielded.ironwood.all (fun s =>
    s.body.auth.actionSigs.all (fun r => metadataSpan bytes r.info) &&
    metadataSpan bytes s.body.auth.binding.info)

/-- Metadata meaning at every serialized record, independent of site filters. -/
def MetadataRecord (bytes : ByteArray) (s : Span) : Prop :=
  s.length = 1 ∧ byteAt bytes s.start = some 0

def MetadataSource (v : Zcash.Transaction.Digest.V7.Joined) : Prop :=
  (∀ t, v.transparent = some t → ∀ a, t.body.auth = some a →
    (∀ r ∈ a.legacy, MetadataRecord v.envelope.cursor.bytes r.info) ∧
    (∀ r ∈ a.pq, MetadataRecord v.envelope.cursor.bytes r.info)) ∧
  (∀ s, v.shielded.sapling = some s →
    (∀ r ∈ s.body.auth.spendSigs, MetadataRecord v.envelope.cursor.bytes r.info) ∧
    MetadataRecord v.envelope.cursor.bytes s.body.auth.binding.info) ∧
  (∀ s, v.shielded.orchard = some s →
    (∀ r ∈ s.body.auth.actionSigs, MetadataRecord v.envelope.cursor.bytes r.info) ∧
    MetadataRecord v.envelope.cursor.bytes s.body.auth.binding.info) ∧
  (∀ s, v.shielded.ironwood = some s →
    (∀ r ∈ s.body.auth.actionSigs, MetadataRecord v.envelope.cursor.bytes r.info) ∧
    MetadataRecord v.envelope.cursor.bytes s.body.auth.binding.info)

/-- Bounds the encoded input script payload, not its CompactSize prefix. -/
def pqScriptSizeAllowed (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  v.transparent.all fun t => t.body.auth.all fun a =>
    a.pq.all fun r => r.scriptSig.length ≤ 174080

def pqOutputsAllowed (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  v.transparent.all fun t => t.body.effects.pqOutputs.all fun o =>
    o.data.format == 0 && o.data.scheme == 1

def protocolFlags (pool : Shielded.Pool) (x : Option (Shielded.Owned Shielded.Protocol.View)) : Bool :=
  x.all fun b => b.body.effects.flags.any fun f => decide (Shielded.Protocol.FlagsShape pool f) &&
    (Shielded.Protocol.enableSpends f || Shielded.Protocol.enableOutputs f)

def protocolLength (x : Option (Shielded.Owned Shielded.Protocol.View)) : Bool :=
  x.all fun b => b.body.auth.proof.length == Shielded.Protocol.proofSize b.body.effects.actions.length

def modernShape (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  let ins := v.transparent.elim 0 fun t => t.body.effects.inputs.length + t.body.effects.pqInputs.length
  let outs := v.transparent.elim 0 fun t => t.body.effects.outputs.length + t.body.effects.pqOutputs.length
  let s := v.shielded
  (ins > 0 || Fees.isCB7 v.envelope || s.sapling.any (fun x => !x.body.effects.spends.isEmpty) ||
    Fees.enabled Shielded.Protocol.enableSpends s.orchard || Fees.enabled Shielded.Protocol.enableSpends s.ironwood) &&
  (outs > 0 || s.sapling.any (fun x => !x.body.effects.outputs.isEmpty) ||
    Fees.enabled Shielded.Protocol.enableOutputs s.orchard || Fees.enabled Shielded.Protocol.enableOutputs s.ironwood ||
    Fees.delta v.envelope 6 < 0)

def balanceDirections (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  let p := v.shielded
  (Fees.ownedBalance p.sapling ≤ 0 || p.sapling.any (fun s => !s.body.effects.spends.isEmpty)) &&
  (Fees.ownedBalance p.sapling ≥ 0 || p.sapling.any (fun s => !s.body.effects.outputs.isEmpty)) &&
  (Fees.ownedBalance p.orchard ≤ 0 || Fees.enabled Shielded.Protocol.enableSpends p.orchard) &&
  (Fees.ownedBalance p.orchard ≥ 0 || Fees.enabled Shielded.Protocol.enableOutputs p.orchard) &&
  (Fees.ownedBalance p.ironwood ≤ 0 || Fees.enabled Shielded.Protocol.enableSpends p.ironwood) &&
  (Fees.ownedBalance p.ironwood ≥ 0 || Fees.enabled Shielded.Protocol.enableOutputs p.ironwood)

def modernCoinbase (v : Zcash.Transaction.Digest.V7.Joined) : Bool :=
  v.transparent.all (fun t => t.body.effects.inputs.isEmpty && t.body.effects.pqInputs.isEmpty) &&
  v.shielded.ironwood.all (fun x => x.body.effects.flags.all (fun f => !Shielded.Protocol.enableSpends f))

def oldCoinbaseShape (b : Fees.LegacyBody) : Bool :=
  match b.inputs with
  | [i] => i.point.isNull && 2 ≤ i.scriptSig.size && i.scriptSig.size ≤ 100
  | _ => false

def oldBip34 (h : Nat) (b : Fees.LegacyBody) : Bool :=
  match b.inputs with
  | [i] => Zcash.Validation.Historical.hasPrefix i.scriptSig (Zcash.Validation.Historical.bip34Prefix h)
  | _ => false

def oldSapling (b : Fees.LegacyBody) : Bool :=
  match b with
  | .v5 x => x.saplingBalance ≥ 0 && (!b.coinbase || x.sapling.outputs.isEmpty)
  | .v6 x => x.saplingBalance ≥ 0 && (!b.coinbase || x.sapling.outputs.isEmpty)

def oldOrchard (b : Fees.LegacyBody) : Bool :=
  match b with
  | .v5 x => x.orchardBundle.all (fun o => o.valueBalance ≥ 0) && (!b.coinbase || x.orchard.actions.isEmpty)
  | .v6 x => x.orchardBundle.all (fun o => o.valueBalance ≥ 0) && (!b.coinbase || x.orchard.actions.isEmpty)

def oldFlags (b : Fees.LegacyBody) : Bool :=
  match b with
  | .v5 x => x.orchardFlags.all (fun f => f.toNat < 4) &&
    x.orchardBundle.all (fun o => o.enableSpends || o.enableOutputs)
  | .v6 x => x.orchardFlags.all (fun f => f.toNat < 4) &&
    x.ironwoodFlags.all (fun f => f.toNat < 8) &&
    x.orchardBundle.all (fun o => o.enableSpends || o.enableOutputs) &&
    x.ironwoodBundle.all (fun o => o.enableSpends || o.enableOutputs)

def oldProofLengths (b : Fees.LegacyBody) : Bool :=
  match b with
  | .v5 x => x.orchardBundle.all (fun o => o.proofLength == Shielded.Protocol.proofSize o.actions.length)
  | .v6 x => x.orchardBundle.all (fun o => o.proofLength == Shielded.Protocol.proofSize o.actions.length) &&
    x.ironwoodBundle.all (fun o => o.proofLength == Shielded.Protocol.proofSize o.actions.length)

def oldShape (b : Fees.LegacyBody) : Bool :=
  match b with
  | .v5 x =>
    (!x.inputs.isEmpty || !x.sapling.spends.isEmpty || x.orchardEnableSpends == some true) &&
    (!x.outputs.isEmpty || !x.sapling.outputs.isEmpty || x.orchardEnableOutputs == some true)
  | .v6 x =>
    (!x.inputs.isEmpty || !x.sapling.spends.isEmpty || x.orchardBundle.any (·.enableSpends) || x.ironwoodBundle.any (·.enableSpends)) &&
    (!x.outputs.isEmpty || !x.sapling.outputs.isEmpty || x.orchardBundle.any (·.enableOutputs) || x.ironwoodBundle.any (·.enableOutputs))

inductive TxRule where
  | branch | format | registry | activation | map | companion | metadata | pqOutput
  | coinbase | bip34 | shape | sapling | orchard | flags | proofLength | height | pqScriptSize
  | nonfinal | coinbaseExpiry | expiry
  deriving DecidableEq, Repr

def TxRule.code : TxRule → String
  | .branch => "branch" | .format => "format" | .registry => "registry"
  | .activation => "activation" | .map => "map" | .companion => "companion"
  | .metadata => "metadata" | .pqOutput => "pqOutput" | .coinbase => "coinbase"
  | .bip34 => "bip34" | .shape => "shape" | .sapling => "sapling" | .orchard => "orchard"
  | .flags => "flags" | .proofLength => "proofLength" | .height => "height"
  | .pqScriptSize => "pqScriptSize" | .nonfinal => "nonfinal"
  | .coinbaseExpiry => "coinbaseExpiry" | .expiry => "expiry"

def AdmissionChecks (c : Context) (i : Nat) : Tx → List (TxRule × Bool)
  | .old b => [
      (.coinbase, b.coinbase == (i == 0)),
      (.coinbase, !b.coinbase || (oldCoinbaseShape b && b.noCoinbaseSpends)),
      (.bip34, !b.coinbase || oldBip34 c.height b),
      (.shape, oldShape b), (.sapling, oldSapling b),
      (.orchard, oldOrchard b), (.flags, oldFlags b), (.proofLength, oldProofLengths b)]
  | .v7 v => [
      (.registry, (allKeys v.envelope).all knownKey),
      (.activation, (allKeys v.envelope).all activeKey),
      (.map, mapsAllowed v.envelope), (.companion, companionsAllowed v.envelope),
      (.companion, typedAllowed v), (.metadata, metadataAllowed v),
      (.pqOutput, pqOutputsAllowed v),
      (.coinbase, Fees.isCB7 v.envelope == (i == 0)),
      (.height, v.coinbase.all (fun x => x.height == c.height)),
      (.coinbase, v.coinbase.all (fun x => decide (Coinbase.Shape c.profile.consensus.subsidy.maxMoney x))),
      (.coinbase, !Fees.isCB7 v.envelope || modernCoinbase v),
      (.flags, protocolFlags .orchard v.shielded.orchard && protocolFlags .ironwood v.shielded.ironwood),
      (.shape, modernShape v && balanceDirections v),
      (.sapling, Fees.ownedBalance v.shielded.sapling ≥ 0 &&
        (!Fees.isCB7 v.envelope || v.shielded.sapling.all
          (fun s => s.body.effects.spends.isEmpty && s.body.effects.outputs.isEmpty))),
      (.orchard, Fees.ownedBalance v.shielded.orchard ≥ 0 &&
        (!Fees.isCB7 v.envelope || v.shielded.orchard.isNone)),
      (.proofLength, protocolLength v.shielded.orchard && protocolLength v.shielded.ironwood),
      (.pqScriptSize, pqScriptSizeAllowed v)]

/-- Each named condition is available separately to downstream consumers. The
parser/source association of the typed projections remains a separate premise. -/
def Admitted (c : Context) (i : Nat) : Tx → Prop
  | .old b =>
      b.coinbase = (i == 0) ∧
      (!b.coinbase || (oldCoinbaseShape b && b.noCoinbaseSpends)) = true ∧
      (!b.coinbase || oldBip34 c.height b) = true ∧
      oldShape b = true ∧ oldSapling b = true ∧ oldOrchard b = true ∧
      oldFlags b = true ∧ oldProofLengths b = true
  | .v7 v =>
      EnvelopeAllowed v.envelope ∧ typedAllowed v = true ∧ MetadataSource v ∧
      pqOutputsAllowed v = true ∧ Fees.isCB7 v.envelope = (i == 0) ∧
      v.coinbase.all (fun x => x.height == c.height) = true ∧
      v.coinbase.all (fun x => decide (Coinbase.Shape c.profile.consensus.subsidy.maxMoney x)) = true ∧
      (!Fees.isCB7 v.envelope || modernCoinbase v) = true ∧
      (protocolFlags .orchard v.shielded.orchard && protocolFlags .ironwood v.shielded.ironwood) = true ∧
      (modernShape v && balanceDirections v) = true ∧
      (Fees.ownedBalance v.shielded.sapling ≥ 0 &&
        (!Fees.isCB7 v.envelope || v.shielded.sapling.all
          (fun s => s.body.effects.spends.isEmpty && s.body.effects.outputs.isEmpty))) = true ∧
      (Fees.ownedBalance v.shielded.orchard ≥ 0 &&
        (!Fees.isCB7 v.envelope || v.shielded.orchard.isNone)) = true ∧
      (protocolLength v.shielded.orchard && protocolLength v.shielded.ironwood) = true ∧
      pqScriptSizeAllowed v = true

end Zcash.Experimental.NU8.Policy
