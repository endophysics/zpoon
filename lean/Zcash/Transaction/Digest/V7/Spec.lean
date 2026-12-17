module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.Digest.V7.Plan
public import Zcash.Transaction.Digest.V5.Tree

@[expose] public section

namespace Zcash.Transaction.Digest.V7.Meaning
open Zcash.Transaction.V7 Zcash.Encoding.Fields Zcash.Pools Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5 (domain branchDomain)

/-! ZIP 248 at fe4349d6. These equations specify the complete tree, not just
its value under a hash. The shared vocabulary is byte strings, the established
low-level LE/CompactSize encodings, domain widths, and the message grammar.
No decoder, digest builder, request scheduler or hash implementation is used. -/

def le (n x : Nat) := appendLE .empty n x
def signed (x : Int) := le 8 (x % 2^64).toNat
def cs (x : Nat) := appendCompactSize64 .empty x
def sized (b : ByteArray) := cs b.size ++ b
def tag (k : Envelope.Key) := cs k.typeId ++ cs k.variant

def each (f : α → ByteArray) : List α → ByteArray
  | [] => .empty
  | a :: as => f a ++ each f as

def counted (f : α → ByteArray) (xs : List α) := cs xs.length ++ each f xs

def header (h : Envelope.Header) := le 4 h.word ++ le 4 h.group ++ le 4 h.branch ++ le 4 h.expiry

def deltas (xs : List (Envelope.Entry Int)) := each (fun d => tag d.key ++ signed d.body) xs

def point (x : Transparent.Input) :=
  x.previousOutput.hash.toWireBytes ++ le 4 x.previousOutput.index.toNat

def pq (o : Transparent.PQOutput) :=
  signed o.value ++ le 1 o.format.toNat ++ le 1 o.scheme.toNat ++ o.commitment.toWireBytes

def transparent (t : TransparentFields) : Message :=
  .hash .transparent (domain "ZTxIdTranspaH_v7") <|
    .cat (.hash .prevouts (domain "ZTxIdPrevoutHash") (.bytes (each point t.inputs))) <|
    .cat (.hash .sequence (domain "ZTxIdSequencHash") (.bytes (each (fun x => le 4 x.sequence.toNat) t.inputs))) <|
    .cat (.hash .outputs (domain "ZTxIdOutputsHash")
      (.bytes (each (fun o => signed o.value ++ sized o.scriptPubKey) t.outputs))) <|
    .cat (.hash .pqEffects (domain "ZTxIdPqTrnspHash")
      (.bytes (counted (fun i => point i ++ le 4 i.sequence.toNat) t.pqInputs ++ counted pq t.pqOutputs)))
      (.bytes (t.lockTime.elim .empty fun w => le 4 w.toNat))

def coinbase (c : CoinbaseFields) :=
  le 4 c.height ++ le 8 c.subsidy.toNat ++
  counted (fun d => cs d.1 ++ le 8 d.2.toNat) c.deposits ++ sized c.minerData ++
  counted (fun s => le 1 s.1 ++ le 1 s.2) c.signals ++ c.pollDigest.getD .empty

def spends (xs : List Sapling.WireV5.Spend.Value) : Message :=
  .hash .spends (domain "ZTxIdSSpendsHash") <|
    if xs = [] then .bytes .empty else
    .cat (.hash .spendCompact (domain "ZTxIdSSpendCHash") (.bytes (each (fun s => s.nullifier.toWireBytes) xs)))
      (.hash .spendNoncompact (domain "ZTxIdSSpendNH_v6")
        (.bytes (each (fun s => s.cv.toWireBytes ++ s.rk.toWireBytes) xs)))

def outputs (xs : List Sapling.WireV5.Output.Value) : Message :=
  .hash .saplingOutputs (domain "ZTxIdSOutputHash") <|
    if xs = [] then .bytes .empty else
    .cat (.hash .outputCompact (domain "ZTxIdSOutC__Hash") (.bytes (each (fun o =>
      o.cmu.toWireBytes ++ o.ephemeralKey.toWireBytes ++ o.encCiphertext.extract 0 52) xs))) <|
    .cat (.hash .outputMemos (domain "ZTxIdSOutM__Hash") (.bytes (each (fun o => o.encCiphertext.extract 52 564) xs)))
      (.hash .outputNoncompact (domain "ZTxIdSOutN__Hash") (.bytes (each (fun o =>
        o.cv.toWireBytes ++ o.encCiphertext.extract 564 580 ++ o.outCiphertext) xs)))

abbrev Action := Orchard.WireV5.Action.Value

def compact (a : Action) := a.nullifier.toWireBytes ++ a.cmx.toWireBytes ++
  a.ephemeralKey.toWireBytes ++ a.encCiphertext.extract 0 52

def noncompact (a : Action) := a.cv.toWireBytes ++ a.rk.toWireBytes ++
  a.encCiphertext.extract 564 580 ++ a.outCiphertext

def effect : Effect → Message
  | .transparent t => transparent t
  | .coinbase c => .hash .coinbase (domain "ZTxIdCoinbasHash") (.bytes (coinbase c))
  | .sapling ss os => .hash .sapling (domain "ZTxIdSaplingH_v7") (.cat (spends ss) (outputs os))
  | .protocol .orchard as flags => .hash .orchard (domain "ZTxIdOrchardH_v7") <|
    .cat (.hash .orchardCompact (domain "ZTxIdOrcActCHash") (.bytes (each compact as))) <|
    .cat (.hash .orchardMemos (domain "ZTxIdOrcActMHash") (.bytes (each (fun a => a.encCiphertext.extract 52 564) as))) <|
    .cat (.hash .orchardNoncompact (domain "ZTxIdOrcActNHash") (.bytes (each noncompact as)))
      (.bytes (le 1 flags.toNat))
  | .protocol .ironwood as flags => .hash .ironwood (domain "ZTxIdIronwd_Hash") <|
    .cat (.hash .ironwoodCompact (domain "ZTxIdIrnActCH_v6") (.bytes (each compact as))) <|
    .cat (.hash .ironwoodMemos (domain "ZTxIdIrnActMH_v6") (.bytes (each (fun a => a.encCiphertext.extract 52 564) as))) <|
    .cat (.hash .ironwoodNoncompact (domain "ZTxIdIrnActNH_v6") (.bytes (each noncompact as)))
      (.bytes (le 1 flags.toNat))

def record (a : Transparent.AuthValue) := sized a.info ++ sized a.scriptSig
def signature (s : Shielded.SignatureValue) := sized s.info ++ s.signature

def protocolAuth (a : Shielded.Protocol.Auth ByteArray) :=
  a.anchor ++ a.proof ++ each signature a.actionSigs ++ signature a.binding

def authorization : Authorization → Message
  | .transparent a => .hash .transparentAuth (domain "ZTxAuthTransH_v7")
    (.cat (.bytes (each record a.legacy)) (.hash .pqAuth (domain "ZTxAuthPqTrnHash") (.bytes (each record a.pq))))
  | .sapling a => .hash .saplingAuth (domain "ZTxAuthSapliH_v7")
    (.bytes (a.anchor.getD .empty ++ each id a.spendProofs ++ each signature a.spendSigs ++
      each id a.outputProofs ++ signature a.binding))
  | .protocol .orchard a => .hash .orchardAuth (domain "ZTxAuthOrchaH_v7") (.bytes (protocolAuth a))
  | .protocol .ironwood a => .hash .ironwoodAuth (domain "ZTxAuthIrnwdHash") (.bytes (protocolAuth a))

/-- One complete tagged child per original entry. There is no map count,
opaque fallback, length, or record for a missing bundle. -/
def tagged (f : α → Message) : List (Envelope.Entry α) → Message
  | [] => .bytes .empty
  | x :: xs => .cat (.cat (.bytes (tag x.key)) (f x.body)) (tagged f xs)

def identityTree (e : Effects) : Root :=
  ⟨.txid, branchDomain "ZcashTxHash_" e.header.branch.toUInt32,
    .cat (.hash .header (domain "ZTxIdHeadersH_v7") (.bytes (header e.header))) <|
    .cat (.hash .deltas (domain "ZTxIdVPDeltaHash") (.bytes (deltas e.deltas)))
      (.hash .effects (domain "ZTxIdEffBnd_Hash") (tagged effect e.bundles))⟩

def authTree (branch : Nat) (as : List (Envelope.Entry Authorization)) : Root :=
  ⟨.auth, branchDomain "ZTxAuthHash_" branch.toUInt32,
    .hash .auths (domain "ZTxAuthBnd__Hash") (tagged authorization as)⟩

def amounts (c : Coins) := each (fun x => signed x.output.value) c.legacy
def scripts (c : Coins) := each (fun x => sized x.output.scriptPubKey) c.legacy
def pqSpent (c : Coins) := each (fun x => pq x.output) c.pq

def ordinal : Kind → Nat
  | .legacy => 0 | .pq => 1 | .spend => 2 | .action => 3 | .binding => 4

def request (s : SiteId) :=
  (s.key.typeId * 5 + ordinal s.kind) * 65537 + s.index.elim 0 Nat.succ

def signing (c : Coins) (sites : List Signing) : SignPlan :=
  ⟨⟨.amounts, domain "ZTxTrAmountsHash", .bytes (amounts c)⟩,
   ⟨.scripts, domain "ZTxTrScriptsHash", .bytes (scripts c)⟩,
   ⟨.pqSpent, domain "ZTxPqSpentOutHsh", .bytes (pqSpent c)⟩, domain "ZcashSigHash_v7_",
   sites.map fun s => ⟨request s.site.id, tag s.site.id.key ++ s.context⟩⟩

/-- The signer consumes raw digest bytes and both tags, not an auth root,
SIGHASH_ALL byte, metadata length, or a length around the context. -/
def preimage (hash : Interpretation) (txid : Digest) (c : Coins) (s : Signing) : ByteArray :=
  ByteArray.mk #[0] ++ txid.val ++ (hash (domain "ZTxTrAmountsHash") (amounts c)).val ++
    (hash (domain "ZTxTrScriptsHash") (scripts c)).val ++
    (hash (domain "ZTxPqSpentOutHsh") (pqSpent c)).val ++ tag s.site.id.key ++ s.context

structure Trees (f : Fields) (work : Option (Coins × List Signing)) (plan : Plan) : Prop where
  txid : plan.txid = identityTree f.effects
  auth : plan.auth = authTree f.effects.header.branch f.auths
  signatures : plan.signing = work.map (fun w => signing w.1 w.2)

end Zcash.Transaction.Digest.V7.Meaning
