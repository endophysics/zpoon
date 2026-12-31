module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.Digest.V7.Plan
public import Zcash.Transaction.Digest.V5.Tree
public import Zcash.Encoding.Fields.CompositionExec

@[expose] public section

namespace Zcash.Transaction.Digest.V7.Build
open Zcash.Transaction.V7 Zcash.Encoding.Fields Zcash.Pools Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5 (domain branchDomain)

/-- Accumulate contributions directly in source order. -/
def collect (xs : List α) (put : α → ByteArray) : ByteArray :=
  xs.foldl (fun out x => out.fastAppend (put x)) .empty

def count (n : Nat) := appendCompactSize64 .empty n
def word (x : Nat) := appendLE .empty 4 x
def amount (x : Int) := appendI64 .empty x
def frame (x : ByteArray) := count x.size ++ x
def key (k : Envelope.Key) := count k.typeId ++ count k.variant

def leaf (r : Role) (p : Personalization) (b : ByteArray) : Message := .hash r p (.bytes b)

def outpoint (x : Transparent.Input) := x.previousOutput.hash.toWireBytes ++ word x.previousOutput.index.toNat

def pqOutput (o : Transparent.PQOutput) :=
  amount o.value ++ appendLE .empty 1 o.format.toNat ++ appendLE .empty 1 o.scheme.toNat ++ o.commitment.toWireBytes

def pqEffects (t : TransparentFields) :=
  count t.pqInputs.length ++ collect t.pqInputs (fun i => outpoint i ++ word i.sequence.toNat) ++
    count t.pqOutputs.length ++ collect t.pqOutputs pqOutput

def transparent (t : TransparentFields) : Message :=
  let prev := leaf .prevouts (domain "ZTxIdPrevoutHash") (collect t.inputs outpoint)
  let seq := leaf .sequence (domain "ZTxIdSequencHash") (collect t.inputs fun i => word i.sequence.toNat)
  let outs := leaf .outputs (domain "ZTxIdOutputsHash") (collect t.outputs fun o => amount o.value ++ frame o.scriptPubKey)
  let pq := leaf .pqEffects (domain "ZTxIdPqTrnspHash") (pqEffects t)
  let lock := match t.lockTime with | none => ByteArray.empty | some t => word t.toNat
  .hash .transparent (domain "ZTxIdTranspaH_v7") (.cat prev (.cat seq (.cat outs (.cat pq (.bytes lock)))))

def coinbase (c : CoinbaseFields) :=
  let hdr := word c.height ++ appendLE .empty 8 c.subsidy.toNat
  let ds := count c.deposits.length ++ collect c.deposits (fun d => count d.1 ++ appendLE .empty 8 d.2.toNat)
  let ss := count c.signals.length ++ collect c.signals (fun s => appendLE .empty 1 s.1 ++ appendLE .empty 1 s.2)
  hdr ++ ds ++ frame c.minerData ++ ss ++ c.pollDigest.getD .empty

def spends (ss : List Sapling.WireV5.Spend.Value) : Message :=
  .hash .spends (domain "ZTxIdSSpendsHash") <|
    if ss.isEmpty then .bytes .empty else
    .cat (leaf .spendCompact (domain "ZTxIdSSpendCHash") (collect ss fun s => s.nullifier.toWireBytes))
      (leaf .spendNoncompact (domain "ZTxIdSSpendNH_v6") (collect ss fun s => s.cv.toWireBytes ++ s.rk.toWireBytes))

def outputs (os : List Sapling.WireV5.Output.Value) : Message :=
  .hash .saplingOutputs (domain "ZTxIdSOutputHash") <|
    if os.isEmpty then .bytes .empty else
    .cat (leaf .outputCompact (domain "ZTxIdSOutC__Hash") (collect os fun o =>
      o.cmu.toWireBytes ++ o.ephemeralKey.toWireBytes ++ o.encCiphertext.extract 0 52)) <|
    .cat (leaf .outputMemos (domain "ZTxIdSOutM__Hash") (collect os fun o => o.encCiphertext.extract 52 564))
      (leaf .outputNoncompact (domain "ZTxIdSOutN__Hash") (collect os fun o =>
        o.cv.toWireBytes ++ o.encCiphertext.extract 564 580 ++ o.outCiphertext))

def protocol (pool : Shielded.Pool) (xs : List Orchard.WireV5.Action.Value) (flags : UInt8) : Message :=
  let compact := collect xs fun a => a.nullifier.toWireBytes ++ a.cmx.toWireBytes ++
    a.ephemeralKey.toWireBytes ++ a.encCiphertext.extract 0 52
  let memos := collect xs fun a => a.encCiphertext.extract 52 564
  let rest := collect xs fun a => a.cv.toWireBytes ++ a.rk.toWireBytes ++
    a.encCiphertext.extract 564 580 ++ a.outCiphertext
  let tail := Message.bytes (appendLE .empty 1 flags.toNat)
  match pool with
  | .orchard => .hash .orchard (domain "ZTxIdOrchardH_v7") <|
    .cat (leaf .orchardCompact (domain "ZTxIdOrcActCHash") compact) <|
    .cat (leaf .orchardMemos (domain "ZTxIdOrcActMHash") memos)
      (.cat (leaf .orchardNoncompact (domain "ZTxIdOrcActNHash") rest) tail)
  | .ironwood => .hash .ironwood (domain "ZTxIdIronwd_Hash") <|
    .cat (leaf .ironwoodCompact (domain "ZTxIdIrnActCH_v6") compact) <|
    .cat (leaf .ironwoodMemos (domain "ZTxIdIrnActMH_v6") memos)
      (.cat (leaf .ironwoodNoncompact (domain "ZTxIdIrnActNH_v6") rest) tail)

def effect : Effect → Message
  | .transparent t => transparent t
  | .coinbase c => leaf .coinbase (domain "ZTxIdCoinbasHash") (coinbase c)
  | .sapling ss os => .hash .sapling (domain "ZTxIdSaplingH_v7") (.cat (spends ss) (outputs os))
  | .protocol p xs f => protocol p xs f

def script (r : Transparent.AuthValue) := frame r.info ++ frame r.scriptSig
def sig (r : Shielded.SignatureValue) := frame r.info ++ r.signature

def authorization : Authorization → Message
  | .transparent a =>
    let pq := leaf .pqAuth (domain "ZTxAuthPqTrnHash") (collect a.pq script)
    .hash .transparentAuth (domain "ZTxAuthTransH_v7") (.cat (.bytes (collect a.legacy script)) pq)
  | .sapling a =>
    let spendData := a.anchor.getD .empty ++ collect a.spendProofs id ++ collect a.spendSigs sig
    leaf .saplingAuth (domain "ZTxAuthSapliH_v7") (spendData ++ collect a.outputProofs id ++ sig a.binding)
  | .protocol p a =>
    let body := a.anchor ++ a.proof ++ collect a.actionSigs sig ++ sig a.binding
    match p with
    | .orchard => leaf .orchardAuth (domain "ZTxAuthOrchaH_v7") body
    | .ironwood => leaf .ironwoodAuth (domain "ZTxAuthIrnwdHash") body

def tagged (xs : List (Envelope.Entry α)) (child : α → Message) : Message :=
  xs.foldr (fun x rest => .cat (.cat (.bytes (key x.key)) (child x.body)) rest) (.bytes .empty)

def identity (e : Effects) : Root :=
  let h := e.header
  let hdr := leaf .header (domain "ZTxIdHeadersH_v7") (word h.word ++ word h.group ++ word h.branch ++ word h.expiry)
  let ds := leaf .deltas (domain "ZTxIdVPDeltaHash") (collect e.deltas fun d => key d.key ++ amount d.body)
  let map := Message.hash .effects (domain "ZTxIdEffBnd_Hash") (tagged e.bundles effect)
  ⟨.txid, branchDomain "ZcashTxHash_" h.branch.toUInt32, .cat hdr (.cat ds map)⟩

def auth (branch : Nat) (xs : List (Envelope.Entry Authorization)) : Root :=
  ⟨.auth, branchDomain "ZTxAuthHash_" branch.toUInt32,
    .hash .auths (domain "ZTxAuthBnd__Hash") (tagged xs authorization)⟩

def kindCode : Kind → Nat
  | .legacy => 0 | .pq => 1 | .spend => 2 | .action => 3 | .binding => 4

def suffixSize (s : Signing) : Nat :=
  compactSizeWidth s.site.id.key.typeId + compactSizeWidth s.site.id.key.variant + s.context.size

def suffix (s : Signing) : Suffix :=
  let site := s.site.id
  let request := (site.key.typeId * 5 + kindCode site.kind) * 65537 + site.index.elim 0 Nat.succ
  let taggedType := appendCompactSize64 (ByteArray.emptyWithCapacity (suffixSize s)) site.key.typeId
  ⟨request, (appendCompactSize64 taggedType site.key.variant).fastAppend s.context⟩

def sign (c : Coins) (sites : List Signing) : SignPlan :=
  let amounts := collect c.legacy fun x => amount x.output.value
  let scripts := varBytesVector c.legacy (·.output.scriptPubKey)
  let pq := collect c.pq fun x => pqOutput x.output
  ⟨⟨.amounts, domain "ZTxTrAmountsHash", .bytes amounts⟩,
   ⟨.scripts, domain "ZTxTrScriptsHash", .bytes scripts⟩,
   ⟨.pqSpent, domain "ZTxPqSpentOutHsh", .bytes pq⟩, domain "ZcashSigHash_v7_", sites.map suffix⟩

def plan (f : Fields) (work : Option (Coins × List Signing)) : Plan :=
  ⟨identity f.effects, auth f.effects.header.branch f.auths, work.map fun w => sign w.1 w.2⟩

end Zcash.Transaction.Digest.V7.Build
