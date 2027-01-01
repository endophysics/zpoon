module

public import Zcash.Runtime.Report
public import Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.ScriptBackendSchema

public section
namespace Zcash.Runtime.Historical

open Lean Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script
open Zcash.Runtime.Report (Document array object value json hex)

namespace BranchProbe

private def legacyEntry (u : Utxo) : Document :=
  object [("hash",value u.point.hash.displayHex),("index",value u.point.index.toNat),
    ("value",value u.output.value),("scriptPubKey",hex u.output.scriptPubKey),
    ("originHeight",value u.originHeight),("coinbase",value u.coinbase),("originVersion",value u.originVersion)]

private def prefixEntry (e : PrefixEntry) : Document :=
  object [("height",value e.height),("blockHash",value e.blockHash.displayHex),
    ("rawSha256",value e.rawSha256.displayHex)]

private def pair (k v : Document) : Document := array fun emit => do emit k; emit v

private def inventory (m : HashSet) : Document := array fun emit => do
  for (k,v) in m do emit (pair (value k.displayHex) (value v.displayHex))

private def page (component : Protocol.SnapshotComponent) (ordinal : Nat) (entries : Document) : Document :=
  object [("schemaVersion",value Protocol.workerSchemaVersion),("outcome",value "snapshot_page"),
    ("component",value (Protocol.componentName component)),("ordinal",value ordinal),("entries",entries)]

private def pageCount (n : Nat) := (n + Protocol.snapshotPageEntries - 1) / Protocol.snapshotPageEntries

private def legacyPages (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit)
    (emit : Document → IO Unit) : IO Unit := do
  let r ← IO.mkRef ((0, #[]) : Nat × Array Utxo)
  coins fun (_,u) => do
    let (ordinal, items) ← r.swap (0, #[])
    let items := items.push u
    if items.size == Protocol.snapshotPageEntries then
      emit (page .utxos ordinal (array fun entry => do for item in items do entry (legacyEntry item)))
      r.set (ordinal + 1, #[])
    else r.set (ordinal, items)
  let (ordinal, items) ← r.get
  unless items.isEmpty do
    emit (page .utxos ordinal (array fun entry => do for item in items do entry (legacyEntry item)))

/-- The legacy snapshot keeps its original components, page ordinals and
entry order. Only the UTXO cursor uses a different representation: consume
the already ordered authoritative entries, not a reconstructed UTXO tree. -/
private def snapshot (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit) : Document := array fun emit => do
  emit (object [("schemaVersion",value Protocol.workerSchemaVersion),("outcome",value "snapshot_begin"),
    ("state",json (Protocol.snapshotMeta s)),("storedNsmValueBalance",value s.nsmValueBalance)])
  let components : List Protocol.SnapshotComponent := [.headers,.utxos,.sproutAnchors,.sproutNullifiers,
    .saplingAnchors,.saplingNullifiers,.historyPeaks,.prefix,.orchardAnchors,.orchardNullifiers,
    .ironwoodAnchors,.ironwoodNullifiers]
  for component in components do
    if component == .utxos then
      legacyPages coins emit
    else
      for ordinal in [:pageCount (Protocol.componentCount s component)] do
        let rows := Protocol.componentEntries s component (ordinal * Protocol.snapshotPageEntries)
        emit (page component ordinal (json (.arr rows)))
  let ending := Protocol.snapshotEnd s
  let counts := (ending.getObjVal? "counts").toOption.getD .null
  emit (json (ending.setObjVal! "counts" (counts.setObjVal! "utxos" (toJson coinCount))))

private def modern (s : State) : Document :=
  let pool (p : NotePoolState) := object [("active",value p.active),("root",value p.current.root.displayHex),
    ("frontier",hex p.current.frontier),("leafCount",value p.current.leafCount),("valueBalance",value p.valueBalance)]
  let maps : List (Protocol.SnapshotComponent × HashSet) := [(.orchardAnchors,s.orchard.anchors),
    (.orchardNullifiers,s.orchard.nullifiers),(.ironwoodAnchors,s.ironwood.anchors),
    (.ironwoodNullifiers,s.ironwood.nullifiers)]
  object [("schemaVersion",value Protocol.workerSchemaVersion),("height",value s.height),
    ("tip",value s.tip.displayHex),("profileSha256",value s.profile.profileSha256),
    ("pools",object [("orchard",pool s.orchard),("ironwood",pool s.ironwood)]),
    ("counts",object (maps.map fun (c,m) => (Protocol.componentName c, value m.size))),
    ("pages",array fun emit => do
      for (c,m) in maps do
        for ordinal in [:pageCount m.size] do
          let rows := Protocol.indexedPage (ordinal * Protocol.snapshotPageEntries) m.size fun index =>
            m.entryAtIdx? index |>.map Protocol.hashEntryJson
          emit (page c ordinal (json (.arr rows))))]

def historicalDocument (initial : State) (consensus : Json) (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit) : Document := fun write => do
  unless decide (s.profile = initial.profile) do throw (IO.userError "deployment changed")
  object [("snapshot",snapshot s coinCount coins),("modern",modern s),
    ("profile",object [("profileId",value s.profile.profileId),("profileSha256",value s.profile.profileSha256),
      ("zebraCompatible",value s.profile.zebraCompatible),("consensus",json consensus)]),
    ("headerWork",array fun emit => do for header in s.headers do emit (value header.work)),
    ("nsmRaw",value s.nsmValueBalance),("saplingActive",value s.sapling.active),
    ("maps",object [
      ("utxos",array fun emit => coins fun (k,u) =>
        emit (pair (pair (value k.hash.displayHex) (value k.index.toNat)) (legacyEntry u))),
      ("prefix",array fun emit => do
        for (height,e) in s.prefix do emit (pair (value height) (prefixEntry e))),
      ("sproutAnchors",array fun emit => do
        for (k,tree) in s.sprout.anchors do
          emit (pair (value k.displayHex) (object [("root",value tree.root.displayHex),
            ("frontier",hex tree.frontier),("leafCount",value tree.leafCount)]))),
      ("sproutNullifiers",inventory s.sprout.nullifiers),("saplingAnchors",inventory s.sapling.anchors),
      ("saplingNullifiers",inventory s.sapling.nullifiers),("orchardAnchors",inventory s.orchard.anchors),
      ("orchardNullifiers",inventory s.orchard.nullifiers),("ironwoodAnchors",inventory s.ironwood.anchors),
      ("ironwoodNullifiers",inventory s.ironwood.nullifiers)])] write

/-- The selected immutable state is the only source of snapshot pages and
map entries, including the complete scripts of still-live coins. -/
def observeDocument (initial : State) (consensus : Json) (s : State) : IO Document :=
  pure (historicalDocument initial consensus s s.utxos.size fun emit => do
    for entry in s.utxos do emit entry)

end BranchProbe

namespace Protocol

private def listDoc (xs : List α) (render : α → Document) : Document :=
  array fun emit => do for x in xs do emit (render x)

private def optionalDoc (name : String) (data : Option α) (render : α → Document) :
    List (String × Document) :=
  match data with
  | none => []
  | some x => [(name,render x)]

private def historyDoc : Option Zcash.Commitments.Historical.History → Document
  | none => json .null
  | some h => object [("branchId",value h.branchId), ("leafCount",value h.leafCount),
      ("nodeCount",value h.nodeCount), ("root",value h.root.displayHex),
      ("peaks",array fun emit => do
        for peak in h.peaks do emit (object [("index",value peak.index),("entry",hex peak.entry)]))]

/-- The job schema agrees with `encodeJobs`; volume is not bounded by the
candidate bytes alone, since previous outputs can come from older blocks. -/
def jobDocument (j : Job) : Document :=
  object <| [("kind",value (jobKindJson j.kind)), ("height",value j.height),
    ("parentHash",value j.parentHash.displayHex), ("blockHash",value j.blockHash.displayHex),
    ("rawSha256",value j.rawSha256.displayHex), ("profileSha256",value j.profileSha256),
    ("txIndex",value j.txIndex), ("joinSplitIndex",value j.joinSplitIndex),
    ("previousOutputs",listDoc j.previousOutputs fun o =>
      object [("value",value o.value), ("scriptPubKey",hex o.scriptPubKey)]),
    ("sproutFrontier",hex j.sproutFrontier), ("saplingFrontier",hex j.saplingFrontier),
    ("sproutAnchorTrees",listDoc j.sproutAnchorTrees fun t =>
      object [("root",value t.root.displayHex), ("frontier",hex t.frontier)]),
    ("history",historyDoc j.history)] ++
    (if j.orchardFrontier.isEmpty then [] else [("orchardFrontier",hex j.orchardFrontier)]) ++
    (if j.ironwoodFrontier.isEmpty then [] else [("ironwoodFrontier",hex j.ironwoodFrontier)])

def encodeJobsDocument (jobs : List Job) : Document := listDoc jobs jobDocument

private def wire (x : Hash32) := hex x.toWireBytes
private def words (xs : List Nat) := listDoc xs fun x => wire (BitVec.ofNat 256 x)

private def saplingOutputs (xs : List SaplingOutputCall) : Document := listDoc xs fun o =>
  object [("cv",wire o.cv), ("cmu",wire o.cmu), ("ephemeralKey",wire o.ephemeralKey),
    ("proof",hex o.proof), ("inputs",words o.inputs)]

private def saplingDoc (b : SaplingBatch) : Document :=
  object [("source",value "sapling-batch-validator"), ("format",value b.format),
    ("balance",value b.balance), ("anchor",(b.anchor.map wire).getD (json .null)),
    ("sighash",hex b.sighash), ("bindingKey",wire b.bindingKey), ("bindingSignature",hex b.bindingSignature),
    ("spends",listDoc b.spends fun s => object [("cv",wire s.cv), ("rk",wire s.rk),
      ("nullifier",wire s.nullifier), ("proof",hex s.proof), ("signature",hex s.signature),
      ("inputs",words s.inputs)]), ("outputs",saplingOutputs b.outputs),
    ("spendKeySha256",value b.spendKeySha256), ("outputKeySha256",value b.outputKeySha256),
    ("queued",value b.queued), ("validated",value b.validated)]

private def saplingV4Doc (b : SaplingV4Batch) : Document :=
  object [("source",value "sapling-v4-batch-validator-v1"), ("format",value b.format),
    ("branchId",value b.branchId), ("balance",value b.balance), ("sighash",hex b.sighash),
    ("bindingKey",wire b.bindingKey), ("bindingSignature",hex b.bindingSignature),
    ("spends",listDoc b.spends fun s => object [("cv",wire s.cv), ("rk",wire s.rk),
      ("nullifier",wire s.nullifier), ("anchor",wire s.anchor), ("proof",hex s.proof),
      ("signature",hex s.signature), ("inputs",words s.inputs)]), ("outputs",saplingOutputs b.outputs),
    ("spendKeySha256",value b.spendKeySha256), ("outputKeySha256",value b.outputKeySha256),
    ("queued",value b.queued), ("validated",value b.validated)]

def sproutProofFields (p : SproutProofCall) : List (String × Document) :=
  [("format",value p.format), ("branchId",value p.branchId), ("revision",value p.revision),
    ("keySha256",value p.keySha256), ("proof",hex p.proof), ("hSig",hex p.hSig),
    ("hSigMessage",hex p.hSigMessage), ("hSigPersonalization",hex p.hSigPersonalization),
    ("publicBytes",hex p.publicBytes), ("inputs",words p.inputs)]

private def signatureDoc (p : SproutSignatureCall) : Document :=
  object [("source",value "sprout-signature-v1"), ("format",value p.format),
    ("branchId",value p.branchId), ("revision",value p.revision), ("publicKey",hex p.publicKey),
    ("signature",hex p.signature), ("sighash",hex p.sighash)]

private def callDoc (role : String) (input output : ByteArray) : Document :=
  object [("role",value role), ("input",hex input), ("output",hex output)]

private def eventDoc : VM.Event → Document
  | .hash site algorithm input output =>
    object <| [("kind",value "hash"), ("algorithm",value (ScriptBackend.algorithmName algorithm)),
      ("input",hex input), ("output",hex output)] ++
      (ScriptBackend.siteFields site).map fun (name,v) => (name,json v.json)
  | other => json (ScriptBackend.Wire.object (ScriptBackend.eventFields other)).json

private def scriptDoc (t : ScriptTranscript) : Document :=
  object [("job",jobDocument t.job), ("version",value t.version), ("branch",value t.branch),
    ("inputs",listDoc t.inputs fun i => object [("inputIndex",value i.index),
      ("events",listDoc i.events eventDoc), ("sha256d",listDoc i.signing eventDoc)])]

private def receiptDoc (r : Receipt) : Document :=
  object <| [("job",jobDocument r.job), ("ok",value r.ok), ("code",value (nativeCodeJson r.code)),
    ("sigops",value r.sigops), ("merkleRoot",json (optionalHashJson r.merkleRoot)), ("mutated",value r.mutated),
    ("sproutRoot",json (optionalHashJson r.sproutRoot)), ("sproutFrontier",hex (r.sproutFrontier.getD .empty)),
    ("saplingRoot",json (optionalHashJson r.saplingRoot)), ("saplingFrontier",hex (r.saplingFrontier.getD .empty)),
    ("anchorTrace",listDoc r.anchorTrace fun a => object [("txIndex",value a.txIndex),
      ("joinSplitIndex",value a.joinSplitIndex), ("inputRoot",value a.inputRoot.displayHex),
      ("inputFrontier",hex a.inputFrontier), ("outputRoot",value a.outputRoot.displayHex),
      ("outputFrontier",hex a.outputFrontier)]), ("history",historyDoc r.history),
    ("recoveredOutputs",listDoc r.recoveredOutputs fun o => object [("outputIndex",value o.outputIndex),
      ("recipient",hex o.recipient), ("value",value o.value), ("plaintextVersion",value o.plaintextVersion)]),
    ("proofs",value r.proofs), ("spendSignatures",value r.spendSignatures),
    ("bindingSignatures",value r.bindingSignatures)] ++
    optionalDoc "orchardRoot" r.orchardRoot (value ∘ Hash32.displayHex) ++
    optionalDoc "orchardFrontier" r.orchardFrontier hex ++
    optionalDoc "ironwoodRoot" r.ironwoodRoot (value ∘ Hash32.displayHex) ++
    optionalDoc "ironwoodFrontier" r.ironwoodFrontier hex ++
    optionalDoc "blockCommitment" r.blockCommitment (value ∘ Hash32.displayHex) ++
    optionalDoc "saplingAuthorization" r.saplingAuthorization saplingDoc ++
    optionalDoc "saplingV4Authorization" r.saplingV4Authorization saplingV4Doc ++
    optionalDoc "sproutProof" r.sproutProof (fun p => object (("source",value "sprout-proof-v1") :: sproutProofFields p)) ++
    optionalDoc "sproutSignature" r.sproutSignature signatureDoc ++
    optionalDoc "scriptExecution" r.scriptExecution scriptDoc ++
    (if r.saplingRecovery.isEmpty then [] else [("saplingRecovery",listDoc r.saplingRecovery fun t =>
      object [("rawSha256",value t.rawSha256.displayHex), ("branchId",value t.branchId),
        ("format",value t.format), ("outputIndex",value t.outputIndex), ("start",value t.start),
        ("output",hex t.output), ("calls",listDoc t.calls fun c => callDoc c.role c.input c.output),
        ("sdkPlaintext",hex t.sdkPlaintext)])]) ++
    (if r.ironwoodRecovery.isEmpty then [] else [("ironwoodRecovery",listDoc r.ironwoodRecovery fun t =>
      object [("rawSha256",value t.rawSha256.displayHex), ("branchId",value t.branchId),
        ("actionIndex",value t.actionIndex), ("action",hex t.action),
        ("calls",listDoc t.calls fun c => callDoc c.role c.input c.output), ("sdkPlaintext",hex t.sdkPlaintext)])])

/-- The actual ordered internal receipts, including local authorization
attachments and Script traces that do not occur on the external wire. -/
def encodeReceiptsDocument (receipts : List Receipt) : Document := listDoc receipts receiptDoc

end Protocol
end Zcash.Runtime.Historical
