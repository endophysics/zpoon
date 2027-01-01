module

public import Zcash.Runtime.ReportSeries
public import Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.ScriptBackendSchema

public section
namespace Zcash.Runtime.Historical

open Lean Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script
open Zcash.Runtime.Report (Document array object value json hex)

open Zcash.Runtime.Report (Series)

namespace BranchProbe

private def legacyEntry (u : Utxo) : Series :=
  Series.object [("hash",Series.value u.point.hash.displayHex),("index",Series.value u.point.index.toNat),
    ("value",Series.value u.output.value),("scriptPubKey",Series.hex u.output.scriptPubKey),
    ("originHeight",Series.value u.originHeight),("coinbase",Series.value u.coinbase),("originVersion",Series.value u.originVersion)]

private def prefixEntry (e : PrefixEntry) : Series :=
  Series.object [("height",Series.value e.height),("blockHash",Series.value e.blockHash.displayHex),
    ("rawSha256",Series.value e.rawSha256.displayHex)]

private def pair (k v : Series) := Series.arrayList [k,v] id

/-- Feed the two views of a coin inventory without first projecting or
copying the map. A step may keep at most its current page of references. -/
abbrev CoinSource := {σ : Type} → σ → (σ → OutPoint × Utxo → Series × σ) → (σ → Series) → Series

private def walk (next : ι → Option (α × ι)) (step : σ → α → Series × σ) (finish : σ → Series) :
    Nat → ι → σ → Series
  | 0, _, state => finish state
  | n+1, cursor, state => .later fun _ =>
    match next cursor with
    | none => finish state
    | some (row, tail) =>
      let (output, more) := step state row
      .seq output (walk next step finish n tail more)

private def fromIndex (entry : Nat → Option α) (i : Nat) := (entry i).map (·, i+1)

def coinsOf (s : State) : CoinSource := fun start step done =>
  walk (fromIndex s.utxos.entryAtIdx?) step done s.utxos.size 0 start

/-- The newer prefix may have a second coin family interleaved with these
entries. Filter while walking its canonical order, with no projected list. -/
def coinsFrom (entries : List α) (legacy : α → Option (OutPoint × Utxo)) : CoinSource := fun start step done =>
  walk (fun rows : List α => match rows with | [] => none | x::xs => some (x,xs))
    (fun state x => match legacy x with | none => (.empty, state) | some u => step state u)
    done entries.length entries start

private def arrayStep (render : α → Series) (first : Bool) (x : α) : Series × Bool :=
  (if first then render x else .seq (Series.text ",") (render x), false)

private def table (size : Nat) (entry : Nat → Option α) (render : α → Series) : Series :=
  .seq (Series.text "[") (walk (fromIndex entry) (arrayStep render) (fun _ => Series.text "]") size 0 true)

private def inventory (m : HashSet) : Series := table m.size m.entryAtIdx? fun (k,v) =>
  pair (Series.value k.displayHex) (Series.value v.displayHex)

private def page (component : Protocol.SnapshotComponent) (ordinal : Nat) (entries : Series) : Series :=
  Series.object [("schemaVersion",Series.value Protocol.workerSchemaVersion),("outcome",Series.value "snapshot_page"),
    ("component",Series.value (Protocol.componentName component)),("ordinal",Series.value ordinal),("entries",entries)]

private def pageCount (n : Nat) := (n + Protocol.snapshotPageEntries - 1) / Protocol.snapshotPageEntries

private def coinPage (ordinal : Nat) (rows : Array Utxo) : Series :=
  .seq (Series.text ",") (page .utxos ordinal (Series.arrayIndexed rows.size fun i => legacyEntry rows[i]))

private def legacyPages (coins : CoinSource) : Series :=
  coins ((0, #[]) : Nat × Array Utxo) (fun (ordinal, items) (_,u) =>
    let next := items.push u
    if next.size == Protocol.snapshotPageEntries then (coinPage ordinal next, (ordinal + 1, #[]))
    else (.empty, (ordinal, next))) fun (ordinal,items) =>
      if items.isEmpty then .empty else coinPage ordinal items

private def pages (component : Protocol.SnapshotComponent) (count : Nat) (rows : Nat → Array Json)
    (first : Bool) : Series × Bool :=
  let render := fun i => page component i (.later fun _ =>
    let entries := rows (i * Protocol.snapshotPageEntries)
    Series.arrayIndexed entries.size fun n => Series.json entries[n])
  let n := pageCount count
  (walk (fun i => some (i,i+1)) (arrayStep render) (fun _ => .empty) n 0 first, first && n == 0)

private def components (step : α → Bool → Series × Bool) : List α → Bool → Series
  | [], _ => .empty
  | x :: xs, first => .later fun _ =>
    let (here, next) := step x first
    .seq here (components step xs next)

private def snapshot (s : State) (coinCount : Nat) (coins : CoinSource) : Series :=
  let initial := Series.object [("schemaVersion",Series.value Protocol.workerSchemaVersion),
    ("outcome",Series.value "snapshot_begin"),("state",Series.json (Protocol.snapshotMeta s)),
    ("storedNsmValueBalance",Series.value s.nsmValueBalance)]
  let parts : List Protocol.SnapshotComponent := [.headers,.utxos,.sproutAnchors,.sproutNullifiers,
    .saplingAnchors,.saplingNullifiers,.historyPeaks,.prefix,.orchardAnchors,.orchardNullifiers,
    .ironwoodAnchors,.ironwoodNullifiers]
  let body := components (fun c first =>
    if c == .utxos then (legacyPages coins,false)
    else pages c (Protocol.componentCount s c) (Protocol.componentEntries s c) first) parts false
  let ending := Protocol.snapshotEnd s
  let counts := (ending.getObjVal? "counts").toOption.getD .null
  let last := Series.json (ending.setObjVal! "counts" (counts.setObjVal! "utxos" (toJson coinCount)))
  .seq (Series.text "[") (.seq initial (.seq body (.seq (Series.text ",") (.seq last (Series.text "]")))))

private def modern (s : State) : Series :=
  let pool (p : NotePoolState) := Series.object [("active",Series.value p.active),("root",Series.value p.current.root.displayHex),
    ("frontier",Series.hex p.current.frontier),("leafCount",Series.value p.current.leafCount),("valueBalance",Series.value p.valueBalance)]
  let maps : List (Protocol.SnapshotComponent × HashSet) := [(.orchardAnchors,s.orchard.anchors),
    (.orchardNullifiers,s.orchard.nullifiers),(.ironwoodAnchors,s.ironwood.anchors),
    (.ironwoodNullifiers,s.ironwood.nullifiers)]
  let body := components (fun (c,m) first =>
    pages c m.size (fun offset => Protocol.indexedPage offset m.size fun index =>
      m.entryAtIdx? index |>.map Protocol.hashEntryJson) first) maps true
  Series.object [("schemaVersion",Series.value Protocol.workerSchemaVersion),("height",Series.value s.height),
    ("tip",Series.value s.tip.displayHex),("profileSha256",Series.value s.profile.profileSha256),
    ("pools",Series.object [("orchard",pool s.orchard),("ironwood",pool s.ironwood)]),
    ("counts",Series.object (maps.map fun (c,m) => (Protocol.componentName c, Series.value m.size))),
    ("pages",.seq (Series.text "[") (.seq body (Series.text "]")))]

/-- The immutable active state fixes every streamed page, map and script. -/
def historicalSeries (consensus : Json) (s : State) (coinCount : Nat) (coins : CoinSource) : Series :=
  let entries := coins true (arrayStep fun (k,u) =>
    pair (pair (Series.value k.hash.displayHex) (Series.value k.index.toNat)) (legacyEntry u)) (fun _ => Series.text "]")
  Series.object [("snapshot",snapshot s coinCount coins),("modern",modern s),
    ("profile",Series.object [("profileId",Series.value s.profile.profileId),("profileSha256",Series.value s.profile.profileSha256),
      ("zebraCompatible",Series.value s.profile.zebraCompatible),("consensus",Series.json consensus)]),
    ("headerWork",Series.arrayIndexed s.headers.size fun i => Series.value s.headers[i].work),
    ("nsmRaw",Series.value s.nsmValueBalance),("saplingActive",Series.value s.sapling.active),
    ("maps",Series.object [
      ("utxos",.seq (Series.text "[") entries),
      ("prefix",table s.prefix.size s.prefix.entryAtIdx? fun (height,e) => pair (Series.value height) (prefixEntry e)),
      ("sproutAnchors",table s.sprout.anchors.size s.sprout.anchors.entryAtIdx? fun (k,tree) =>
        pair (Series.value k.displayHex) (Series.object [("root",Series.value tree.root.displayHex),
          ("frontier",Series.hex tree.frontier),("leafCount",Series.value tree.leafCount)])),
      ("sproutNullifiers",inventory s.sprout.nullifiers),("saplingAnchors",inventory s.sapling.anchors),
      ("saplingNullifiers",inventory s.sapling.nullifiers),("orchardAnchors",inventory s.orchard.anchors),
      ("orchardNullifiers",inventory s.orchard.nullifiers),("ironwoodAnchors",inventory s.ironwood.anchors),
      ("ironwoodNullifiers",inventory s.ironwood.nullifiers)])]

def historicalDocument (initial : State) (consensus : Json) (s : State) (coinCount : Nat)
    (coins : CoinSource) : Document := fun write => do
  unless decide (s.profile = initial.profile) do throw (IO.userError "deployment changed")
  (historicalSeries consensus s coinCount coins).document write

def observeDocument (initial : State) (consensus : Json) (s : State) : IO Document :=
  pure (historicalDocument initial consensus s s.utxos.size (coinsOf s))

end BranchProbe

namespace Protocol

open Zcash.Runtime.Report (Series)

private def optionalDoc (name : String) (data : Option α) (render : α → Series) :
    List (String × Series) :=
  match data with
  | none => []
  | some x => [(name,render x)]

private def historyDoc : Option Zcash.Commitments.Historical.History → Series
  | none => Series.json .null
  | some h => Series.object [("branchId",Series.value h.branchId), ("leafCount",Series.value h.leafCount),
      ("nodeCount",Series.value h.nodeCount), ("root",Series.value h.root.displayHex),
      ("peaks",Series.arrayIndexed h.peaks.size fun i =>
        let peak := h.peaks[i]
        Series.object [("index",Series.value peak.index),("entry",Series.hex peak.entry)])]

/-- The job schema agrees with `encodeJobs`; volume is not bounded by the
candidate bytes alone, since previous outputs can come from older blocks. -/
def jobSeries (j : Job) : Series :=
  Series.object <| [("kind",Series.value (jobKindJson j.kind)), ("height",Series.value j.height),
    ("parentHash",Series.value j.parentHash.displayHex), ("blockHash",Series.value j.blockHash.displayHex),
    ("rawSha256",Series.value j.rawSha256.displayHex), ("profileSha256",Series.value j.profileSha256),
    ("txIndex",Series.value j.txIndex), ("joinSplitIndex",Series.value j.joinSplitIndex),
    ("previousOutputs",Series.arrayList j.previousOutputs fun o =>
      Series.object [("value",Series.value o.value), ("scriptPubKey",Series.hex o.scriptPubKey)]),
    ("sproutFrontier",Series.hex j.sproutFrontier), ("saplingFrontier",Series.hex j.saplingFrontier),
    ("sproutAnchorTrees",Series.arrayList j.sproutAnchorTrees fun t =>
      Series.object [("root",Series.value t.root.displayHex), ("frontier",Series.hex t.frontier)]),
    ("history",historyDoc j.history)] ++
    (if j.orchardFrontier.isEmpty then [] else [("orchardFrontier",Series.hex j.orchardFrontier)]) ++
    (if j.ironwoodFrontier.isEmpty then [] else [("ironwoodFrontier",Series.hex j.ironwoodFrontier)])

private def wire (x : Hash32) := Series.hex x.toWireBytes
private def words (xs : List Nat) := Series.arrayList xs fun x => wire (BitVec.ofNat 256 x)

private def saplingOutputs (xs : List SaplingOutputCall) : Series := Series.arrayList xs fun o =>
  Series.object [("cv",wire o.cv), ("cmu",wire o.cmu), ("ephemeralKey",wire o.ephemeralKey),
    ("proof",Series.hex o.proof), ("inputs",words o.inputs)]

private def saplingDoc (b : SaplingBatch) : Series :=
  Series.object [("source",Series.value "sapling-batch-validator"), ("format",Series.value b.format),
    ("balance",Series.value b.balance), ("anchor",(b.anchor.map wire).getD (Series.json .null)),
    ("sighash",Series.hex b.sighash), ("bindingKey",wire b.bindingKey), ("bindingSignature",Series.hex b.bindingSignature),
    ("spends",Series.arrayList b.spends fun s => Series.object [("cv",wire s.cv), ("rk",wire s.rk),
      ("nullifier",wire s.nullifier), ("proof",Series.hex s.proof), ("signature",Series.hex s.signature),
      ("inputs",words s.inputs)]), ("outputs",saplingOutputs b.outputs),
    ("spendKeySha256",Series.value b.spendKeySha256), ("outputKeySha256",Series.value b.outputKeySha256),
    ("queued",Series.value b.queued), ("validated",Series.value b.validated)]

private def saplingV4Doc (b : SaplingV4Batch) : Series :=
  Series.object [("source",Series.value "sapling-v4-batch-validator-v1"), ("format",Series.value b.format),
    ("branchId",Series.value b.branchId), ("balance",Series.value b.balance), ("sighash",Series.hex b.sighash),
    ("bindingKey",wire b.bindingKey), ("bindingSignature",Series.hex b.bindingSignature),
    ("spends",Series.arrayList b.spends fun s => Series.object [("cv",wire s.cv), ("rk",wire s.rk),
      ("nullifier",wire s.nullifier), ("anchor",wire s.anchor), ("proof",Series.hex s.proof),
      ("signature",Series.hex s.signature), ("inputs",words s.inputs)]), ("outputs",saplingOutputs b.outputs),
    ("spendKeySha256",Series.value b.spendKeySha256), ("outputKeySha256",Series.value b.outputKeySha256),
    ("queued",Series.value b.queued), ("validated",Series.value b.validated)]

def sproutSeriesFields (p : SproutProofCall) : List (String × Series) :=
  [("format",Series.value p.format), ("branchId",Series.value p.branchId), ("revision",Series.value p.revision),
    ("keySha256",Series.value p.keySha256), ("proof",Series.hex p.proof), ("hSig",Series.hex p.hSig),
    ("hSigMessage",Series.hex p.hSigMessage), ("hSigPersonalization",Series.hex p.hSigPersonalization),
    ("publicBytes",Series.hex p.publicBytes), ("inputs",words p.inputs)]

private def signatureDoc (p : SproutSignatureCall) : Series :=
  Series.object [("source",Series.value "sprout-signature-v1"), ("format",Series.value p.format),
    ("branchId",Series.value p.branchId), ("revision",Series.value p.revision), ("publicKey",Series.hex p.publicKey),
    ("signature",Series.hex p.signature), ("sighash",Series.hex p.sighash)]

private def callDoc (role : String) (input output : ByteArray) : Series :=
  Series.object [("role",Series.value role), ("input",Series.hex input), ("output",Series.hex output)]

private def eventDoc : VM.Event → Series
  | .hash site algorithm input output =>
    Series.object <| [("kind",Series.value "hash"), ("algorithm",Series.value (ScriptBackend.algorithmName algorithm)),
      ("input",Series.hex input), ("output",Series.hex output)] ++
      (ScriptBackend.siteFields site).map fun (name,v) => (name,Series.json v.json)
  | other => Series.json (ScriptBackend.Wire.object (ScriptBackend.eventFields other)).json

private def scriptDoc (t : ScriptTranscript) : Series :=
  Series.object [("job",jobSeries t.job), ("version",Series.value t.version), ("branch",Series.value t.branch),
    ("inputs",Series.arrayList t.inputs fun i => Series.object [("inputIndex",Series.value i.index),
      ("events",Series.arrayList i.events eventDoc), ("sha256d",Series.arrayList i.signing eventDoc)])]

private def receiptDoc (r : Receipt) : Series :=
  Series.object <| [("job",jobSeries r.job), ("ok",Series.value r.ok), ("code",Series.value (nativeCodeJson r.code)),
    ("sigops",Series.value r.sigops), ("merkleRoot",Series.json (optionalHashJson r.merkleRoot)), ("mutated",Series.value r.mutated),
    ("sproutRoot",Series.json (optionalHashJson r.sproutRoot)), ("sproutFrontier",Series.hex (r.sproutFrontier.getD .empty)),
    ("saplingRoot",Series.json (optionalHashJson r.saplingRoot)), ("saplingFrontier",Series.hex (r.saplingFrontier.getD .empty)),
    ("anchorTrace",Series.arrayList r.anchorTrace fun a => Series.object [("txIndex",Series.value a.txIndex),
      ("joinSplitIndex",Series.value a.joinSplitIndex), ("inputRoot",Series.value a.inputRoot.displayHex),
      ("inputFrontier",Series.hex a.inputFrontier), ("outputRoot",Series.value a.outputRoot.displayHex),
      ("outputFrontier",Series.hex a.outputFrontier)]), ("history",historyDoc r.history),
    ("recoveredOutputs",Series.arrayList r.recoveredOutputs fun o => Series.object [("outputIndex",Series.value o.outputIndex),
      ("recipient",Series.hex o.recipient), ("value",Series.value o.value), ("plaintextVersion",Series.value o.plaintextVersion)]),
    ("proofs",Series.value r.proofs), ("spendSignatures",Series.value r.spendSignatures),
    ("bindingSignatures",Series.value r.bindingSignatures)] ++
    optionalDoc "orchardRoot" r.orchardRoot (Series.value ∘ Hash32.displayHex) ++
    optionalDoc "orchardFrontier" r.orchardFrontier Series.hex ++
    optionalDoc "ironwoodRoot" r.ironwoodRoot (Series.value ∘ Hash32.displayHex) ++
    optionalDoc "ironwoodFrontier" r.ironwoodFrontier Series.hex ++
    optionalDoc "blockCommitment" r.blockCommitment (Series.value ∘ Hash32.displayHex) ++
    optionalDoc "saplingAuthorization" r.saplingAuthorization saplingDoc ++
    optionalDoc "saplingV4Authorization" r.saplingV4Authorization saplingV4Doc ++
    optionalDoc "sproutProof" r.sproutProof (fun p => Series.object (("source",Series.value "sprout-proof-v1") :: sproutSeriesFields p)) ++
    optionalDoc "sproutSignature" r.sproutSignature signatureDoc ++
    optionalDoc "scriptExecution" r.scriptExecution scriptDoc ++
    (if r.orchardPlaintexts.isEmpty then [] else
      [("orchardPlaintexts", Series.arrayList r.orchardPlaintexts Series.hex)]) ++
    (if r.saplingRecovery.isEmpty then [] else [("saplingRecovery",Series.arrayList r.saplingRecovery fun t =>
      Series.object [("rawSha256",Series.value t.rawSha256.displayHex), ("branchId",Series.value t.branchId),
        ("format",Series.value t.format), ("outputIndex",Series.value t.outputIndex), ("start",Series.value t.start),
        ("output",Series.hex t.output), ("calls",Series.arrayList t.calls fun c => callDoc c.role c.input c.output),
        ("sdkPlaintext",Series.hex t.sdkPlaintext)])]) ++
    (if r.ironwoodRecovery.isEmpty then [] else [("ironwoodRecovery",Series.arrayList r.ironwoodRecovery fun t =>
      Series.object [("rawSha256",Series.value t.rawSha256.displayHex), ("branchId",Series.value t.branchId),
        ("actionIndex",Series.value t.actionIndex), ("action",Series.hex t.action),
        ("calls",Series.arrayList t.calls fun c => callDoc c.role c.input c.output), ("sdkPlaintext",Series.hex t.sdkPlaintext)])])

/-- The actual ordered internal receipts, including local authorization
attachments and Script traces that do not occur on the external wire. -/
def receiptsSeries (receipts : List Receipt) : Series := Series.arrayList receipts receiptDoc

def encodeReceiptsDocument (receipts : List Receipt) : Document := (receiptsSeries receipts).document

def jobDocument (job : Job) : Document := (jobSeries job).document

def encodeJobsDocument (jobs : List Job) : Document := (Series.arrayList jobs jobSeries).document

def sproutProofFields (proof : SproutProofCall) : List (String × Document) :=
  (sproutSeriesFields proof).map fun (name, field) => (name, field.document)

end Protocol
end Zcash.Runtime.Historical
