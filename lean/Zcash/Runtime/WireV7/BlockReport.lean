module

public import Zcash.Runtime.WireV7.BlockFields
public import Zcash.Runtime.Wire.Observation
public import Zcash.Experimental.NU8.Block.Types
public import Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Commitments.TransactionMerkle.Exec
public import Zcash.Commitments.AuthorizationMerkle.Exec
public import Zcash.Commitments.HistoryAuthorization.Exec

public section

namespace Zcash.Runtime.WireV7.BlockReport
open Lean Zcash.Types Zcash.Encoding.Fields
open Zcash.Experimental.NU8.Block
open Zcash.Runtime.WireV7.Transport

private def h (x : Hash32) : Json := toJson x.displayHex
private def hex (x : ByteArray) : Json := toJson (encodeHex x)
private def location (x : Span) : Json := toJson #[x.start, x.stop]

def header (v : Zcash.Header.Wire.View) (id fingerprint : Hash32) : Json := Json.mkObj [
  ("hash", h id), ("rawSha256", h fingerprint),
  ("parentHash", h v.parentHash), ("version", toJson (Zcash.Header.Wire.signedVersion v.rawVersion)),
  ("time", toJson v.time.toNat), ("nBits", toJson v.nBits.toNat), ("merkleRoot", h v.merkleRoot),
  ("commitment", h v.commitment), ("rawHex", hex (v.span.extract v.cursor.bytes))]

private def format : Wire.Tx → String
  | .old v => Zcash.Runtime.Wire.Observation.classification v
  | .v7 _ => "v7"

private def rawWord (c : Cursor) : Nat := Id.run do
  let mut n := 0
  for i in [:4] do
    n := n + (c.bytes[c.position + i]?.getD 0).toNat * 256^i
  return n

/-- Framing observations retain opaque V7 entries and never invoke digest construction. -/
def frameOccurrence (index : Nat) (tx : Wire.Tx) : Json :=
  let s := tx.span
  Json.mkObj [("ordinal", toJson index), ("format", toJson (format tx)), ("span", location s),
    ("rawHex", hex (s.extract tx.cursor.bytes)), ("rawVersionWord", toJson (rawWord tx.source)),
    ("envelope", match tx with
      | .old _ => .null
      | .v7 v => Json.mkObj (BlockFields.Envelope.success v []))]

def frame (v : Wire.View) : Json := Json.mkObj [
  ("span", location v.span), ("headerSpan", location v.header.span), ("countSpan", location v.countSpan),
  ("headerRawHex", hex (v.header.span.extract v.cursor.bytes)), ("count", toJson v.transactions.length),
  ("occurrences", toJson (v.transactions.mapIdx frameOccurrence))]

private def txNodes (sha : Zcash.Primitives.Sha256.Interpretation) (level : Nat) :
    Nat → List Hash32 → List (Json × Hash32)
  | _, [] => []
  | index, [x] =>
    let input := Zcash.Commitments.TransactionMerkle.parentInput x x
    let d := Zcash.Transaction.Identity.PreV5.identify sha input
    [(Json.mkObj [("level", toJson level), ("index", toJson index), ("left", h x), ("right", h x),
      ("input", hex input), ("digest", h d), ("oddDuplicate", toJson true)], d)]
  | index, x :: y :: xs =>
    let input := Zcash.Commitments.TransactionMerkle.parentInput x y
    let d := Zcash.Transaction.Identity.PreV5.identify sha input
    (Json.mkObj [("level", toJson level), ("index", toJson index), ("left", h x), ("right", h y),
      ("input", hex input), ("digest", h d), ("oddDuplicate", toJson false)], d) :: txNodes sha level (index+1) xs

private def authNodes (blake : Zcash.Primitives.Blake2b256.Interpretation) (level : Nat) :
    Nat → List Hash32 → List (Json × Hash32)
  | _, [] | _, [_] => []
  | index, x :: y :: xs =>
    let input := Zcash.Commitments.AuthorizationMerkle.parentInput x y
    let d := Zcash.Commitments.AuthorizationMerkle.parent blake x y
    (Json.mkObj [("level", toJson level), ("index", toJson index), ("left", h x), ("right", h y),
      ("input", hex input), ("personalization", toJson "ZcashAuthDatHash"), ("digest", h d)], d) ::
      authNodes blake level (index+1) xs

private def levels (nodes : Nat → List Hash32 → List (Json × Hash32)) : Nat → Nat → List Hash32 → List Json
  | 0, _, _ => []
  | fuel+1, level, xs =>
    if xs.length ≤ 1 then [] else
      let rows := nodes level xs
      Json.mkObj [("level", toJson level), ("nodes", toJson (rows.map Prod.fst))] ::
        levels nodes fuel (level+1) (rows.map Prod.snd)

/-- Layer messages are reconstructed from the actual occurrence leaves and supplied interpretations. -/
def treeLayers (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (ids auths : List Hash32) : Json :=
  let padded := Zcash.Commitments.AuthorizationMerkle.paddedLeaves auths
  Json.mkObj [("transactionMerkle", Json.mkObj [("leaves", toJson (ids.map h)),
    ("parents", toJson (levels (fun level => txNodes sha level 0) ids.length 0 ids))]),
    ("authorizationTree", Json.mkObj [("leaves", toJson (auths.map h)),
      ("paddedLeaves", toJson (padded.map h)), ("parents", toJson (levels (fun level => authNodes blake level 0) padded.length 0 padded))])]

private def combinedLayerResult (parent auth digest : Hash32) : Json :=
  let input := Zcash.Commitments.HistoryAuthorization.Input parent auth
  Json.mkObj [("parentHistoryRoot", h parent), ("authorizationRoot", h auth),
    ("terminator", hex (Hash32.zero.toWireBytes)), ("personalization", toJson "ZcashBlockCommit"),
    ("input", hex input), ("digest", h digest)]

def combinedLayer (blake : Zcash.Primitives.Blake2b256.Interpretation) (parent auth : Hash32) : Json :=
  combinedLayerResult parent auth (Zcash.Commitments.HistoryAuthorization.combine blake parent auth)

private def envelope (v : Zcash.Transaction.V7.Envelope.View) : Json :=
  Json.mkObj (BlockFields.Envelope.success v [])

private def typed (v : Zcash.Transaction.Digest.V7.Joined) : Json × Json :=
  let selection := match v.transparent with
    | some x => Zcash.Transaction.V7.Transparent.Selection.projected x
    | none => match (v.envelope.join 0).variant with
      | none => .absent
      | some k => .opaque k
  let transparent : Zcash.Transaction.V7.Transparent.Projection := ⟨v.envelope, selection⟩
  (BlockFields.Transparent.success transparent,
    BlockFields.Shielded.success v.shielded v.shielded.reassemble)

/-- A computed row is paired only with its original occurrence, never via a truncating zip. -/
private def occurrence (tx : Wire.Tx) (row : Row) : Except String Json := do
  unless tx.source == row.source do throw "occurrence source mismatch"
  let (dto, env, transparent, shielded) ← match tx, row.body with
    | .old _, .old t => pure (BlockFields.Old.transaction t, Json.null, Json.null, Json.null)
    | .v7 wire, .v7 v _ =>
      unless wire.span == v.envelope.span && wire.cursor.bytes == v.envelope.cursor.bytes &&
          wire.materialize == v.envelope.materialize do throw "envelope mismatch"
      let (t, s) := typed v
      pure (Json.null, envelope wire, t, s)
    | _, _ => throw "occurrence format mismatch"
  return Json.mkObj [("ordinal", toJson row.ordinal), ("format", toJson (format tx)),
    ("span", location tx.span), ("rawHex", hex (tx.span.extract tx.cursor.bytes)),
    ("rawVersionWord", toJson (rawWord tx.source)), ("dto", dto), ("envelope", env),
    ("transparent", transparent), ("shielded", shielded), ("txid", h row.txid),
    ("authorizationLeaf", h row.authorization)]

private def occurrences : Nat → List Wire.Tx → List Row → Except String (List Json)
  | _, [], [] => .ok []
  | i, tx :: txs, row :: rows => do
    unless row.ordinal == i do throw "occurrence ordinal mismatch"
    return (← occurrence tx row) :: (← occurrences (i+1) txs rows)
  | _, _, _ => .error "occurrence cardinality mismatch"

def frameSuccess (id : String) (job : Nat) (v : Wire.View) : Json :=
  let fields := [("id", toJson id), ("job", toJson job), ("status", toJson "ok"),
    ("span", location v.span), ("headerSpan", location v.header.span), ("countSpan", location v.countSpan),
    ("headerRawHex", hex (v.header.span.extract v.cursor.bytes)), ("count", toJson v.transactions.length),
    ("occurrences", toJson (v.transactions.mapIdx frameOccurrence))]
  Json.mkObj fields

private def headerError : HeaderError → String
  | .unsupportedMode => "mode" | .parent => "parentHash" | .branch => "branch"
  | .merkle => "merkle" | .commitment => "combined"

/-- Report an already constructed result; supplied comparisons remain explicitly contextual. -/
def success (id : String) (job : Nat) (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (r : Result) (ctx : Option Context)
    (combined : Option Hash32) (checked : Option (Except HeaderError Checked)) (resolver : Json) :
    Except String Json := do
  let rows ← occurrences 0 r.view.transactions r.rows
  let ids := r.rows.map Row.txid
  let auths := r.rows.map Row.authorization
  let layers := treeLayers sha blake ids auths
  let transactionLayers ← layers.getObjVal? "transactionMerkle"
  let authorizationLayers ← layers.getObjVal? "authorizationTree"
  let combinedDetail := match ctx, combined with
    | some c, some digest => combinedLayerResult c.history r.authorizationRoot digest
    | _, _ => Json.null
  let contextCheck := match checked with
    | none => Json.null
    | some (.ok _) => toJson "ok"
    | some (.error e) => toJson (headerError e)
  return Json.mkObj [("id", toJson id), ("job", toJson job), ("status", toJson "ok"),
    ("span", location r.view.span), ("headerSpan", location r.view.header.span),
    ("countSpan", location r.view.countSpan), ("header", header r.view.header r.headerId r.fingerprint),
    ("count", toJson r.view.transactions.length), ("occurrences", toJson rows),
    ("transactionRoot", h r.transactionTree.root), ("authorizationRoot", h r.authorizationRoot),
    ("legacyTailMutated", toJson r.transactionTree.mutated),
    ("duplicateTxids", toJson (Zcash.Commitments.TransactionMerkle.duplicateIds ids)),
    ("combinedCommitment", combined.elim Json.null h), ("contextCheck", contextCheck), ("resolver", resolver),
    ("referenceLayers", Json.mkObj [("transactionMerkle", transactionLayers),
      ("authorizationTree", authorizationLayers), ("combinedCommitment", combinedDetail)])]

/-- Decode the same cut contract as the typed-coin input, without accepting a
second independent interpretation of its decimal fields. -/
def decodeContext (base : Zcash.Network.Historical.Consensus) (j : Json) : Except String Context := do
  let obj ← j.getObj?
  unless obj.size == 4 && ["history", "epoch", "mode", "cut"].all obj.contains do
    throw "invalid context fields"
  let mode ← j.getObjValAs? String "mode"
  let mode ← match mode with
    | "historyAuthorization" => pure Mode.historyAuthorization
    | "other" => pure Mode.other
    | _ => throw "invalid commitment mode"
  let epoch ← j.getObjValAs? Nat "epoch"
  let text ← j.getObjValAs? String "history"
  unless text.length == 64 && text.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid history root"
  let some history := Hash32.ofDisplayHex text | throw "invalid history root"
  let zero := toJson "0"
  let dummy := Json.mkObj [("id", toJson ""), ("context", ← j.getObjVal? "cut"),
    ("reserve", zero), ("balances", toJson (List.replicate 7 zero)), ("funding", Json.null),
    ("entries", toJson ([] : List Json)), ("transactions", toJson ([] : List Json)),
    ("epoch", zero), ("job", zero), ("budget", zero)]
  let (_, _, q) ← Zcash.Runtime.TypedCoinInput.decodeRequest base dummy
  return ⟨epoch, q.parent.economics.cut, history, mode⟩

/-- Decode the existing typed-coin request shape while deriving its transaction list elsewhere. -/
def decodeResolver (base : Zcash.Network.Historical.Consensus) (j : Json) :
    Except String (String × Zcash.Network.Historical.Profile × Zcash.Experimental.NU8.Coins.Request) :=
  match j.getObj? with
  | .error e => .error e
  | .ok obj =>
    if obj.contains "transactions" then .error "transactions must be derived from the block"
    else Zcash.Runtime.TypedCoinInput.decodeRequest base
      (.mkObj ((obj.toList) ++ [("transactions", toJson ([] : List Json))]))

def resolverReport (id : String) (parent : Zcash.Experimental.NU8.Coins.Parent)
    (result : Except String Zcash.Experimental.NU8.Coins.Proposal) : Except String Json :=
  match result with
  | .error e => pure (Json.mkObj [("id", toJson id),
      ("parent", Zcash.Runtime.TypedCoinReport.renderParent parent), ("error", toJson e)])
  | .ok proposal => Zcash.Runtime.TypedCoinReport.report id parent proposal

end Zcash.Runtime.WireV7.BlockReport
