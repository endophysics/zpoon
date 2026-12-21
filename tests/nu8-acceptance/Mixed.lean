module

/- Primitive receipts for all mixed dispatch families. The supplied old
transactions and V7 prevouts are not a claim about a reachable block. -/
import Zcash.Runtime.NU8MixedShieldedWire
import Zcash.Runtime.TypedCoinInput
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.NU8MixedShieldedWire
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.FeesProfile

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Runtime.NU8MixedShieldedWire Zcash.Runtime.WireV7.Transport

def require (b : Bool) (message : String) : IO Unit :=
  if b then pure () else throw (IO.userError message)

def takeExcept {α} [ToString ε] (v : Except ε α) : IO α :=
  match v with | .ok x => pure x | .error e => throw (IO.userError (toString e))

public def main (args : List String) : IO Unit := do
  let [file,v6Case,native] := args | throw (IO.userError "expected old and V7 fixture, V6 fixture, provider")
  let fixture ← takeExcept (Json.parse (← IO.FS.readFile file))
  let bytes ← takeExcept (decodeHex (← takeExcept (fixture.getObjVal? "legacyBytes")))
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨bytes, 0, bytes.size⟩
  let view ← match Zcash.Transaction.V5.decodeExact cursor with
    | .ok x => pure x | .error _ => throw (IO.userError "v5 decode")
  let occ : Coins.Occurrence := ⟨0,cursor,.all⟩
  let frame ← takeExcept (Coins.readFrame ⟨view.branchId.toNat,17,200000⟩ occ)
  let resolved : Coins.Resolved := ⟨frame,[]⟩
  let .ok (.old row) := old 0 resolved (.v5 view) | throw (IO.userError "old plan")
  let expected ← takeExcept (decodeHex (← takeExcept (fixture.getObjVal? "legacyDigest")))
  require (row.message.val == expected) "legacy digest"
  let legacyReplies ← takeExcept ((← takeExcept (fixture.getObjVal? "legacyReplies")).getArr?)
  let oldRequests ← legacyReplies.toList.mapM fun j => takeExcept (j.getObjVal? "request")
  let oldReplies ← takeExcept (← collect native oldRequests)
  let oldEvidence ← takeExcept (oldReplies.mapM decodeEvidence)
  let [sapling, orchard] := oldEvidence | throw (IO.userError "legacy cardinality")
  require (checkOldSapling row sapling.derived sapling.receipts && sapling.receipts.all (·.accepted)) "legacy sapling"
  require (checkOldAction row false orchard.derived orchard.receipts && orchard.receipts.all (·.accepted)) "legacy orchard"
  let v6Fixture ← takeExcept (Json.parse (← IO.FS.readFile v6Case))
  let v6bytes ← takeExcept (decodeHex (← takeExcept (v6Fixture.getObjVal? "bytes")))
  let v6cursor : Zcash.Encoding.Fields.Cursor := ⟨v6bytes, 0, v6bytes.size⟩
  let v6 ← match Zcash.Transaction.V6.decodeExact v6cursor with
    | .ok x => pure x | .error _ => throw (IO.userError "v6 decode")
  let v6occ : Coins.Occurrence := ⟨1,v6cursor,.all⟩
  let v6frame ← takeExcept (Coins.readFrame ⟨v6.branchId.toNat,17,200000⟩ v6occ)
  let .ok (.old v6row) := old 1 ⟨v6frame,[]⟩ (.v6 v6) | throw (IO.userError "v6 plan")
  let v6expected ← takeExcept (decodeHex (← takeExcept (v6Fixture.getObjVal? "digest")))
  require (v6row.message.val == v6expected) "v6 digest"
  let v6saved ← takeExcept ((← takeExcept (v6Fixture.getObjVal? "replies")).getArr?)
  let v6requests ← v6saved.toList.mapM fun j => takeExcept (j.getObjVal? "request")
  let v6replies ← takeExcept (← collect native v6requests)
  let v6evidence ← takeExcept (v6replies.mapM decodeEvidence)
  let [v6sapling, v6ironwood] := v6evidence | throw (IO.userError "v6 cardinality")
  require (checkOldSapling v6row v6sapling.derived v6sapling.receipts && v6sapling.receipts.all (·.accepted)) "v6 sapling"
  require (checkOldAction v6row true v6ironwood.derived v6ironwood.receipts && v6ironwood.receipts.all (·.accepted)) "v6 ironwood"
  let raw ← Zcash.Runtime.FeesProfile.loadAt "profiles/configured-regtest-nu7.json"
  let config ← takeExcept (Json.parse raw)
  let consensus ← takeExcept (Zcash.Runtime.Historical.Protocol.decodeConsensus (← takeExcept (config.getObjVal? "consensus")))
  let request ← takeExcept (fixture.getObjVal? "request")
  let (_,_,query) ← takeExcept (Zcash.Runtime.TypedCoinInput.decodeRequest consensus request)
  let some occurrence := query.transactions[1]? | throw (IO.userError "modern occurrence")
  let modernFrame ← takeExcept (Coins.readFrame query.parameters occurrence)
  let modernResolved : Coins.Resolved := ⟨modernFrame, query.parent.entries.map Prod.snd⟩
  let computed ← takeExcept (Coins.sign query.parameters modernResolved)
  let modernJobs ← takeExcept (Authorization.Shielded.schedule query.parent.economics.cut computed)
  let modernRequests := modernJobs.map Zcash.Runtime.WireV7.AuthorizationWire.request
  let modernReplies ← takeExcept (← collect native modernRequests)
  let modernEvidence ← takeExcept (modernReplies.mapM decodeEvidence)
  require (modernJobs.length == modernEvidence.length) "modern cardinality"
  for (j,e) in modernJobs.zip modernEvidence do
    let answer : Authorization.Shielded.Answer := ⟨j,e.derived,e.receipts⟩
    require (answer.checked && answer.accepted) "modern receipt"
  let allJobs := [Job.old row .sapling, Job.old row .orchard, Job.old v6row .sapling, Job.old v6row .ironwood] ++ modernJobs.map Job.modern
  let allEvidence := oldEvidence ++ v6evidence ++ modernEvidence
  require (match scan allJobs allEvidence with | .ok () => true | _ => false) "mixed scan"
  require (match scan allJobs (orchard :: sapling :: v6evidence ++ modernEvidence) with | .error .association => true | _ => false) "swapped association"
  require (match scan allJobs (oldEvidence ++ v6evidence ++ modernEvidence.drop 1) with | .error .association => true | _ => false) "omitted association"
  let some modernFirst := modernEvidence.head? | throw (IO.userError "missing modern evidence")
  let foreign := { modernFirst with receipts := modernFirst.receipts.map fun receipt =>
    match receipt.call.args with
    | .signature key _ bytes =>
      {receipt with call := {receipt.call with args := .signature key row.message bytes}}
    | _ => receipt }
  require (match scan allJobs (oldEvidence ++ v6evidence ++ (foreign :: modernEvidence.drop 1)) with
    | .error .association => true | _ => false) "foreign message association"
  IO.println s!"v5 verified: 2; v6 verified: 2; v7 verified: {modernJobs.length}; mixed scan: accepted; swaps, omission and foreign message: association"
