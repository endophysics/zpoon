module

public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Block.Resolver
public import Zcash.Runtime.WireV7.BlockReport
public import Zcash.Runtime.WireV7.AuthorizationWire
meta import Zcash.Runtime.WireV7.AuthorizationWire
meta import Zcash.Experimental.NU8.Authorization.Shielded.Coverage
meta import Zcash.Experimental.NU8.Block.Staged
meta import Zcash.Experimental.NU8.Block.Resolver
meta import Zcash.Experimental.NU8.Block.Exec
meta import Zcash.Experimental.NU8.Block.WireExec
meta import Zcash.Runtime.WireV7.BlockReport
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Commitments.HistoryAuthorization.Exec
meta import Zcash.Commitments.TransactionMerkle.Exec
meta import Zcash.Primitives.Blake2b256.Exec

public section
namespace Zcash.Runtime.WireV7.BlockProbe
open Lean Zcash.Primitives Zcash.Experimental.NU8.Block Zcash.Network.Historical
open Zcash.Runtime.WireV7.Transport Zcash.Validation.Historical.BlockProjection
open Zcash.Commitments

private def failure (id : String) (job : Nat) (kind code : String) (i : Option Nat := none) : Json :=
  Json.mkObj [("id", toJson id), ("job", toJson job), ("status", toJson "error"),
    ("error", Json.mkObj [("kind", toJson kind), ("code", toJson code), ("ordinal", toJson i)])]

private def refusal (id : String) (job : Nat) : Error → Json
  | .wire (.transaction i (.old (.unsupported _))) => failure id job "wire" "unsupported" i
  | .wire (.transaction i _) => failure id job "wire" "transaction" i
  | .wire .resourceRefused => failure id job "wire" "countBudget"
  | .wire _ => failure id job "wire" "block"
  | .empty => failure id job "plan" "empty"
  | .rawLimit => failure id job "plan" "rawLimit"
  | .paddedLimit => failure id job "plan" "paddedLimit"
  | .messageLimit i => failure id job "plan" "messageLimit" i
  | .oldAdmission i _ => failure id job "plan" "oldAdmission" i
  | .v7 i e => failure id job "v7" (match e with
    | .envelope => "envelope" | .unsupported _ => "unsupported" | .payload => "payload" | .budget => "budget") i
  | .sha e => failure id job "sha" (reprStr e)
  | .oldProvider i e => failure id job "oldProvider" (reprStr e) i
  | .v7Provider i e => failure id job "v7Provider" (reprStr e) i
  | .tree e => failure id job "tree" (reprStr e)
  | .authorization e => failure id job "authorization" (reprStr e)
  | .combined e => failure id job "combined" (reprStr e)

private abbrev Table := List (ByteArray × Sha256.Digest)

private def table (j : Json) : Except String Table := do
  let mut rows : Table := []
  for row in ← (← j.getObjVal? "shaRows").getArr? do
    let input ← decodeHex (← row.getObjVal? "input")
    let digest ← decodeHex (← row.getObjVal? "digest")
    unless (← row.getObj?).size == 2 && !(rows.any (·.1 == input)) do throw "ambiguous SHA witness"
    if w : digest.size = 32 then rows := (input, ⟨digest, w⟩) :: rows
    else throw "invalid SHA width"
  return rows

private def answer (rows : Table) (input : ByteArray) : Option Sha256.Digest :=
  (rows.find? (·.1 == input)).map Prod.snd

/-- The extension outside the finite interpretation is never accepted as
an answer. The staged channel refuses missing entries; pure reports also
check both stages of every consumed SHA input against the witness. -/
private def interpret (rows : Table) : Sha256.Interpretation := fun input =>
  (answer rows input).getD ⟨ByteArray.mk (Array.replicate 32 0), by decide⟩

private def coveredDouble (rows : Table) (input : ByteArray) : Bool :=
  ((answer rows input).bind fun first => answer rows first.val).isSome

private def levels (rows : Table) : Nat → List Zcash.Types.Hash32 → Bool
  | _, [] | _, [_] => true
  | 0, _ :: _ :: _ => false
  | fuel + 1, nodes@(_ :: _ :: _) =>
    (TransactionMerkle.parentInputs nodes).all (coveredDouble rows) &&
      levels rows fuel (TransactionMerkle.round (interpret rows) nodes)

private def covered (rows : Table) (r : Result) : Bool :=
  (answer rows (originalBlockBytes r.view)).isSome && coveredDouble rows (originalHeaderBytes r.view.header) &&
    r.view.transactions.all (fun t => match t with
      | .v7 _ | .old (.v5 _) | .old (.v6 _) => true
      | .old _ => coveredDouble rows (Zcash.Transaction.Identity.PreV5.originalBytes t.source)) &&
    levels rows r.rows.length (r.rows.map Row.txid)

private def shaProvider (rows : Table) (audit : Bool) : Staged.ShaExchange := fun requests =>
  let replies := requests.filterMap fun r => (answer rows r.input).map fun d =>
    (⟨r, d.val⟩ : Sha256.Batch.Reply)
  if audit then dbgTrace "SHA exchange" fun _ => replies else replies

/-- Fault injection applies to actual associated replies, never to the
block result. An honestly echoed but false final digest is not a width error. -/
private def blakeProvider (fault : String) (audit : Bool) : Staged.BlakeExchange := fun requests =>
  let replies := Staged.localBlake requests
  let out := match replies with
    | [] => []
    | r :: rs =>
      if r.request.stage = .blockAuthParent then
        match fault with
        | "missing" => replies.dropLast
        | "surplus" => replies ++ [r]
        | "reordered" => replies.reverse
        | "width" => {r with digest := r.digest.push 0} :: rs
        | "foreign" => {r with request := {r.request with stage := .blockCommitment}} :: rs
        | _ => replies
      else if r.request.stage = .primitive ∧ r.request.version = some 7 ∧ r.request.occurrence = 1 then
        match fault with
        | "ordinal" => {r with request := {r.request with occurrence := 0}} :: rs
        | "role" => {r with request := {r.request with index := r.request.index + 1}} :: rs
        | _ => replies
      else if fault = "falseDigest" ∧ r.request.stage = .blockCommitment then
        {r with digest := ByteArray.mk (Array.replicate 32 0)} :: rs
      else replies
  if audit then dbgTrace "BLAKE exchange" fun _ => out else out

/-- Exercise the real finish gate *after* decoding exact echoes for the
manifest-derived jobs. Only the primitive truth bits are interpreted.
Perturb answers here, not in the wire decoder or in the preparation. -/
private def completion (p : Profile) (id : String) (req : Zcash.Experimental.NU8.Coins.Request)
    (evidence : Json) : Except String Json := do
  let plan ← Zcash.Experimental.NU8.Authorization.Shielded.prepare p req
  let jobs := plan.rows.flatten
  let lines := (← evidence.getArr?).toList.map (fun x => x.compress ++ "\n")
  let (answers, echoed) ← AuthorizationWire.decode jobs (String.join lines)
  let a :: tail := answers | throw "expected nonempty shielded jobs"
  let attempt := fun (name : String) (sent : List Zcash.Experimental.NU8.Authorization.Shielded.Answer) =>
    let outcome := match Zcash.Experimental.NU8.Authorization.Shielded.finish plan sent with
      | .ok _ => "covered"
      | .error .association => "association"
      | .error .invalid => "invalid"
    Json.mkObj [("name", .str name), ("outcome", .str outcome),
      ("jobs", toJson (sent.map fun x => (AuthorizationWire.request x.job).getObjValD "scope"))]
  let attempts := attempt "original" answers :: (match tail with
    | [] => []
    | b :: rest => [
      attempt "missing" (a :: rest),
      attempt "foreign-job" ({a with job := {a.job with tag := a.job.tag + 1}} :: tail),
      attempt "wrong-ordinal" ({a with job := {a.job with ordinal := b.job.ordinal}} :: tail),
      attempt "duplicate" (a :: a :: rest),
      attempt "reordered" (b :: a :: rest)])
  let report ← BlockReport.resolverReport id req.parent (.ok plan.proposal)
  return Json.mkObj (("shielded", Json.mkObj [("interpreted", toJson echoed),
    ("attempts", toJson attempts)]) :: (← report.getObj?).toList)

private def resolver (base : Consensus) (id : String) (q : Input) (ctx : Context) (b : Result)
    (j : Json) (interpreted : Option Json) : Except String Json := do
  let (rid, p, req) ← BlockReport.decodeResolver base j
  unless rid == id && req.parameters.job == q.job && req.parameters.budget == q.budget &&
      req.parameters.epoch == ctx.epoch do throw "foreign resolver request"
  let transactions := Resolver.manifest b
  if TypedCoinInput.overLimit {req with transactions} then
    return ← BlockReport.resolverReport id req.parent (.error "limit")
  if let some evidence := interpreted then
    match Resolver.request b ctx req.parent req.funding q.job q.budget with
    | .ok derived => return ← completion p id derived evidence
    | .error e => return ← BlockReport.resolverReport id req.parent (.error (reprStr e))
  let (parent, out) := Resolver.submit p b ctx req.parent req.funding q.job q.budget
  match out with
  | .ok result => BlockReport.resolverReport id parent result
  | .error (.unsupported i) => BlockReport.resolverReport id parent (.error s!"unsupported:{i}")
  | .error e => BlockReport.resolverReport id parent (.error (reprStr e))

private def flag (j : Json) (name : String) : Except String Bool :=
  match j.getObjVal? name with
  | .ok value => value.getBool?
  | .error _ => .ok false

def evaluate (base : Consensus) (route : String) (j : Json) : Except String Json := do
  let id ← j.getObjValAs? String "id"
  let job ← j.getObjValAs? Nat "job"
  let allowed := ["id", "job", "sourceHex", "start", "limit", "countBudget", "budget", "context",
    "resolver", "prefix", "framingOnly", "shaRows", "fault", "interpreted"]
  unless (← j.getObj?).toList.all (fun (k, _) => allowed.contains k) do throw "unexpected field"
  let source ← decodeHex (← j.getObjVal? "sourceHex")
  let start ← j.getObjValAs? Nat "start"
  let limit ← j.getObjValAs? Nat "limit"
  unless start ≤ limit ∧ limit ≤ source.size do return failure id job "request" "interval"
  let q : Input := ⟨⟨source, start, limit⟩, job, ← j.getObjValAs? Nat "countBudget", ← j.getObjValAs? Nat "budget"⟩
  let isPrefix ← flag j "prefix"
  if ← flag j "framingOnly" then
    let read := if isPrefix then (Wire.decodePrefixWithBudget q.countBudget q.cursor).map Prod.fst
      else Wire.decodeExactWithBudget q.countBudget q.cursor
    return match read with
      | .ok v => BlockReport.frameSuccess id job v
      | .error e => refusal id job (.wire e)
  if isPrefix then return failure id job "request" "prefix"
  let rows ← table j
  let sha := interpret rows
  let fault := (j.getObjValAs? String "fault").toOption.getD ""
  let audit := route == "audit"
  let send := shaProvider rows audit
  let blake := if route == "local" then Staged.localBlake else blakeProvider fault audit
  let result := match route with
    | "pure" => decodeExact sha Blake2b256.hash q
    | "local" => Staged.localHash send q
    | _ => Staged.decode send blake q
  match result with
  | .error e => return refusal id job e
  | .ok b =>
    if route == "pure" && !covered rows b then throw "incomplete SHA witness"
    let ctx ← (j.getObjVal? "context").toOption.mapM (BlockReport.decodeContext base)
    let mut combined := none
    let mut checked := none
    if let some c := ctx then
      if c.mode = .historyAuthorization then
        let digest := if route == "pure" then .ok (HistoryAuthorization.combine Blake2b256.hash c.history b.authorizationRoot)
          else Staged.combined blake job c b
        match digest with
        | .error e => return refusal id job e
        | .ok d =>
          combined := some d
          checked := some (compareHeader c b d)
      else checked := some (.error HeaderError.unsupportedMode)
    let resolved ← match j.getObjVal? "resolver" with
      | .error _ => pure Json.null
      | .ok input => do
        let some c := ctx | throw "resolver requires context"
        match checked with
        | some (.ok _) => resolver base id q c b input (j.getObjVal? "interpreted").toOption
        | _ => pure (Json.mkObj [("error", .str "header")])
    BlockReport.success id job sha Blake2b256.hash b ctx combined checked resolved

def run (args : List String) : IO Unit := do
  let [path, route] := args | throw (IO.userError "expected profile and block route")
  unless ["pure", "staged", "local", "audit"].contains route do throw (IO.userError "unknown block route")
  let raw ← FeesProfile.loadAt path
  let .ok base := Json.parse raw >>= (·.getObjVal? "consensus") >>= Historical.Protocol.decodeConsensus
    | throw (IO.userError "invalid configured-regtest-nu7 base")
  runBatch (evaluate base route)

end Zcash.Runtime.WireV7.BlockProbe

def main (args : List String) : IO Unit := Zcash.Runtime.WireV7.BlockProbe.run args
