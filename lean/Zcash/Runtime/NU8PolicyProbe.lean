module

public import Zcash.Runtime.NU8PolicyProviders
public import Zcash.Runtime.WireV7.BlockReport
public import Zcash.Experimental.NU8.Policy.Exec
meta import Zcash.Runtime.NU8PolicyProviders
meta import Zcash.Runtime.WireV7.BlockReport
meta import Zcash.Experimental.NU8.Policy.Exec
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.Frames
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.TypedCoinReport

public section
namespace Zcash.Runtime.NU8PolicyProbe
open Lean Zcash.Types Zcash.Primitives Zcash.Experimental.NU8 Zcash.Experimental.NU8.Policy
open Zcash.Network.Historical Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport
open Zcash.Runtime.NU8PolicyProviders

abbrev Fields := List (String × Json)

private def exact (j : Json) (names : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless names.length == obj.size && names.all (obj.contains ·) do throw "unexpected policy fields"

private def hash (j : Json) : Except String Hash32 := do
  let some h := Hash32.ofWireBytes (← decodeHex j) | throw "invalid hash"
  return h

private def optionalNat (j : Json) : Except String (Option Nat) :=
  if j == .null then .ok none else some <$> j.getNat?

private def deployment (base : Consensus) (j : Json) : Except String Deployment := do
  exact j ["height","tip","history","activation","maxSubsidy","stop"]
  let activation ← optionalNat (← j.getObjVal? "activation")
  let text ← j.getObjValAs? String "maxSubsidy"
  let some subsidy := text.toInt? | throw "invalid subsidy"
  unless toString subsidy == text do throw "noncanonical subsidy"
  let p : Profile := ⟨"fees-research-overlay", FeesProfile.baseSha256,
    {base with activations := {base.activations with nu8 := activation},
               subsidy := {base.subsidy with maxSubsidy := subsidy}},false⟩
  let history ← j.getObjVal? "history"
  let root ← if history == .null then pure none else some <$> hash history
  return ⟨⟨p,← j.getObjValAs? Nat "height",← hash (← j.getObjVal? "tip"),root⟩,
          ← optionalNat (← j.getObjVal? "stop")⟩

/-- Finite interpreted SHA, exactly as for the original block probe. Missing
answers are omitted so the actual batch consumer rejects the exchange. -/
private def channel (j : Json) : Except String Block.Staged.ShaExchange := do
  let mut rows : List (ByteArray × ByteArray) := []
  for row in ← j.getArr? do
    exact row ["input", "digest"]
    let input ← decodeHex (← row.getObjVal? "input")
    let digest ← decodeHex (← row.getObjVal? "digest")
    unless digest.size == 32 && !rows.any (·.1 == input) do throw "invalid SHA table"
    rows := (input,digest) :: rows
  return fun requests => requests.filterMap fun r =>
    (rows.find? (·.1 == r.input)).map fun pair => ⟨r,pair.2⟩

private def refused : Failure → String × String
  | .selection x => ("selection",x.code)
  | .wire _ => ("preflight","wire")
  | .v7Payload .. => ("preflight","payload")
  | .quota q => ("preflight", match q.resource with
    | .wireCount => "countBudget"
    | .checkerBudget => "messageBudget"
    | e => e.code)
  | .preflight rule => ("preflight",rule.code)
  | .header _ => ("header","commitments")
  | .buildProvider => ("header","provider")
  | .resolverContext | .resolverRequest .context => ("resolver","context")
  | .resolverRequest _ => ("resolver","inventory")
  | .resolver (.rule (.transaction _ .duplicate)) => ("header","duplicate")
  | .resolver x => ("resolver",x.diagnostic)
  | .authorization cause => ("authorization",cause.code)
  | .resource cause => ("resource",cause.code)

private def result (common : Fields) (stage code : String) : Json :=
  .mkObj (("stage", .str stage) :: ("code", .str code) :: common)

private def failure (common : Fields) (e : Failure) : Json :=
  let (stage,code) := refused e
  result common stage code

private def flight (f : Flight) : Fields :=
  let c := counts f.transactions
  let ctx := f.context
  [("versions",toJson (f.transactions.map Tx.version)), ("legacy",toJson f.legacy),
   ("counts",toJson [c.orchardActions,c.ironwoodActions,c.saplingSpends,c.saplingOutputs,c.joinSplits]),
   ("branch",toJson ctx.branch), ("height",toJson ctx.height), ("time",toJson ctx.time),
   ("span",toJson [ctx.source.position,ctx.source.limit]), ("reset",toJson ctx.historyReset),
   ("cut",TypedCoinReport.renderCut ctx.block.cut), ("history",.str (encodeHex ctx.block.history.toWireBytes))]

private def observed (c : Charges) : Fields :=
  [("p2sh",toJson c.p2sh), ("pq",toJson c.pq), ("dynamic",toJson c.dynamic),
   ("covered",toJson c.covered), ("total",toJson c.total)]

private def observations (p : Prepared) (a : Collected) : Charges :=
  ⟨p.flight.legacy, (p.proposal.rows.map p2shRow).sum,
    (a.pq.records.map fun r => r.resource.sigops).sum,
    (a.pq.records.map fun r => r.resource.dynamic).sum,
    (a.pq.records.map fun r => r.input.span.length).sum⟩

/-- These controls challenge the component *after* genuine replay. They can
never turn an untrusted proposal into PolicyChecked. -/
private def challenge (mode : String) (p : Prepared) (a : Collected) : Except ChargeFailure Charges :=
  let rows := p.proposal.rows
  let proposed := match mode with
    | "proposal-omit" => { p.proposal with rows := rows.tail }
    | "proposal-omit-old" => { p.proposal with rows := rows.dropLast }
    | _ => p.proposal
  let source := p.flight.context.source
  let supplied := if mode == "interval-foreign" then {source with bytes := source.bytes.push 0} else source
  let records := if mode == "interval-foreign" then a.pq.records else (fault mode a).pq.records
  charge supplied p.flight.transactions proposed records

private def answer (p : Prepared) (mode : String) (a : Collected) : Answers :=
  let c := match mode with
    | "legacy-foreign" => mapLegacy a fun t => { t with scope := { t.scope with job := t.scope.job + 1 } }
    | "selection-filter" =>
      let filtered := p.request.transactions.map fun (x : Coins.Occurrence) =>
        { x with selection := .one ⟨⟨0,0⟩,.legacy,some 0⟩ }
      let changed : Coins.Request := { p.request with transactions := filtered }
      let kept := a.pq.records.filter fun (r : Authorization.PQ.Record) =>
        match changed.transactions[r.input.occurrence]? with
        | some ⟨_,_,.all⟩ => true
        | _ => false
      mapPQRecords a (fun _ => kept)
    | _ => fault mode a
  ⟨c.legacy,c.pq⟩

private def published (parent : Coins.Parent) (common : Fields) :=
  ("published",TypedCoinReport.renderParent parent) :: common

private def complete (providers : Backends) (common : Fields) (id mode : String)
    (q : Request) (p : Prepared) : IO Json := do
  let backend := if mode == "provider-fail" then
    { providers with pq := { providers.pq with build := {providers.pq.build with binarySha256 := "unselected"} } }
    else providers
  let gathered ← collect backend id p.flight.context.profile p.request p.proposal
  let actual ← match gathered with
    | .error (.provider e) => return result (("detail",.str e) :: published q.parent common) "authorization" "provider"
    | .error (.operational e) => return result (("detail",.str e) :: published q.parent common) "authorization" "operational"
    | .ok value => pure value
  let common := ("providers",report actual) :: common
  let control := mode.startsWith "interval-" || mode.startsWith "proposal-"
  let supplied := if control then (⟨actual.legacy,actual.pq⟩ : Answers) else answer p mode actual
  let (parent, outcome) := retain q (finish p providers.pq.build supplied)
  let common := published parent common
  match outcome with
  | .error (.authorization code) =>
    -- Per-input provider observations include reached failures. Never promote
    -- an incomplete replay to a block charge, even for an association control.
    let reason := match actual.legacyAttempt.reported, actual.pqAttempt.failure with
      | some (_,_,e), _ => some (reprStr e)
      | none, some (_,_,e) => some (reprStr e)
      | none, none => none
    let fields := match reason with
      | none => common
      | some name => ("reason",.str ((name.splitOn ".").getLast?.getD "")) :: common
    return result fields "authorization" code.code
  | .error e => return failure (observed (observations p actual) ++ common) e
  | .ok checked =>
    let fields := observed checked.charges ++ common
    if control then
      match challenge mode p actual with
      | .error code => return result fields "resource" code.code
      | .ok _ => return result fields "resource" "survived"
    return result (("outstanding",toJson (checked.obligations.map reprStr)) :: fields) "complete" "ok"

private def evaluate (providers : Backends) (base : Consensus) (j : Json) : Except String (IO Json) := do
  exact j ["id","job","sourceHex","start","limit","countBudget","budget","parent","resolver","mode","shaRows"]
  let id ← j.getObjValAs? String "id"
  let mode ← j.getObjValAs? String "mode"
  let job ← j.getObjValAs? Nat "job"
  let input : Block.Input := ⟨⟨← decodeHex (← j.getObjVal? "sourceHex"),
    ← j.getObjValAs? Nat "start",← j.getObjValAs? Nat "limit"⟩,job,
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  let d ← deployment base (← j.getObjVal? "parent")
  let common : Fields := [("id",.str id),("job",toJson job),("mode",.str mode)]
  if mode == "mainnet" || mode == "testnet" then
    match publicActivation (if mode == "mainnet" then .mainnet else .testnet) with
    | .unpublished => return pure (result common "metadata" "unpublished")
    | .proposed height => return pure (result (("height",toJson height.toNat) :: common) "metadata" "proposed")
  let raw ← j.getObjVal? "resolver"
  let resolver ← if raw == .null then pure none else some <$> WireV7.BlockReport.decodeResolver base raw
  let unchanged := match resolver with
    | none => common
    | some (_,_,r) => published r.parent common
  match preflight d input with
  | .error e => return pure (failure unchanged e)
  | .ok f =>
    let fields := flight f ++ common
    if mode == "preflight" then return pure (result (flight f ++ unchanged) "preflight" "ok")
    let some (name,profile,r) := resolver | throw "missing resolver"
    unless name == id && profile == f.context.profile && r.parameters.job == job &&
        r.parameters.epoch == f.context.branch && r.parameters.budget == input.budget do
      return pure (result (published r.parent fields) "resolver" "context")
    let send ← channel (← j.getObjVal? "shaRows")
    let q : Request := ⟨d,input,r.parent,r.funding⟩
    match resolve q f (stagedBuilder send input) with
    | .error e => return pure (failure (published (retain q (.error e)).1 fields) e)
    | .ok p =>
      let fields := [("txids", toJson (p.block.rows.map (fun x => x.txid.displayHex))),
        ("headerId",.str p.block.headerId.displayHex), ("fingerprint",.str p.block.fingerprint.displayHex)] ++ fields
      return complete providers fields id mode q p

def run (providers : Backends) : IO Unit := do
  let raw ← FeesProfile.load
  let .ok base := Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus
    | throw (IO.userError "configured profile")
  -- Standalone probe command ABI, independent of the selected replay's
  -- provider transcript storage.
  let reader ← Frames.Reader.ofStream (← IO.getStdin) (16 * 1024 * 1024)
  let stream ← IO.getStdout
  repeat
    match ← reader.readFrame with
    | .error e => throw (IO.userError e)
    | .ok none => break
    | .ok (some line) =>
      let .ok j := Json.parse line | throw (IO.userError "malformed policy request")
      match evaluate providers base j with
      | .error e => throw (IO.userError e)
      | .ok response => stream.putStrLn (← response).compress; stream.flush

end Zcash.Runtime.NU8PolicyProbe

def main (args : List String) : IO Unit := do
  let [legacy,native,binary,lock] := args | throw (IO.userError "expected legacy bonsai binary-sha256 lock-sha256")
  let providers ← Zcash.Runtime.NU8PolicyProviders.setup legacy native binary lock "../crates/bonsai-native/Cargo.lock" true
  try Zcash.Runtime.NU8PolicyProbe.run providers
  finally Zcash.Runtime.NU8PolicyProviders.stop providers
