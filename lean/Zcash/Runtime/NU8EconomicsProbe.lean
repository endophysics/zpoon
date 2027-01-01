module
import all Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.NU8Recovery
public import Zcash.Experimental.NU8.Economics.Exec
public import Zcash.Runtime.Historical.Frames
meta import Lean.Elab.Command

public section
namespace Zcash.Runtime.NU8EconomicsProbe
open Lean Zcash.Types Zcash.Network.Historical Zcash.Primitives Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Economics Zcash.Validation.Historical
open Zcash.Runtime.Historical Zcash.Runtime.LegacyIdentity

private def funded : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-funded.json"
private def directProfile : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-direct.json"
private def expiryProfile : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-expiry-activation.json"
private def smallProfile : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-small-subsidy.json"
private def historyProfile : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-history.json"
private def fundedId := "e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421"
private def directId := "e9ebc9cb848c63e3bb6034bb482f5f0109a414ff0fd64007f05d5c168d385d81"
private def expiryId := "f8776b16c65fa375360f9b10f1e080839b17ac839149baec6325f02415fdb242"
private def smallId := "a2d46b3c4a4edfe38eb757d3a3d1d6b23e199dca3e043f9ae9441476e36a16ab"
private def historyId := "f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7"

run_cmd do
  for (text,expected) in [(funded,fundedId),(directProfile,directId),
      (expiryProfile,expiryId),(smallProfile,smallId),(historyProfile,historyId)] do
    let digest ← IO.Process.output {cmd := "python3",args := #["-I","-S","-c",
      "import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"]} (some text)
    unless digest.exitCode == 0 && digest.stdout == expected ++ "\n" do
      throwError "economic profile identity mismatch"

private def profile (text digest : String) (overlay : Bool := false) : Except String Profile := do
  let j ← Json.parse text
  let base ← Protocol.decodeConsensus (← j.getObjVal? "consensus")
  let co := if overlay then {base with activations := {base.activations with nu8 := some 600}} else base
  return ⟨← j.getObjValAs? String "profileId",digest,co,false⟩

private def shaTable (j : Json) : Except String (Sha256.Interpretation × Block.Staged.ShaExchange) := do
  let mut rows : List (ByteArray × Sha256.Digest) := []
  for r in ← j.getArr? do
    TypedCoinInput.exactFields r ["input","digest"]
    let input ← decodeHex (← r.getObjVal? "input")
    let digest ← decodeHex (← r.getObjVal? "digest")
    if rows.any (·.1 == input) then throw "duplicate SHA input"
    if width : digest.size = 32 then rows := (input,⟨digest,width⟩) :: rows
    else throw "SHA width"
  let lookup := fun b => (rows.find? (·.1 == b)).map Prod.snd
  -- A total interpretation off the finite table, never an accepted staged
  -- reply. Qualification requires the real staged result too.
  return (fun b => (lookup b).getD ⟨ByteArray.mk (Array.replicate 32 0),by decide⟩,
    fun requests => requests.filterMap fun q => (lookup q.input).map fun d => ⟨q,d.val⟩)

/-- Supplied parent cut, not an accepted prefix. The economic projection reads
neither a duplicate inventory nor a claimed funding plan. -/
private def scope (profiles : List (String × Profile)) (j : Json) : Except String Acceptance.Scope := do
  TypedCoinInput.exactFields j ["id","job","sourceHex","start","limit","budget","countBudget",
    "shaRows","height","profile","parentTip","parentRoot","reserve","balances","entries"]
  let some p := profiles.lookup (← j.getObjValAs? String "profile") | throw "unknown profile"
  let [t,s,a,o,i,d,n] ← (← (← j.getObjVal? "balances").getArr?).toList.mapM Json.getInt?
    | throw "expected seven issued coordinates"
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM TypedCoinInput.entry
  let height ← j.getObjValAs? Nat "height"
  let some tip := Hash32.ofWireBytes (← decodeHex (← j.getObjVal? "parentTip")) | throw "tip"
  let some root := Hash32.ofWireBytes (← decodeHex (← j.getObjVal? "parentRoot")) | throw "history"
  let pool := fun value => {emptyOrchardState with active := true, valueBalance := value}
  let before : Acceptance.State := ⟨p,height - 1,tip,0,#[],entries,⟨⟨0,ByteArray.empty,0⟩,∅,∅,s⟩,
    pool a,pool o,pool i,some ⟨0x42e13092,0,0,root,#[]⟩,t,d,n,← j.getObjValAs? Int "reserve",∅⟩
  let input : Block.Input := ⟨⟨← decodeHex (← j.getObjVal? "sourceHex"),
    ← j.getObjValAs? Nat "start",← j.getObjValAs? Nat "limit"⟩,← j.getObjValAs? Nat "job",
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  -- The retained research capability window starts at the configured NU8
  -- activation. Keep the original H640 boundary for the earlier profiles.
  let stop := max 640 (p.consensus.activations.nu8.getD 600 + 40)
  return ⟨before,some stop,input,1700000000⟩

private def failure (e : Acceptance.Failure) : Json :=
  let (status,reason) := match e with
    | .timeDeferred => ("operational", "local-future")
    | .rejected r => ("rejected",r.diagnostic)
    | .malformed (.block _) | .malformed (.resolverFrame ..) => ("rejected","wire")
    | .malformed (.v7Payload ..) => ("rejected","payload")
    | .unsupported s | .unsupportedCause _ s => ("unsupported",s)
    | .deployment cause => ("unsupported",cause.code)
    | .context cause => ("unsupported",cause.code)
    | .quota q => ("operational",Acceptance.quotaDiagnostic q)
    | .operational s | .operation _ s => ("operational",s)
    | .stale s => ("stale",s)
    | .provider s => ("provider",s)
  .mkObj [("status",toJson status),("reason",toJson reason)]

private def report (x : Checked) : Json :=
  let e := x.candidate.prepared.proposal.economics
  let p := x.candidate.schedule
  let b := x.balances
  .mkObj [("status",.str "ok"),("scheduled",toJson p.scheduled),("additional",toJson p.additional),
    ("deferred",toJson p.deferred),("fdldf",toJson p.fdldf),("fees",toJson e.fees),
    ("mandatory",toJson e.change.base.feeContribution),("voluntary",toJson e.removals),
    ("reserve",toJson x.reserve),("balances",toJson [b.physical.transparent,b.physical.sprout,
      b.physical.sapling,b.physical.orchard,b.physical.ironwood,b.deferred,b.fdldf]),
    ("recovered",toJson (x.replies.recoveredOutputs.map (·.value)))]

private def answer (mode : String) (input : Json) (c : Candidate) :
    Except Acceptance.Failure Replies → Except Acceptance.Failure Replies
  | .error e => .error e
  | .ok r => match mode with
    | "observed" => .ok r
    | "receipt" => NU8Recovery.decode c.job input
    | "revision" => .ok {r with job := {r.job with revision := Fees.revision}}
    | "stale" => .ok {r with job := {r.job with generation := r.job.generation + 1}}
    | "source" => .ok {r with job := {r.job with source := {r.job.source with limit := r.job.source.limit - 1}}}
    | "binding" => .ok {r with job := {r.job with binding := {r.job.binding with job := r.job.binding.job + 1}}}
    | _ => .error (.operational "unknown control")

private def execute (profiles : List (String × Profile)) (native : String) (j : Json) : Except String (IO Json) := do
  let q ← j.getObjVal? "request"
  let mode ← j.getObjValAs? String "mode"
  let input ← j.getObjVal? "reply"
  let s ← scope profiles q
  let id ← q.getObjVal? "id"
  let (sha,send) ← shaTable (← q.getObjVal? "shaRows")
  return do
    let stagedResult := staged send s
    let trace ← IO.mkRef []
    let replies ← match stagedResult with
      | .error e => pure (.error e)
      | .ok c => NU8Recovery.collect native c.job trace
    let run := fun (result : Except Acceptance.Failure Candidate) =>
      match result >>= fun c => answer mode input c replies >>= finish c with
      | .ok x => report x
      | .error e => failure e
    return Json.mkObj [("id",id),("pure",run (prepare sha s)),("staged",run stagedResult),
      ("exchanges",toJson (← trace.get))]

private def checked : Except String α → IO α
  | .error e => throw (IO.userError e)
  | .ok a => pure a

def run (native : String) : IO Unit := do
  let base ← FeesProfile.loadAt "profiles/configured-regtest-nu7.json"
  let expiry ← checked (profile expiryProfile expiryId)
  let small ← checked (profile smallProfile smallId)
  let history ← checked (profile historyProfile historyId)
  unless Zip219.validProfile expiry && Zip219.validProfile small && Zip219.validProfile history do
    throw (IO.userError "invalid configured economics profile")
  let profiles := [("expired",← checked (profile base FeesProfile.baseSha256 true)),
    ("funded",← checked (profile funded fundedId)),("direct",← checked (profile directProfile directId)),
    ("expiry-activation",expiry),("small-subsidy",small),("history",history)]
  let reader ← Frames.Reader.ofStream (← IO.getStdin) (64 * 1024 * 1024)
  let stream ← IO.getStdout
  repeat
    match ← reader.readFrame with
    | .error e => throw (IO.userError e)
    | .ok none => break
    | .ok (some line) =>
      let action ← checked (Json.parse line >>= execute profiles native)
      stream.putStrLn (← action).compress
      stream.flush

end Zcash.Runtime.NU8EconomicsProbe

def main (args : List String) : IO Unit := do
  let [native] := args | throw (IO.userError "expected shielded-native path")
  Zcash.Runtime.NU8EconomicsProbe.run native
