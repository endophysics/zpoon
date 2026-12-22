module

public import Zcash.Runtime.WireV7.StateReport
public import Zcash.Runtime.Historical.SaplingTree
meta import Zcash.Runtime.WireV7.StateReport
meta import Zcash.Runtime.WireV7.StateFailure
meta import Zcash.Runtime.WireV7.AuthorizationWire
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.SaplingTree
meta import Zcash.Runtime.Historical.NoteTree
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Experimental.NU8.ShieldedState.Exec

public section
namespace Zcash.Runtime.WireV7.StateProbe
open Lean Zcash.Experimental.NU8.ShieldedState Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Authorization.Shielded (Job Answer)

/-- Only decoded answers with the complete original request echo reach finish. -/
private def verify (native : String) (evidence : IO.Ref (List Json)) (jobs : List Job) :
    IO (Except String (List Answer)) := do
  if jobs.isEmpty then return .ok []
  let input := String.join (jobs.map fun j => (AuthorizationWire.request j).compress ++ "\n")
  if input.utf8ByteSize > 32 * 1024 * 1024 then return .error "limit"
  let out ← IO.Process.output {cmd := "python3", args := #["-I", "-S", "-B",
    "tools/v7_state_verify.py", native]} (some input)
  if out.exitCode != 0 || !out.stderr.isEmpty then return .error "provider"
  match AuthorizationWire.decode jobs out.stdout with
  | .error e => return .error (if e == "representation" || e == "unsupported" ||
      e == "operational" || e == "foreign" then e else "provider")
  | .ok (answers,rows) => evidence.set rows; return .ok answers

/-- A blocked native read owns only the current provider session. Stopping
it closes the pipe; the existing transport retires the failed stream. The
watchdog is joined before either backend can be used by another attempt. -/
private def timed (deadline : IO.Ref (Option Nat)) (timeout : ε)
    (f : α → IO (Except ε β)) (r : α) : IO (Except ε β) := do
  let limit := (← IO.monoMsNow) + 5000
  deadline.set (some limit)
  try
    let result ← f r
    if (← IO.monoMsNow) ≥ limit then return .error timeout
    return result
  finally deadline.set none

private def stopBoth (sap act : NoteTree.Backend) : IO Unit := do
  try sap.stop finally act.stop

private def monitor (sap act : NoteTree.Backend) (deadline : IO.Ref (Option Nat))
    (done : IO.Ref Bool) : IO Unit := do
  while !(← done.get) do
    IO.sleep 20
    if let some limit ← deadline.get then
      if (← IO.monoMsNow) ≥ limit && (← deadline.get) == some limit then
        stopBoth sap act
        return

def run (args : List String) : IO Unit := do
  let [tree,native] := args | throw (IO.userError "expected tree and shielded providers")
  let raw ← FeesProfile.loadAt "profiles/configured-regtest-nu7.json"
  let base ← IO.ofExcept (Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus)
  let sap := (← NoteTree.Backend.createSapling tree).strict
  let act := (← NoteTree.Backend.create tree).strict
  let stdout ← IO.getStdout
  try
    for line in (← Transport.inputBatch).splitOn "\n" do
      if line.isEmpty then continue
      let parsed := StateReport.parseLine line
      let decoded := (parsed.mapError fun _ => StateReport.FailureDetail.mk "request" "request" "json") >>=
        StateReport.decode base
      let response ← match decoded with
        | .error failure =>
          let id := (parsed >>= fun j => j.getObjValAs? String "id").toOption
          pure (StateReport.undecoded id failure)
        | .ok (id,s,q,send,auth) => do
          let .ok job ← sap.allocateJob | throw (IO.userError "Sapling job limit")
          let .ok other ← act.allocateJob | throw (IO.userError "Action job limit")
          unless job == other do throw (IO.userError "tree job mismatch")
          let st ← IO.mkRef #[]
          let atree ← IO.mkRef #[]
          let evidence ← IO.mkRef []
          let deadline ← IO.mkRef none
          let done ← IO.mkRef false
          let watchdog ← IO.asTask (monitor sap act deadline done) (prio := .dedicated)
          let (retained,result) ← try
              submit send (timed deadline .transportFailure (SaplingTree.exchange sap (some st)))
                (timed deadline .transportFailure (act.exchange (some atree))) (verify native evidence) job auth s q
            finally
              done.set true
              if let .error e := watchdog.get then throw e
          if let .error _ := result then stopBoth sap act
          pure (StateReport.report id retained result (← evidence.get) (← st.get) (← atree.get))
      stdout.putStr (response.compress ++ "\n")
      stdout.flush
  finally
    -- Unexpected IO errors are terminal. Never resume after a failed join,
    -- failed cleanup or broken output stream.
    stopBoth sap act

end Zcash.Runtime.WireV7.StateProbe

def main (args : List String) : IO Unit := Zcash.Runtime.WireV7.StateProbe.run args
