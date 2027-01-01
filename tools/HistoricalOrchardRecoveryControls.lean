import Zcash.Primitives.Sha256.Exec
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.ConcreteBlakeExec
import Zcash.Validation.Historical.LocalHeader
import Zcash.Validation.Historical.LocalIronwoodRecovery
import Zcash.Validation.Historical.LocalOrchardRecovery

open Lean Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Recovery Zcash.Validation.Historical Zcash.Runtime.Historical

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def get (α : Type) [FromJson α] (j : Json) (key : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α key)

private def header (j : Json) : IO HeaderRecord := do
  let some hash := Hash32.ofDisplayHex (← get String j "hash")
    | throw (IO.userError "component header hash")
  let bits ← get Nat j "bits"
  let some work := Zcash.Header.Compact.workFor bits
    | throw (IO.userError "component header work")
  return ⟨hash, ← get Nat j "time", bits, work⟩

private def checkRow (source : ByteArray) (i : Nat) (row : LocalOrchardRecovery.Row)
    (expected : Json) : IO Unit := do
  let output := row.note.project i
  let displayed ← get Json expected "output"
  check (row.index == i && output.outputIndex == (← get Nat displayed "outputIndex") &&
    output.plaintextVersion == (← get Nat displayed "plaintextVersion") &&
    output.value == (← get Int displayed "value") &&
    Protocol.hexOfBytes output.recipient == (← get String displayed "recipient")) "Orchard indexed payout"
  for (name, span) in [("actionSpan", row.action.span), ("encryptedSpan", row.action.encCiphertext),
      ("outgoingSpan", row.action.outCiphertext)] do
    check (#[span.start, span.stop] == (← get (Array Nat) expected name)) s!"Action {i}: {name}"
  check (row.note.plaintext.size == 564 && row.note.memo.size == 512 &&
    Protocol.hexOfBytes row.note.plaintext == (← get String expected "plaintext")) "full Orchard plaintext"
  let some expansion := row.calls.find? (·.role == "rcm-v2")
    | throw (IO.userError "missing V2 randomness operation")
  check (Protocol.hexOfBytes expansion.output == (← get String expected "rcmExpand")) "V2 seed/rho domain"
  match LocalExec.recover (row.action.materialize source) with
  | .error stop => check (stop.stage == .plaintextVersion) "wrong V3 rejection boundary"
  | .ok _ => throw (IO.userError "Ironwood recovery accepted an Orchard V2 note")

/-- The state here is a component parent, not an accepted chain cut. Use the
archived compact header window/identity and actual deployment; the empty
parent pool caches suffice for these original output-only coinbases. No
proof/signature or Equihash success is claimed for any edited byte stream. -/
private def runCase (dir : System.FilePath) (genesis : State) (j : Json) : IO Unit := do
  let label ← get String j "label"
  let raw ← IO.FS.readBinFile (dir / (← get String j "path"))
  let fingerprint ← get String j "rawSha256"
  check (Protocol.hexOfBytes (Sha256.hash raw).val == fingerprint) s!"{label}: source fingerprint"
  let height ← get Nat j "height"
  let headers ← (← get (Array Json) j "headers").mapM header
  let expected ← get String j "expected"
  let some parent := headers.back? | throw (IO.userError "missing compact parent window")
  let state := { genesis with height := height - 1, tip := parent.hash, headers := headers }
  let scope := ConcreteBlake.prepare Sha256.hash state ⟨raw, 0, raw.size⟩ (← get Nat j "receivedAt")
  if expected == "coinbase" then
    check (match scope with
      | .error (.prepare (.rejected .prepare .coinbase)) => true
      | _ => false) "NU6.3 V5 Orchard coinbase was not rejected by admission"
  else
    let .ok scope := scope | throw (IO.userError s!"{label}: original component failed preparation")
    if expected == "ironwood" then
      check ((LocalOrchardRecovery.recoveryJobs scope.prepared).isEmpty) "Ironwood is not an Orchard recovery occurrence"
      let [job] := scope.prepared.jobs.filter (·.kind == .ironwoodCoinbaseRecovery)
        | throw (IO.userError "missing Ironwood job")
      let .ok witness := LocalIronwoodRecovery.produce scope job
        | throw (IO.userError "genuine Ironwood V3 recovery changed")
      let [row] := witness.rows | throw (IO.userError "unexpected Ironwood occurrence count")
      check (row.note.version == 3 && Protocol.hexOfBytes row.note.plaintext == (← get String j "plaintext"))
        "Ironwood V3 authenticated plaintext changed"
      match V2.recover (row.action.materialize raw) with
      | .error stop => check (stop.stage == .plaintextVersion) "wrong V2 rejection boundary"
      | .ok _ => throw (IO.userError "Orchard recovery accepted an Ironwood V3 note")
    else
      let [job] := LocalOrchardRecovery.recoveryJobs scope.prepared
        | throw (IO.userError s!"{label}: missing exact Orchard job")
      check (job.txIndex == 0 && job.height == height && job.parentHash == state.tip &&
        job.rawSha256.displayHex == fingerprint && job.profileSha256 == state.profile.profileSha256)
        "Orchard job original-site coordinates"
      if expected == "ok" then
        let .ok witness := LocalOrchardRecovery.produce scope job
          | throw (IO.userError s!"{label}: V2 recovery failed")
        let revision ← get String j "revision"
        let circuit := if revision == "insecurePreNu62" then .insecurePreNu62 else .fixedPostNu62
        check (scope.prepared.era.orchardCircuit == some circuit) "wrong independently selected Orchard proof revision"
        let rows ← get (Array Json) j "notes"
        check (witness.rows.length == rows.size) "missing or extra Orchard Action"
        for (row, i) in witness.rows.zipIdx do
          checkRow raw i row rows[i]!
      else
        let .error (.note i stop) := LocalOrchardRecovery.produce scope job
          | throw (IO.userError "bad later ciphertext did not reach indexed Orchard recovery refusal")
        check (expected == "authenticationFailure" && stop.stage == .authenticationFailure &&
          i == (← get Nat j "index") && stop.operation == some (← get String j "operation") &&
          stop.calls.length == (← get Nat j "completedCalls")) "wrong indexed Orchard authentication refusal"
  IO.println s!"{label}: {expected}"

def main : List String → IO Unit
  | [directory] => do
    let dir : System.FilePath := directory
    let init ← IO.FS.readFile (dir / "initialize.jsonl")
    let .ok profile := Protocol.decodeProfileLine init | throw (IO.userError "component profile")
    let .ok genesis := LocalHeader.initializeGenesis profile (← IO.FS.readBinFile (dir / "genesis.raw"))
      | throw (IO.userError "component genesis")
    let cases ← IO.ofExcept ((Json.parse (← IO.FS.readFile (dir / "components.json"))).bind Json.getArr?)
    for row in cases do runCase dir genesis row
  | _ => throw (IO.userError "usage: HistoricalOrchardRecoveryControls.lean STAGED_DIRECTORY")
