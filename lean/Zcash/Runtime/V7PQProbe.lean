module

public import Zcash.Runtime.V7PQDriver
meta import Zcash.Runtime.V7PQDriver

public section

namespace Zcash.Runtime.V7PQ
open Lean Zcash.Network.Historical Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Runtime.Historical

/-- The same submit/finish as the pure checker. No caller-supplied jobs or
scripts. Prior speculative work escapes only as observations of a checked
prefix, never as updated parent state. -/
def evaluate (backend : Backend) (base : Consensus) (request : Json) : IO Json := do
  let .ok (id, p, q) := TypedCoinInput.decodeRequest base request
    | return Json.mkObj [("error", .str "transport")]
  let common := [("id", toJson id), ("parent", TypedCoinReport.renderParent q.parent)]
  let refuse := fun e => Json.mkObj (("error", Json.str e) :: common)
  if TypedCoinInput.overLimit q then return refuse "limit"
  let out ← match (Authorization.submit p q).2 with
    | .error e => return refuse e.diagnostic
    | .ok out => pure out
  if !supported out then return refuse "unsupported"
  let session : Session := ⟨Authorization.Legacy.binding p q, backend.identity⟩
  match ← (collect backend id session out).run with
  | .error e => return refuse e
  | .ok attempt =>
    match finish session out ⟨session, attempt.records⟩ with
    | .error .association => return refuse "association"
    | .error .unsupported => return refuse "unsupported"
    | .error (.source cause) => return refuse cause.diagnostic
    | .error (.script j i reason) =>
      if attempt.failure != some (j, i, reason) then return refuse "driver"
      return Json.mkObj (common ++ [("error", .str "script"), ("attempts", .arr attempt.observations)])
    | .ok covered =>
      if attempt.failure.isSome then return refuse "driver"
      let .ok proposal := TypedCoinReport.report id q.parent covered.proposal | return refuse "report"
      return Json.mkObj (common ++ [("scope", .str "conditional-pq"), ("proposal", proposal),
        ("coverage", .arr attempt.observations)])

def run (backend : Backend) : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxBytes
  let stdout ← IO.getStdout
  repeat
    match ← reader.readFrame with
    | .error e => throw (IO.userError e)
    | .ok none => break
    | .ok (some line) =>
      let .ok request := Json.parse line | throw (IO.userError "malformed PQ request")
      let result := (← evaluate backend base request).compress
      if result.utf8ByteSize > maxBytes then throw (IO.userError "PQ response limit")
      stdout.putStrLn result
      stdout.flush

end Zcash.Runtime.V7PQ

def main (args : List String) : IO Unit := do
  let native :: binary :: lock :: options := args
    | throw (IO.userError "expected bonsai-native binary-sha256 lock-sha256 [--trace] [--local-bonsai]")
  unless options.all (fun o => o == "--trace" || o == "--local-bonsai") &&
      options.length == options.eraseDups.length do throw (IO.userError "invalid PQ options")
  let mode ← if options.contains "--local-bonsai" then
    Zcash.Runtime.V7PQ.localMode binary lock else pure .native
  Zcash.Runtime.V7PQ.run ⟨native, ⟨binary, lock⟩, "../crates/bonsai-native/Cargo.lock",
    options.contains "--trace", mode⟩
