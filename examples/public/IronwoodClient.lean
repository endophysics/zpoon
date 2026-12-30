-- Legacy header: the imported Ironwood proofs still use Lean's pre-module format.
import Lean.Data.Json
import Zcash.Primitives.Pallas
import Zcash.Primitives.Ironwood
import Zcash.Validation.Historical.Ironwood
import Zcash.Validation.Historical.Ironwood.Local
import Zcash.Validation.Historical.Ironwood.Replay
import Zcash.Chain.Historical.Ironwood

open Zcash.Primitives.Ironwood

example {b : Input} (supported : Supported b) (checked : b.check supported postNu63 = true) :
    b.Accepted postNu63 :=
  (Input.check_iff supported _).mp checked

section Installed

open Zcash.Primitives.Ironwood.Deployment Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical
open Zcash.Chain.Historical.PoolLedger Zcash.Accounting.PoolEffects

/-- The selected original transaction, published proof and installed delta are
bound by the public composition. Extraction and deployment premises remain explicit. -/
example {sha hash before raw receivedAt result native decoder algorithms ordinal tx pool bundle}
    {r : Observation} {tap : Replay.Boundary} {b : Input}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block
      result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared
      result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : Pool.projected pool tx = some bundle)
    (policy : pool.revision result.prepared.era = some .postNu63)
    (checked : publish r raw ordinal pool .postNu63 tap = some b) :
    ∃ source plan, source.pool = pool ∧ source.job.txIndex = ordinal ∧ b = input source plan ∧
      tap.Transcript ∧ ∃ ok : FormalUse group decoder hash algorithms source result.prepared
        result.commitments.projection raw result.receipts plan,
      ∀ {p : Primitives} {f : Family (input source plan)}, Matches ok.toSelectedUse.supported f →
        Zcash.Pools.Orchard.Statement.Ironwood.Compatible p → Exclusions f → FixedBaseAgreement p →
        ∃ ws, Extracted (input source plan) f p ws ∧
          ∀ {T : Type} (t : T), ResidualConditions group algorithms source plan t ws →
            source.tail.balance = totalNet ws ∧ AcceptedHistory result.after ∧
            SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
            PoolNet group p pool tx (totalNet ws) ∧
            (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet ws :=
  Zcash.Chain.Historical.Ironwood.contribution observed parent provider adapter atTx present policy checked

end Installed

open Lean Zcash.Primitives.Pallas Zcash.Types Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Statement (Point)

example {bytes : ByteArray} {p : Point} (decoded : decodeBytes bytes = some p) :
    encode p = bytes := (decodeBytes_iff bytes p).mp decoded

deriving instance FromJson for Replay.Effect, Replay.Source, Replay.Boundary

private def startup : IO Unit := do
  let v : Hash32 := 0x2f70597a8e3d0f42f7a86a704f9bb232fe04a37f2b5a7c8c2aa7bd6e3af94367
  let sign : Hash32 := BitVec.ofNat 256 (2^255)
  unless addBytes v.toWireBytes (v ^^^ sign).toWireBytes == some Hash32.zero.toWireBytes do
    throw (IO.userError "linked Pallas inverse check failed")
  IO.println "ok: linked Pallas/Ironwood startup"

private def readJob (path : String) : IO (Replay.Source × Json) := do
  let job ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let source ← IO.ofExcept (job.getObjValAs? Replay.Source "source")
  return (source, job)

def main (args : List String) : IO Unit := do
  match args with
  | ["--startup"] => startup
  | ["--local", path] =>
    let (source, _) ← readJob path
    let some input := source.input | throw (IO.userError "unsupported Ironwood source")
    match checked : Local.check input with
    | .accepted =>
      let _accepted := Local.check_iff.mp checked
      IO.println "localAccept"
    | result => throw (IO.userError s!"expected local Ironwood acceptance, got {repr result}")
  | [path] =>
    let (source, job) ← readJob path
    let boundary ← IO.ofExcept (job.getObjValAs? Replay.Boundary "boundary")
    match Replay.run source boundary with
    | .formalAccept => IO.println "formalAccept"
    | _ => throw (IO.userError "expected a supported positive Ironwood job")
  | _ => throw (IO.userError "supply one Ironwood job path, optionally preceded by --local")
