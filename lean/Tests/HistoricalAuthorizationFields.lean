module

import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import Zcash.Validation.Historical.AuthorizationFieldFailure
import Zcash.Pools.Orchard.WireV5.Exec
import Zcash.Pools.Sapling.WireV5.Exec
import Zcash.Pools.Sapling.WireV4.Exec
meta import Zcash.Validation.Historical.RedJubjub.Route
meta import Zcash.Validation.Historical.SaplingGroth16.LocalV4
meta import Zcash.Validator.Historical.Cause
meta import Zcash.Pools.Orchard.WireV5.Exec
meta import Zcash.Pools.Sapling.WireV5.Exec
meta import Zcash.Pools.Sapling.WireV4.Exec

namespace Tests.HistoricalAuthorizationFields

open Zcash.Types Zcash.Encoding.Fields Zcash.Validation.Historical
open Zcash.Pools.Sapling Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Validator.Historical

private def require (condition : Bool) (detail : String) : IO Unit := do
  unless condition do throw (IO.userError detail)

private def words (values : List Hash32) : ByteArray :=
  values.foldl (fun bytes value => value.appendWireBytes bytes) ByteArray.empty

private def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def job (kind : JobKind) : Job := {
  kind, height := 1, parentHash := 0, blockHash := 0, rawSha256 := 0, profileSha256 := "",
  txIndex := 3, joinSplitIndex := 0, previousOutputs := [], sproutFrontier := ByteArray.empty,
  saplingFrontier := ByteArray.empty, sproutAnchorTrees := [], history := none }

private def actionWire (rk : Hash32) : ByteArray :=
  let key := Zcash.Primitives.Pallas.spendBase.representation
  (words [0, 0, rk, 0, key]).fastAppend
    (zeroBytes (Zcash.Pools.Orchard.WireV5.Action.wireBytes - 5 * 32))

private def actionFields : IO Unit := do
  let bytes := (actionWire Zcash.Primitives.Pallas.spendBase.representation).fastAppend (actionWire 0)
  let read := Zcash.Pools.Orchard.WireV5.Action.read
  let (first, rest) ← IO.ofExcept ((read ⟨bytes, 0, bytes.size⟩).mapError reprStr)
  let (second, _) ← IO.ofExcept ((read rest).mapError reprStr)
  let auth : Span := ⟨0, 0⟩
  let decoder := Zcash.Validation.Historical.Pallas.decoder
  let check := ActionAuthorization.buildRows decoder 0 0 none
  let .ok good := check [first] [auth] | throw (IO.userError "identity cv was not admitted")
  let some represented := good.val.head? | throw (IO.userError "missing checked first Action")
  require (decide (represented.inputs.cv = .identity)) "identity cv was not retained"
  let .error reason := check [first, second] [auth, auth] | throw (IO.userError "identity rk was admitted")
  require (decide (reason = .atAction 1 (.pointIdentity .spendKey))) "wrong Action field location"
  let cause := Branch.Failure.localAction (.plan (job .orchardVerify) reason)
  require (decide ((branchError cause).rejection = some cause ∧
    branchSite cause = ⟨.action, some 3, some 1⟩)) "lost original Action failure in public projection"
  let mismatch := Branch.Failure.localAction (.plan (job .orchardVerify) (.atAction 1 (.pointMismatch .spendKey)))
  require (decide ((branchError mismatch).category = .operational)) "decoder disagreement became invalid source"

private def saplingKey (modern : Bool) (key : Hash32) (issue : SaplingAuthorization.PointIssue) : IO Unit := do
  let cv := RedJubjub.group.spendBase.representation
  let expected := SaplingAuthorization.Error.pointAt .spendKey 1 issue
  let reason ← if modern then do
      let bytes := (words [cv, 0, cv]).fastAppend (words [cv, 0, key])
      let (first, rest) ← IO.ofExcept ((WireV5.Spend.read ⟨bytes, 0, bytes.size⟩).mapError reprStr)
      let (second, _) ← IO.ofExcept ((WireV5.Spend.read rest).mapError reprStr)
      let .error reason := RedJubjub.collect (fun i r => RedJubjub.spend (some 0) r (some i)) 0 [first, second]
        | throw (IO.userError "invalid V5 Sapling rk was admitted")
      pure reason
    else do
      let row := fun rk => (words [cv, 0, 0, rk]).fastAppend (zeroBytes (WireV4.Spend.wireBytes - 4 * 32))
      let bytes := (row cv).fastAppend (row key)
      let (first, rest) ← IO.ofExcept ((WireV4.Spend.read ⟨bytes, 0, bytes.size⟩).mapError reprStr)
      let (second, _) ← IO.ofExcept ((WireV4.Spend.read rest).mapError reprStr)
      let .error reason := RedJubjub.collect SaplingGroth16.readSpend 0 [first, second]
        | throw (IO.userError "invalid V4 Sapling rk was admitted")
      pure reason
  require (decide (reason = expected)) s!"wrong Sapling field and location: {reprStr reason}"
  let j := job .sapling
  let cause := Branch.localSaplingFailure (.authorization (.authorization j (.signature (.fields j reason))))
  require (decide ((branchError cause).rejection = some (.localSapling j (.point .spendKey 1 issue)) ∧
    branchSite cause = ⟨.sapling, some 3, some 1⟩)) "lost original Sapling point failure in public projection"

public def run : IO Unit := do
  actionFields
  for modern in [false, true] do
    saplingKey modern (BitVec.ofNat 256 (2^256 - 1)) .invalidEncoding
    saplingKey modern RedJubjub.group.identity.representation .smallOrder
  IO.println "Action cv/rk identity; V4/V5 Sapling malformed/small-order rk; original indices and public causes passed"

end Tests.HistoricalAuthorizationFields

public def main : IO Unit := Tests.HistoricalAuthorizationFields.run
