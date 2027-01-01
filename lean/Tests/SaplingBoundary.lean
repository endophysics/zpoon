module
import all Init.Data.String.Defs

import Lean
import Zcash.Validation.Historical.SaplingAuthorizationExec
import Zcash.Validation.Historical.SaplingBalanceSpec
import Zcash.Block.Supported.Exec
import Zcash.Runtime.Historical.ScriptBackend
meta import Zcash.Validation.Historical.SaplingAuthorizationExec
meta import Zcash.Validation.Historical.SaplingBalanceSpec
meta import Zcash.Block.Supported.Exec
meta import Zcash.Runtime.Historical.ScriptBackend

namespace Tests.SaplingBoundary
open Lean Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.Digest.V5.Staged
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Encoding.Fields (Cursor)

private def subgroup : Point :=
  ⟨baseOfNat 0x273f910d9ecc1615d8618ed1d15fef4e9472c89ac043042d36183b2cb4d7ef51,
   baseOfNat 0x466a7e3a82f67ab1d32294fd89774ad6bc3332d0fa1ccd18a77a81f50667c8d7,
   BitVec.ofNat 256 0xc66a7e3a82f67ab1d32294fd89774ad6bc3332d0fa1ccd18a77a81f50667c8d7⟩
private def mixed : Point :=
  ⟨baseOfNat 0x4cae16458ad167325ad849363841e8b6bf4adb683fbb57d1c9e7c4d24b2810b0,
   baseOfNat 0x2d832918a6a702966017430a802a8d2e978a713205e18ee658857e09f998372a,
   BitVec.ofNat 256 0x2d832918a6a702966017430a802a8d2e978a713205e18ee658857e09f998372a⟩
private def torsion : Point :=
  ⟨0, baseOfNat 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000,
   BitVec.ofNat 256 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000⟩
private def fourBase : Point :=
  ⟨baseOfNat 0x53a48b709c20bb96663493d2caf5b18487871e338bc643640dfad1e95d4c1588,
   baseOfNat 0x62756110708e7927511f4279ecca6dacb4c01b099ea7f7207fcc1b20ef806cb1,
   BitVec.ofNat 256 0x62756110708e7927511f4279ecca6dacb4c01b099ea7f7207fcc1b20ef806cb1⟩
private def outcome (raw : Hash32) (u v : Nat) : String :=
  match readPoint Coordinates.group raw u v with
  | .ok _ => "accepted"
  | .error .smallOrder => "smallOrder"
  | .error .field => "field"
  | .error .point => "point"
  | .error e => reprStr e
private def emit (id family expected actual : String) : IO Unit := do
  unless actual == expected do throw (IO.userError s!"{id}: expected {expected}, got {actual}")
  let input := if family = "plan" then "v5-one-spend-one-output"
    else if family = "staged" then "two-layer-digest" else id
  IO.println ((Json.mkObj [("id", toJson id), ("input", toJson input),
    ("family", toJson ("sapling-boundary-" ++ family)),
    ("expected", toJson expected), ("actual", toJson actual)]).compress)

private def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def digest : Digest := ⟨bytes 32, by decide⟩
private def interpretation : Interpretation := fun _ _ => digest
private def node : Node := .parent .primitive (domain "0123456789abcdef")
  [.leaf .primitive (domain "0123456789abcdef") (bytes 1)]
private def scope : Scope := ⟨7, 2, 0, some 3, some 6⟩
private def exchange (mode : Nat) (requests : List Request) : Id (List Reply) :=
  match mode with
  | 1 => []
  | 2 => requests.map (fun r => ⟨r, bytes 31⟩)
  | 3 => requests.map (fun r => ⟨{r with job := r.job + 1}, bytes 32⟩)
  | 4 => (requests ++ requests.take 1).map (fun r => ⟨r, bytes 32⟩)
  | _ => requests.map (fun r => ⟨r, bytes 32⟩)
private def staged (mode limit : Nat) : Except Zcash.Transaction.Digest.V5.Staged.Error Digest :=
  runM (exchange mode) scope node limit

private def scheduleName : Zcash.Transaction.Digest.V5.Staged.Error → String
  | .batch .wrongCardinality => "batch.wrongCardinality"
  | .batch .digestWidth => "batch.digestWidth"
  | .batch .requestMismatch => "batch.requestMismatch"
  | .batch .inputLimit => "batch.inputLimit"
  | other => reprStr other

-- A complete decoded V5 occurrence, with a single Spend and Output. The
-- proofs/signatures are component fixtures, not a native cryptographic claim.
private def component : ByteArray :=
  let word := subgroup.representation.toWireBytes
  ByteArray.mk #[1] ++ word ++ bytes 32 ++ word ++ ByteArray.mk #[1] ++
    word ++ bytes 32 ++ word ++ bytes 580 ++ bytes 80 ++ bytes 8 ++ bytes 32 ++
    bytes 192 ++ bytes 64 ++ bytes 192 ++ bytes 64

private def wire : ByteArray :=
  let tx := ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26,
      0xb4, 0xd0, 0xd6, 0xc2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ component ++ ByteArray.mk #[0]
  bytes 140 ++ ByteArray.mk #[0, 1] ++ tx

private def job : Job := {
  kind := .sapling, height := 1, parentHash := 0, blockHash := 0, rawSha256 := 0,
  profileSha256 := "fixture", txIndex := 0, joinSplitIndex := 0, previousOutputs := [],
  sproutFrontier := ByteArray.empty, saplingFrontier := ByteArray.empty,
  sproutAnchorTrees := [], history := none }

private def fixtureProjection (wire : ByteArray := wire) : Except String MixedBlockProjection.Projection := do
  let view ← (Zcash.Block.Supported.decodeExact ⟨wire, 0, wire.size⟩).mapError reprStr
  let block : Block := ⟨0, 0, 0, 0, 0, 0, 0, 0, wire.size, []⟩
  return ⟨view, block⟩

private def fixtureReceipt (batch : SaplingBatch) : Receipt := {
  job := job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
  sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
  anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0,
  spendSignatures := 0, bindingSignatures := 0, saplingAuthorization := some batch }

private def planControl : IO Unit := do
  let projection ← match fixtureProjection with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"fixture decode: {e}")
  let some source := select projection job | throw (IO.userError "fixture occurrence not selected")
  let row := [subgroup.u.val, subgroup.v.val, subgroup.u.val, subgroup.v.val]
  let plan ← match buildPlan Coordinates.group interpretation source [row] [row] with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"fixture plan: {reprStr e}")
  let expectedSpend := [subgroup.u.val, subgroup.v.val, subgroup.u.val, subgroup.v.val, 0, 0, 0]
  let expectedOutput := [subgroup.u.val, subgroup.v.val, subgroup.u.val, subgroup.v.val, 0]
  let batch := plan.batch source
  let independent := batch.format == 5 && batch.balance == 0 &&
    batch.anchor == some 0 && batch.sighash == bytes 32 && batch.bindingKey == 1 &&
    batch.bindingSignature == bytes 64 &&
    (match batch.spends, batch.outputs with
      | [s], [o] => s.inputs == expectedSpend && o.inputs == expectedOutput &&
          s.cv == subgroup.representation && s.rk == subgroup.representation &&
          o.cv == subgroup.representation && o.ephemeralKey == subgroup.representation &&
          s.nullifier == 0 && o.cmu == 0 && s.proof == bytes 192 &&
          s.signature == bytes 64 && o.proof == bytes 192
      | _, _ => false)
  emit "plan-fixed-inputs" "plan" "true" (toString independent)
  let receipt := fixtureReceipt (plan.batch source)
  let pureResult := checkOne interpretation projection receipt
  let stagedResult : Except Zcash.Validation.Historical.SaplingAuthorization.Error Unit :=
    checkOneM (exchange 0) 7 projection receipt
  emit "plan-pure-staged" "plan" "true" (toString (match pureResult, stagedResult with
    | .ok (), .ok () => true | _, _ => false))
  let wrongReceipt := fixtureReceipt { batch with bindingKey := 0 }
  let wrongPure := checkOne interpretation projection wrongReceipt
  let wrongStaged : Except Zcash.Validation.Historical.SaplingAuthorization.Error Unit :=
    checkOneM (exchange 0) 7 projection wrongReceipt
  emit "plan-discrepancy" "plan" "discrepancy" (match wrongPure, wrongStaged with
    | .error .discrepancy, .error .discrepancy => "discrepancy" | _, _ => "unexpected")
  let tree ← match signingTree source with
    | .ok t => pure t
    | .error e => throw (IO.userError s!"fixture signing tree: {reprStr e}")
  let budgetResult := runM (exchange 0) (signingScope 7 source) tree 0
  emit "plan-budget" "plan" "batch.inputLimit" (match budgetResult with
    | .error e => scheduleName e | .ok _ => "unexpected")
  for (name, mode, expected) in [
      ("plan-missing", 1, "batch.wrongCardinality"),
      ("plan-width", 2, "batch.digestWidth"),
      ("plan-association", 3, "batch.requestMismatch"),
      ("plan-extra", 4, "batch.wrongCardinality")] do
    let result : Except Zcash.Validation.Historical.SaplingAuthorization.Error Unit :=
      checkOneM (exchange mode) 7 projection receipt
    emit name "plan" expected (match result with
      | .error (.schedule e) => scheduleName e | _ => "unexpected")
  let unavailable : Except String (Except Zcash.Validation.Historical.SaplingAuthorization.Error Unit) :=
    checkOneM (fun _ => .error "unavailable") 7 projection receipt
  emit "plan-unavailable" "plan" "provider.unavailable" (match unavailable with
    | .error "unavailable" => "provider.unavailable" | _ => "unexpected")

/-- Each resolved script commits its own CompactSize word. At the old
threshold, the original transaction is still well below 2 MB. -/
private def largeCase (v6 : Bool) (backend : Zcash.Runtime.Historical.ScriptBackend.Backend) : IO Unit := do
  let n := if v6 then 1680 else 1677
  let header := if v6 then ByteArray.mk #[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8]
    else ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26]
  let inputCount := ByteArray.mk #[0xfd, UInt8.ofNat n, UInt8.ofNat (n / 256)]
  let inputs := (List.range n).foldl (fun out i =>
    out ++ Hash32.toWireBytes (BitVec.ofNat 256 (i + 1)) ++ bytes 9) ByteArray.empty
  let header := header ++ ByteArray.mk #[0xb4, 0xd0, 0xd6, 0xc2] ++ bytes 8
  let body := header ++ inputCount ++ inputs ++ ByteArray.mk #[0] ++ component ++ bytes (if v6 then 2 else 1)
  let block := if v6 then bytes 140 ++ ByteArray.mk #[0, 2] ++ wire.extract 142 wire.size ++ body
    else bytes 140 ++ ByteArray.mk #[0, 1] ++ body
  let projection ← IO.ofExcept (fixtureProjection block)
  let script := (List.range 19).foldl (fun out _ => out ++ ByteArray.mk #[0x4d, 8, 2] ++ bytes 520 ++
    ByteArray.mk #[0x75]) ByteArray.empty ++ ⟨Array.replicate 43 0x61⟩ ++ ByteArray.mk #[0x51]
  let row : Output := ⟨1, script⟩
  let site := { job with txIndex := if v6 then 1 else 0, previousOutputs := List.replicate n row }
  let some source := select projection site | throw (IO.userError "large Sapling occurrence")
  let hint := [subgroup.u.val, subgroup.v.val, subgroup.u.val, subgroup.v.val]
  let plan ← IO.ofExcept ((buildPlan Coordinates.group hash source [hint] [hint]).mapError reprStr)
  let receipt := { fixtureReceipt (plan.batch source) with job := site }
  let saw ← IO.mkRef false
  let checked ← checkOneM (fun requests => do
    for request in requests do
      unless request.job == 7 && request.occurrence == site.txIndex && request.index == 0 &&
          request.signingRequest == some 3 && request.version == (if v6 then some 6 else none) do
        throw (IO.userError "large Sapling request lost its site")
      if request.stage == .v5ScriptPubKeys then
        unless request.input.size == n * 10003 &&
            (Batch.maxInputBytes < request.input.size) == v6 &&
            request.input.extract 0 3 == ByteArray.mk #[0xfd, 0x10, 0x27] do
          throw (IO.userError "large Sapling script schedule")
        saw.set true
    backend.blake requests) 7 projection receipt
  let .ok () := checked | throw (IO.userError s!"large Sapling native comparison: {reprStr checked}")
  unless ← saw.get do throw (IO.userError "missing Sapling script schedule")
  -- A changed resolved coin is not allowed to reuse the original receipt.
  let altered := { receipt with job := { site with previousOutputs :=
    { row with scriptPubKey := script.set! (script.size - 1) 0x52 } :: site.previousOutputs.drop 1 } }
  let .error .discrepancy := checkOne hash projection altered
    | throw (IO.userError "foreign Sapling parent script accepted")
  IO.println s!"Sapling V{if v6 then 6 else 5}: {n * 10003} source bytes, exact native digest and changed-parent refusal"

private def largeNative (path : String) : IO Unit := do
  let backend ← Zcash.Runtime.Historical.ScriptBackend.Backend.create path
  try
    largeCase false backend
    largeCase true backend
  finally backend.stop

private def mainCore : IO Unit := do
  planControl
  -- Model witnesses for the signed projection, not a proof or a verifier input.
  let output : OutputWitness := ⟨subgroup, 0, 6, 12, 0, 0⟩
  let ws : Witnesses := ⟨[], [output]⟩
  emit "negative-net" "balance" "-6" (toString ws.net)
  emit "negative-randomness" "balance" "-12" (toString (totalRandomness ws.spends ws.outputs))
  emit "cofactor-kernel" "cofactor" "true" (toString (decide
    (mixed ≠ subgroup ∧ Coordinates.group.scale 8 mixed = Coordinates.group.scale 8 subgroup ∧
     Coordinates.group.scale ((Int.ofNat jubjubR + 1) / 8) (Coordinates.group.scale 8 subgroup) = subgroup)))
  emit "subgroup" "admission" "accepted" (outcome subgroup.representation subgroup.u.val subgroup.v.val)
  emit "mixed-torsion" "admission" "accepted" (outcome mixed.representation mixed.u.val mixed.v.val)
  emit "identity" "admission" "smallOrder" (outcome 1 0 1)
  emit "order-two" "admission" "smallOrder" (outcome torsion.representation 0 torsion.v.val)
  emit "field-u" "representation" "field" (outcome 1 jubjubQ 1)
  emit "field-v" "representation" "field" (outcome 1 0 jubjubQ)
  emit "negative-zero" "representation" "point" (outcome (BitVec.ofNat 256 (2^255 + 1)) 0 1)
  emit "wrong-sign" "representation" "point" (outcome
    (BitVec.ofNat 256 0x466a7e3a82f67ab1d32294fd89774ad6bc3332d0fa1ccd18a77a81f50667c8d7)
    subgroup.u.val subgroup.v.val)
  emit "off-curve" "representation" "point" (outcome (BitVec.ofNat 256 (2^255 + 1)) 1 1)
  emit "full-group-scalar" "scalar" "true" (toString
    (decide (Coordinates.group.scale (Int.ofNat jubjubR) torsion = torsion) &&
     decide (Coordinates.group.scale (Int.ofNat jubjubR) subgroup = Coordinates.group.identity) &&
     decide (Coordinates.group.scale (Int.ofNat jubjubR) mixed = torsion)))
  emit "nonidentity-control" "admission" "true" (toString (decide (torsion ≠ Coordinates.group.identity) && !Coordinates.group.nonSmall torsion))
  emit "binding-positive" "binding" "true" (toString (decide
    (Coordinates.group.bindingKey [subgroup, subgroup, subgroup] [subgroup] 2 = Coordinates.group.identity)))
  emit "binding-negative" "binding" "true" (toString (decide
    (Coordinates.group.bindingKey [subgroup, subgroup, subgroup] [subgroup] (-2) = fourBase)))
  let unavailable : Except String (Except Zcash.Transaction.Digest.V5.Staged.Error Digest) :=
    runM (fun _ => .error "unavailable") scope node 100
  emit "provider-unavailable" "staged" "provider.unavailable" (match unavailable with
    | .error "unavailable" => "provider.unavailable" | _ => "unexpected")
  let positive := staged 0 100
  emit "staged-positive" "staged" "true" (toString (match positive with
    | .ok d => d.val == (node.eval interpretation).val
    | .error _ => false))
  for (name, mode, limit, expected) in [("budget", 0, 0, "batch.inputLimit"),
      ("missing", 1, 100, "batch.wrongCardinality"), ("width", 2, 100, "batch.digestWidth"),
      ("association", 3, 100, "batch.requestMismatch"), ("extra", 4, 100, "batch.wrongCardinality")] do
    emit name "staged" expected (match staged mode limit with
      | .error e => scheduleName e
      | .ok _ => "unexpected")

end Tests.SaplingBoundary

public def main : List String → IO Unit
  | [] => Tests.SaplingBoundary.mainCore
  | ["--native-digest-capacity", path] => Tests.SaplingBoundary.largeNative path
  | _ => throw (IO.userError "expected --native-digest-capacity <historical-canopy-reference>")
