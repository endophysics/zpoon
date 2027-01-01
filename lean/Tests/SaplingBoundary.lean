module
import all Init.Data.String.Defs

import Lean
import Zcash.Accounting.Historical
import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Validation.Historical.Types
import Zcash.Validation.Historical.SaplingAuthorizationExec
import Zcash.Validation.Historical.SaplingBalanceSpec
import Zcash.Block.Supported.Exec
import Zcash.Runtime.Historical.BranchRuntime
import Zcash.Primitives.Sha256.Exec
meta import Zcash.Validation.Historical.SaplingAuthorizationExec
meta import Zcash.Validation.Historical.SaplingBalanceSpec
meta import Zcash.Block.Supported.Exec
meta import Zcash.Runtime.Historical.BranchRuntime
meta import Zcash.Accounting.Historical
meta import Zcash.Validation.Historical.Types
meta import Zcash.Primitives.Sha256.Exec

namespace Tests.SaplingBoundary
open Lean Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.Digest.V5.Staged
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Encoding.Fields (Cursor appendCompactSize64 appendVarBytes appendVarBytes_size compactSizeWidth)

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

open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Upgrades.Historical (Era branchId)

deriving instance Repr for RejectReason, Unsupported, Zcash.Validation.Historical.Stage, RuleError

private def boundaryProfile : Zcash.Network.Historical.Profile :=
  ⟨"sapling-digest-boundary", String.ofList (List.replicate 64 '0'), {
    genesis := ⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩
    activations := ⟨some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 10, none, none⟩
    pow := ⟨48, 5, 0x07ffff * 256^28, 17, 16, 32, 150, 75, true, none⟩
    subsidy := ⟨2100000000000000, 625000000, 0, 840000, 1680000, 100, false,
      #[⟨"unused", ByteArray.empty⟩], 35000, #[], #[]⟩
    exceptions := ⟨7200, none, 0, false, none⟩
  }, false⟩

private def word (width value : Nat) : ByteArray :=
  Zcash.Encoding.Fields.appendLE ByteArray.empty width value

private def txHeader (version branch expiry : Nat) : ByteArray :=
  word 4 (0x80000000 + version) ++ word 4 (if version == 6 then 0xd884b698 else 0x26a7270a) ++
    word 4 branch ++ bytes 4 ++ word 4 expiry

private def point (i : Nat) : OutPoint := ⟨BitVec.ofNat 256 (i + 1), 0⟩
private def coinValue (i : Nat) : Int := Int.ofNat (i % 7 + 1)

private def maxScript : ByteArray :=
  (List.range 19).foldl (fun out _ => out ++ ByteArray.mk #[0x4d, 8, 2] ++ bytes 520 ++
    ByteArray.mk #[0x75]) ByteArray.empty ++ ⟨Array.replicate 43 0x61⟩ ++ ByteArray.mk #[0x51]

private def previousCoin (i : Nat) (script : ByteArray) : Utxo :=
  ⟨point i, ⟨coinValue i, script.set! 3 (UInt8.ofNat (i + 1))⟩, 1, false, 1⟩

open Zcash.Transaction.SignatureDigest in
private def scriptWidth (outputs : List V5.SpentOutput) :
    {n : Nat // (V5.scriptPubKeysMessage outputs).size = n ∧
                (V6.scriptPubKeysMessage outputs).size = n} :=
  let step := fun (n : Nat) (o : V5.SpentOutput) => n + compactSizeWidth o.scriptPubKey.size + o.scriptPubKey.size
  have size (out : ByteArray) (rows : List V5.SpentOutput) :
      (rows.foldl (fun acc o => appendVarBytes acc o.scriptPubKey) out).size =
        rows.foldl step out.size := by
    induction rows generalizing out with
    | nil => rfl
    | cons o os ih => rw [List.foldl_cons, List.foldl_cons, ih, appendVarBytes_size]
  ⟨outputs.foldl step 0, size ByteArray.empty outputs, size ByteArray.empty outputs⟩

-- Use the production split rule on the proved extent, without allocating a
-- request's payload. The equality is erased in the executable test.
private def pieceEnd (extent offset : Nat) :
    {after : Nat // ∀ r : Request, r.input.size = extent → ScriptBackend.streamEnd r offset = after} :=
  ⟨min (offset + ScriptBackend.streamChunkBytes) extent,
    by intro r width; simp only [ScriptBackend.streamEnd, width]⟩

/-- Maximize the input count in a two-transaction wire shape for the boundary
profile (48,5 Equihash). Use minimum transparent-input framing, a minimal V5
coinbase, and the smaller spend-only Sapling bundle with a transparent output.
Resolve all inputs against synthetic coins sharing one maximum-size script.
The dummy solution and authorization are not checked: this is not block
acceptance, and the test never materializes the full script leaf. -/
private def maximumScriptExtent (v6 : Bool) : IO Unit := do
  let version := if v6 then 6 else 5
  let height := if v6 then 10 else 6
  let branch := branchId (if v6 then .nu6_3 else .nu5)
  let header := word 4 4 ++ bytes 136 ++ appendCompactSize64 ByteArray.empty 36 ++ bytes 36
  let minOutput := bytes 9 -- value plus CompactSize(0)
  let coinbase := txHeader 5 branch height ++ ByteArray.mk #[1] ++ bytes 32 ++ word 4 0xffffffff ++
    ByteArray.mk #[2, UInt8.ofNat (0x50 + height), 0] ++ word 4 0xffffffff ++
    ByteArray.mk #[1] ++ minOutput ++ bytes 3
  let fixedStart := header ++ appendCompactSize64 ByteArray.empty 2 ++ coinbase ++ txHeader version branch 0
  let cv := subgroup.representation.toWireBytes
  let suffix := ByteArray.mk #[1] ++ minOutput ++ ByteArray.mk #[1] ++ cv ++ bytes 32 ++ cv ++
    ByteArray.mk #[0] ++ bytes (8 + 32 + 192 + 64 + 64) ++ bytes (if v6 then 2 else 1)
  let inputTail := bytes 9 -- outpoint index, CompactSize(0), sequence
  let inputWidth := (point 0).hash.toWireBytes.size + inputTail.size
  let cap := Zcash.Types.maxBlockBytes
  let looseCount := cap / inputWidth
  let overhead := fixedStart.size + compactSizeWidth looseCount + suffix.size
  let n := (cap - overhead) / inputWidth
  let count := appendCompactSize64 ByteArray.empty n
  let wireSize := overhead + n * inputWidth
  unless count.size == compactSizeWidth looseCount &&
      compactSizeWidth (n + 1) == count.size && wireSize ≤ cap && cap < wireSize + inputWidth &&
      n == 48_762 && wireSize == (if v6 then 1_999_990 else 1_999_989) do
    throw (IO.userError s!"unexpected maximal V{version} wire extent: {n} inputs, {wireSize} bytes")
  let mut raw := ((ByteArray.emptyWithCapacity wireSize).fastAppend fixedStart).fastAppend count
  let mut coins : UtxoTable := ∅
  let prior : Output := ⟨1, maxScript⟩
  for i in [:n] do
    let outpoint := point i
    raw := (raw.fastAppend outpoint.hash.toWireBytes).fastAppend inputTail
    coins := coins.insert outpoint ⟨outpoint, prior, 1, false, 1⟩
  raw := raw.fastAppend suffix
  unless raw.size == wireSize && prior.scriptPubKey.size == Zcash.Types.maxScriptBytes &&
      !unspendableOutput prior do
    throw (IO.userError "maximum script fixture does not match its wire budget")
  let projection ← IO.ofExcept ((MixedBlockProjection.decodeExact Zcash.Primitives.Sha256.hash hash
    ⟨raw, 0, raw.size⟩).mapError reprStr)
  let some tx := projection.block.transactions[1]? | throw (IO.userError "missing maximum Sapling tx")
  -- Resolve from decoded outpoints without running the unrelated quadratic
  -- duplicate-input check in block preparation.
  let (_, resolved, total, _) ← IO.ofExcept ((spendInputs boundaryProfile.consensus height tx coins
    tx.inputs).mapError reprStr)
  let some source := select projection { job with height, txIndex := 1, previousOutputs := resolved }
    | throw (IO.userError "missing maximum Sapling signing occurrence")
  let site := signingScope 7 source
  unless source.transaction.branch == branch && total == Int.ofNat n && resolved.length == n &&
      site.occurrence == 1 && site.signingRequest == some 3 &&
      site.version == (if v6 then some 6 else none) do
    throw (IO.userError "incorrect maximum resolved signing context")
  let extent ← match source.transaction with
    | .v5 view => do
      let ctx := V5SignatureDigest.shieldedContext source.job.previousOutputs
      IO.ofExcept ((Zcash.Transaction.SignatureDigest.V5.checkContext view ctx).mapError reprStr)
      pure (scriptWidth ctx.previousOutputs).val
    | .v6 view => do
      let ctx := V6SignatureDigest.shieldedContext source.job.previousOutputs
      IO.ofExcept ((Zcash.Transaction.SignatureDigest.V6.checkContext view ctx).mapError reprStr)
      pure (scriptWidth ctx.previousOutputs).val
  let mut offset := 0
  let mut pieces := 0
  let mut tail := 0
  while offset < extent do
    let after := (pieceEnd extent offset).val
    tail := after - offset
    offset := after
    pieces := pieces + 1
  let scriptCap := Zcash.Types.maxScriptBytes
  let ceiling := looseCount * (compactSizeWidth scriptCap + scriptCap)
  unless extent == 487_766_286 && extent > Batch.maxInputBytes && extent < ceiling &&
      offset == extent && pieces == 466 && tail == 178_446 do
    throw (IO.userError s!"unexpected V{version} script stream: {extent} bytes, {pieces} pieces, tail {tail}")
  IO.println s!"Sapling V{version}: {n} resolved inputs, {wireSize} wire bytes \
    ({overhead} fixed including the {count.size}-byte input count); \
    {extent} framed script bytes in {pieces} pieces ({tail}-byte tail); \
    conservative ceiling {ceiling} bytes (synthetic 48,5 wire and UTXOs; not block acceptance)"

/-- Exercise the ordinary V5 frontier immediately below the piece limit, and
the wide V6 frontier immediately above it, from actual preparation. This is
a digest regression with a synthetic parent and dummy Sapling authorization
bytes, not a proof, a historical block fixture, or a block acceptance test. -/
private def largeCase (v6 : Bool) (p : Providers) : IO Unit := do
  let n := if v6 then 1678 else 1677
  let height := if v6 then 10 else 6
  let era : Era := if v6 then .nu6_3 else .nu5
  let expectedBranch := if v6 then 0x37a5165b else 0xc2d6d0b4
  let version := if v6 then 6 else 5
  let consensus := boundaryProfile.consensus
  let .selected policy := Zcash.Upgrades.Historical.selectPolicy boundaryProfile ⟨⟨height - 1⟩, height⟩
    | throw (IO.userError "boundary deployment not selected")
  unless policy.era == era && branchId policy.era == expectedBranch do
    throw (IO.userError "unexpected boundary upgrade or branch")
  let fees := (List.range n).foldl (fun total i => total + coinValue i) 0
  let some (subsidy, reward) := checkedNsmAccounting
      policy.rewards consensus height fees 0
    | throw (IO.userError "boundary coinbase reward")
  let claim := subsidy + reward.minerFees -
    deferredNetChange policy.rewards consensus height subsidy
  let coinbase := txHeader 5 expectedBranch height ++ ByteArray.mk #[1] ++
    bytes 32 ++ word 4 0xffffffff ++ ByteArray.mk #[2, UInt8.ofNat (0x50 + height), 0] ++
    word 4 0xffffffff ++ ByteArray.mk #[1] ++ word 8 claim.toNat ++ ByteArray.mk #[1, 0x51] ++ bytes 3
  let inputs := (List.range n).foldl (fun out i =>
    (out.fastAppend (point i).hash.toWireBytes).fastAppend (bytes 9)) (ByteArray.emptyWithCapacity (n * 41))
  let body := txHeader version expectedBranch 0 ++ ByteArray.mk #[0xfd] ++ word 2 n ++
    inputs ++ ByteArray.mk #[0] ++ component ++ bytes (if v6 then 2 else 1)
  let parentHash : Hash32 := 0x1234
  let raw := word 4 4 ++ parentHash.toWireBytes ++ bytes 64 ++ word 4 2 ++ word 4 0x1f07ffff ++
    bytes 32 ++ ByteArray.mk #[0, 2] ++ coinbase ++ body
  let projection ← IO.ofExcept ((MixedBlockProjection.decodeExact Zcash.Primitives.Sha256.hash hash
    ⟨raw, 0, raw.size⟩).mapError reprStr)
  let parent := genesisState boundaryProfile { projection.block with
    hash := parentHash, parentHash := 0, time := 1, transactions := [] } 0
  let script := maxScript
  let utxos := (List.range n).foldl (fun (table : UtxoTable) i =>
    let coin := previousCoin i script
    table.insert coin.point coin) ∅
  let parent := { parent with height := height - 1, utxos, transparentValueBalance := fees }
  let prepare := fun state => IO.ofExcept ((prepareBlock state projection.block 2).mapError reprStr)
  let find (prepared : Prepared) : IO Occurrence := do
    let some site := prepared.jobs.find? (fun (j : Job) => j.kind == .sapling && j.txIndex == 1)
      | throw (IO.userError "boundary Sapling job missing from preparation")
    let some source := select projection site | throw (IO.userError "boundary Sapling occurrence missing")
    unless prepared.era == era && source.transaction.branch == expectedBranch &&
        site.height == height && site.parentHash == parentHash && site.blockHash == projection.block.hash &&
        (prepared.scriptContexts[1]?) == some site.previousOutputs && site.previousOutputs.length == n do
      throw (IO.userError "boundary job lost the resolved occurrence")
    pure source
  let source ← find (← prepare parent)
  let hint := [subgroup.u.val, subgroup.v.val, subgroup.u.val, subgroup.v.val]
  let plan ← IO.ofExcept ((buildPlan Coordinates.group hash source [hint] [hint]).mapError reprStr)
  let receipt := { fixtureReceipt (plan.batch source) with job := source.job }
  let trace ← IO.mkRef []
  let run (receipt : Receipt) : IO (Except Zcash.Validation.Historical.SaplingAuthorization.Error Unit × Nat) := do
    let schedule ← IO.mkRef (#[] : Array (Bool × Bool × Nat))
    let dispatch (requests : List Request) : Transport (List Reply) := do
      let wide := saplingPartition requests
      let checkFrontier : IO (Bool × Bool) := do
        let mut scriptLeaf := false
        let mut root := false
        let some first := receipt.job.previousOutputs.head? | throw (IO.userError "missing resolved script")
        for request in requests do
          unless request.job == 7 && request.occurrence == receipt.job.txIndex && request.index == 0 &&
              request.signingRequest == some 3 && request.version == (if v6 then some 6 else none) do
            throw (IO.userError "native Sapling request lost its site")
          root := root || request.stage == (if v6 then Batch.Stage.v6Signature else Batch.Stage.v5Signature)
          if request.stage == Batch.Stage.v5ScriptPubKeys then
            unless request.input.size == n * 10003 &&
                (Batch.maxInputBytes < request.input.size) == v6 &&
                request.input.extract 0 3 == ByteArray.mk #[0xfd, 0x10, 0x27] &&
                request.input[6]! == first.scriptPubKey[3]! && request.input[10009]! == 2 do
              throw (IO.userError "unexpected resolved script schedule")
            scriptLeaf := true
        unless wide == (scriptLeaf && v6) do throw (IO.userError "unexpected dispatcher partition")
        pure (scriptLeaf, root)
      let (scriptLeaf, root) ← liftM checkFrontier
      let replies ← blakeExchange p trace requests
      let audit : IO Unit := do
        let ordinaryAudit ← trace.swap []
        unless ordinaryAudit.length == (if wide then 0 else 1) do
          throw (IO.userError "native dispatcher did not take the selected adapter")
        schedule.modify (·.push (scriptLeaf, root, requests.length))
      liftM audit
      pure replies
    let checked ← (checkOneM dispatch 7 projection receipt).run
    let result ← match checked with
      | .ok result => pure result
      | .error e => throw (IO.userError s!"native Sapling transport: {BranchProbe.code e}")
    let observed ← schedule.get
    unless observed.countP (·.1) == 1 && observed.countP (·.2.1) == 1 &&
        (observed[0]?).any (fun row => row.1 && row.2.2 > 1) &&
        (observed.back?).any (·.2.1) do
      throw (IO.userError "native Sapling dependency order or multiplicity")
    pure (result, observed.size)
  let (.ok (), ordinaryAndWide) ← run receipt | throw (IO.userError "native Sapling digest mismatch")
  let originalCoin := previousCoin 0 script
  let changedCoin := { originalCoin with output := { originalCoin.output with
    scriptPubKey := originalCoin.output.scriptPubKey.set! 3 0xff } }
  let changed ← find (← prepare { parent with utxos := utxos.insert changedCoin.point changedCoin })
  -- Re-resolve the identical transaction against a different parent coin.
  -- Keep the old digest, but use the newly prepared canonical job.
  let (.error .discrepancy, _) ← run { receipt with job := changed.job }
    | throw (IO.userError "native Sapling check accepted a foreign parent script")
  IO.println s!"Sapling V{version} branch {expectedBranch}, tx 1, {raw.size} block bytes, {n} resolved inputs,\
    \n  {n * 10003} framed script bytes, {ordinaryAndWide - (if v6 then 1 else 0)} ordinary and\
    \n  {if v6 then 1 else 0} wide frontiers: exact digest {Zcash.Runtime.LegacyIdentity.encodeHex plan.message.val},\
    \n  changed-parent discrepancy (synthetic preparation; not block acceptance)"

private def largeNative (sha blake native : String) : IO Unit := do
  let p : Providers := {
    sha, blake
    history := ← History.Backend.create native
    note := ← NoteTree.Backend.create native
    sapling := ← NoteTree.Backend.createSapling native
    localHash := false
    sequence := ← IO.mkRef 0
    actionMode := .native
    checkAction := fun _ => .unsupported }
  largeCase false p
  largeCase true p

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
  | ["--maximum-script-extent"] =>
    Tests.SaplingBoundary.maximumScriptExtent false *> Tests.SaplingBoundary.maximumScriptExtent true
  | ["--native-digest-capacity", sha, blake, native] => Tests.SaplingBoundary.largeNative sha blake native
  | _ => throw (IO.userError "expected --maximum-script-extent or --native-digest-capacity <sha256-batch> <blake2b256-batch> <historical-canopy-reference>")
