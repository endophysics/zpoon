module

import Lean.Data.Json
import Tests.WireV1BlockFixtures
import Zcash.Validation.Historical.HistoryExec
meta import Tests.WireV1BlockFixtures
meta import Zcash.Validation.Historical.HistoryExec

namespace Tests.HistorySourceControls

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.CheckedHistory
open Lean Zcash.Network.Historical Zcash.Commitments.History

private def header := Tests.WireV1BlockFixtures.header

-- Structural transactions only: fixed V4 wire footprints plus the conditional
-- binding signature, authored independently of any writer and not admitted.
private def v4 (spends outputs : Bool) : ByteArray :=
  ⟨#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89] ++ Array.replicate 18 0 ++
    (if spends then #[1] ++ Array.replicate 384 0x31 else #[0]) ++
    (if outputs then #[1] ++ Array.replicate 948 0x42 else #[0]) ++ #[0] ++
    (if spends || outputs then Array.replicate 64 0x53 else #[])⟩

private def raw := header ++ ⟨#[4]⟩ ++ v4 false false ++ v4 true false ++ v4 false true ++ v4 true true

-- Test interpretation only. All bytes participate; the independent consumer
-- reconstructs the fixture bytes rather than deriving expectations from Lean.
private def fingerprint (bytes : ByteArray) : Hash32 :=
  bytes.data.foldl (fun (acc : Hash32) byte => acc * 257 + BitVec.ofNat 256 (byte.toNat + 1)) 0

private def headerId (bytes : ByteArray) : Hash32 := fingerprint bytes ^^^ 1

private def hashField (first last : Nat) : Hash32 := BitVec.ofNat 256 (first + last * 256 ^ 31)

private def empty : Transaction :=
  ⟨0, 4, true, 0x892f2085, 0, 29, 0, [], [], by decide, [], 0, [], [], none, none, none, none⟩

private def active : Transaction := { empty with saplingCommitments := [42] }

private def projected : Block where
  rawSha256 := fingerprint raw
  hash := headerId header
  parentHash := hashField 0x11 0x91
  version := 5
  time := 0x12345678
  nBits := 0x2007ffff
  merkleRoot := hashField 0x22 0x92
  commitment := hashField 0x33 0x93
  rawSize := raw.size
  transactions := [empty, active, active, active]

private def fill (n : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate n byte⟩

-- Structural effects followed by their separated authorizing material.
private def sapling (spends outputs : Bool) : ByteArray :=
  (if spends then ⟨#[1]⟩ ++ fill 96 0x31 else ⟨#[0]⟩) ++
  (if outputs then ⟨#[1]⟩ ++ fill 756 0x42 else ⟨#[0]⟩) ++
  (if spends || outputs then fill 8 0 else ByteArray.empty) ++
  (if spends then fill 32 0x51 ++ fill 192 0x52 ++ fill 64 0x53 else ByteArray.empty) ++
  (if outputs then fill 192 0x54 else ByteArray.empty) ++
  (if spends || outputs then fill 64 0x55 else ByteArray.empty)

private def actions (n : Nat) (flags marker : UInt8) : ByteArray :=
  ⟨#[UInt8.ofNat n]⟩ ++
    (if n == 0 then ByteArray.empty else
      fill (820 * n) marker ++ ⟨#[flags]⟩ ++ fill 8 0 ++ fill 32 (marker + 1) ++
        ⟨#[1, marker + 2]⟩ ++ fill (64 * n) (marker + 3) ++ fill 64 (marker + 4))

private def modern (six spends outputs : Bool) (orchard ironwood : ByteArray) : ByteArray :=
  (if six then ⟨#[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8]⟩
    else ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26]⟩) ++
    ⟨#[0x5b, 0x16, 0xa5, 0x37]⟩ ++ fill 10 0 ++ sapling spends outputs ++ orchard ++
    (if six then ironwood else ByteArray.empty)

private def rawBlock (txs : List ByteArray) : ByteArray :=
  txs.foldl (· ++ ·) (header ++ ⟨#[UInt8.ofNat txs.length]⟩)

private def noActions : ByteArray := ⟨#[0]⟩

private def v5Both := modern false true true (actions 2 0 0x61) noActions
private def rawV5 := rawBlock
  [modern false false false noActions noActions, modern false true false noActions noActions,
   modern false false true noActions noActions, v5Both, v5Both]

private def ironOnly := modern true false false noActions (actions 3 4 0x81)
private def rawV6 := rawBlock
  [modern true false false noActions noActions,
   modern true false false (actions 2 1 0x62) noActions, ironOnly,
   modern true true true (actions 1 2 0x63) (actions 2 0 0x82), ironOnly]

private def bundle : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨false, false, 0, 81, [⟨11, 101⟩], 1, false⟩

private def modernProjection (six spends outputs orchard ironwood : Bool) : Transaction :=
  { empty with
    version := if six then 6 else 5
    versionGroupId := if six then 0xd884b698 else 0x26a7270a
    expiryHeight := 0
    consensusBranchId := some 0x37a5165b
    saplingSpends := if spends then [⟨44, 43⟩] else []
    saplingCommitments := if outputs then [42] else []
    orchard := if orchard then some bundle else none
    ironwood := if ironwood then some bundle else none }

private def v5Empty := modernProjection false false false false false
private def v5Spend := modernProjection false true false false false
private def v5Output := modernProjection false false true false false
private def v5Multi := modernProjection false true true true false

private def v6Empty := modernProjection true false false false false
private def v6Orchard := modernProjection true false false true false
private def v6Iron := modernProjection true false false false true
private def v6All := modernProjection true true true true true

private def rebound (bytes : ByteArray) (txs : List Transaction) : Block :=
  { projected with rawSha256 := fingerprint bytes, rawSize := bytes.size, transactions := txs }

private def projectedV5 := rebound rawV5 [v5Empty, v5Spend, v5Output, v5Multi, v5Multi]
private def projectedV6 := rebound rawV6 [v6Empty, v6Orchard, v6Iron, v6All, v6Iron]

private def activityJson (a : Activity) : Json := toJson [a.sapling, a.orchard, a.ironwood]
private def countsJson (c : Counts) : Json := toJson [c.sapling, c.orchard, c.ironwood]

-- Version, effect cardinalities and original action flags are observed from
-- decoding, separately from the Boolean history activity calculation.
private def wireMaterial : Zcash.Transaction.Supported.View → Json
  | .v4 tx => toJson [toJson (4 : Nat), toJson tx.spends.length, toJson tx.saplingOutputs.length,
      toJson (0 : Nat), Json.null, toJson (0 : Nat), Json.null]
  | .v5 tx => toJson [toJson (5 : Nat), toJson tx.sapling.spends.length, toJson tx.sapling.outputs.length,
      toJson tx.orchard.actions.length, toJson (tx.orchard.tail.map (·.flags.toNat)),
      toJson (0 : Nat), Json.null]
  | .v6 tx => toJson [toJson (6 : Nat), toJson tx.sapling.spends.length, toJson tx.sapling.outputs.length,
      toJson tx.orchard.actions.length, toJson (tx.orchard.tail.map (·.flags.toNat)),
      toJson tx.ironwood.actions.length, toJson (tx.ironwood.tail.map (·.flags.toNat))]
  | _ => Json.null

private def emit (id : String) (fields : List (String × Json)) : IO Unit :=
  IO.println ("history-case: " ++ (Json.mkObj (("id", toJson id) :: fields)).compress)

private def rawCase (id : String) (bytes : ByteArray) (block : Block) : IO Unit := do
  let outcome := match checkRawFields headerId fingerprint bytes block with
    | .ok _ => "accepted"
    | .error .rawMismatch => "rawMismatch"
    | .error .rawFraming => "rawFraming"
    | .error _ => "unexpectedError"
  let (material, wire, counts, headerBinding) :=
    match Zcash.Block.Supported.decodeExact ⟨bytes, 0, bytes.size⟩ with
    | .error _ => (Json.null, Json.null, Json.null, Json.null)
    | .ok view =>
      (toJson (view.transactions.map wireMaterial), toJson (view.transactions.map (activityJson ∘ wireActivity)),
        countsJson (countActivities wireActivity view.transactions),
        toJson (decide (RawHeaderMatches headerId fingerprint bytes view.header block)))
  emit id [
    ("outcome", toJson outcome), ("raw_size", toJson bytes.size),
    ("fingerprint", toJson (fingerprint bytes).toNat), ("header_binding", headerBinding),
    ("wire_material", material), ("wire_activity", wire), ("wire_counts", counts),
    ("projected_activity", toJson (block.transactions.map (activityJson ∘ projectedActivity))),
    ("projected_counts", countsJson (countActivities projectedActivity block.transactions))]

private def configured : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 2, some 4, some 6, some 8, some 106, some 108,
    some 280, some 296, some 412, some 420, some 480, none⟩,
   ⟨200, 9, 0, 17, 16, 32, 150, 75, false, some 299187⟩,
   ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false, #[], 6, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, some 408, none, none⟩

-- Supplied state/receipts, not an admission witness. The same structurally
-- bound V5 projection feeds the actual execution-side window and leaf APIs.
private def before : State :=
  { profile := ⟨"raw-source", "", configured, false⟩, height := 420, tip := projectedV5.parentHash
    chainWork := 0, headers := #[], utxos := ∅
    sprout := ⟨⟨0, ByteArray.empty, 0⟩, ∅, ∅, 0⟩, sapling := emptyOrchardState
    history := none, transparentValueBalance := 0, deferredValueBalance := 0, «prefix» := ∅ }

private def prepared : Prepared :=
  { block := projectedV5, before, era := .nu6_3, candidateUtxos := ∅
    candidateSproutNullifiers := ∅, candidateSaplingNullifiers := ∅, scriptContexts := []
    feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }

private def tree (root : Hash32) : TreeState := ⟨root, ByteArray.empty, 0⟩

private def completed : Completion :=
  { sigops := 0, sprout := tree 0, sapling := tree 11, orchard := tree 22, ironwood := tree 33
    trace := [], history := none, recovered := [] }

private def poolJson (p : PoolSummary) : Json := toJson [p.firstRoot.toNat, p.lastRoot.toNat, p.txCount]

private def epochCase : IO Unit := do
  let chosen := windowAt before.profile.consensus (before.height + 1)
  let leaf := do
    checkRawFields headerId fingerprint rawV5 prepared.block
    let selected ← selectWindows prepared
    candidateLeaf prepared completed selected.next
  let (status, node) := match leaf with
    | .ok (some (_, node)) =>
      ("leaf", Json.mkObj [
        ("heights", toJson [node.firstHeight, node.lastHeight]),
        ("commitment", toJson node.subtreeCommitment.toNat),
        ("sapling", poolJson node.sapling), ("orchard", toJson (node.orchard.map poolJson)),
        ("ironwood", toJson (node.ironwood.map poolJson))])
    | .ok none => ("noLeaf", Json.null)
    | .error _ => ("error", Json.null)
  emit "v5-in-v3-window" [
    ("fingerprint", toJson prepared.block.rawSha256.toNat),
    ("versions", toJson (prepared.block.transactions.map (·.version))),
    ("window", toJson (chosen.map fun w =>
      let format : Nat := match w.epoch.format with | .v1 => 1 | .v2 => 2 | .v3 => 3
      [format, w.epoch.branch.toNat, w.start])),
    ("outcome", toJson status), ("node", node)]

#eval show IO Unit from do
  rawCase "v4-structural" raw projected
  rawCase "v4-moved-activity" raw { projected with transactions := [active, empty, active, active] }
  rawCase "v4-missing-occurrence" raw { projected with transactions := [empty, active, active] }
  rawCase "v4-wrong-header-id" raw { projected with hash := projected.hash ^^^ 1 }
  -- Bind both interpreted hashes to the altered bytes; only the projected
  -- time is wrong.
  let wrongTime := raw.set! 100 0x79
  rawCase "v4-wrong-time-rebound" wrongTime
    { projected with hash := headerId (wrongTime.extract 0 header.size)
                     rawSha256 := fingerprint wrongTime }
  rawCase "v4-wrong-fingerprint" (raw.set! (raw.size - 1) 0x54) projected
  rawCase "v4-trailing-byte" (raw.push 0) projected
  rawCase "v5-structural" rawV5 projectedV5
  rawCase "v5-moved-activity" rawV5
    { projectedV5 with transactions := [v5Spend, v5Empty, v5Output, v5Multi, v5Multi] }
  rawCase "v5-missing-duplicate" rawV5
    { projectedV5 with transactions := [v5Empty, v5Spend, v5Output, v5Multi] }
  rawCase "v6-structural" rawV6 projectedV6
  rawCase "v6-swapped-pool-occurrences" rawV6
    { projectedV6 with transactions := [v6Empty, v6Iron, v6Orchard, v6All, v6Iron] }
  epochCase
end Tests.HistorySourceControls
