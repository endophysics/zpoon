module

import Zcash.Commitments.History.FrontierExec
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Commitments.History.FrontierExec
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.HistoryNumericControls

open Lean Zcash.Types Zcash.Commitments.History
open Zcash.Encoding.Fields (DecodeError)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Runtime.LegacyIdentity (encodeHex)

private def emit (id : String) (fields : List (String × Json)) : IO Unit :=
  IO.println ("history-case: " ++ (Json.mkObj (("id", toJson id) :: fields)).compress)

private def blockWord (byte : Nat) : Hash32 :=
  BitVec.ofNat 256 (byte * ((2 ^ 256 - 1) / 255))

private def fixture (format : Zcash.Commitments.History.Format) (right := false) : LeafInput :=
  let shift := if right then 1 else 0
  let pool (root count : Nat) : PoolLeaf := ⟨blockWord (root + shift), count⟩
  ⟨blockWord (0x10 + shift), 0x12345678 + shift, 0x03000002, 17 + shift,
    pool 0x21 (if right then 2 else 3),
    if format = .v1 then none else some (pool 0x31 (if right then 4 else 5)),
    if format = .v3 then some (pool 0x41 (if right then 6 else 7)) else none⟩

private def poolCounts (node : Node) : Json := Json.mkObj [
  ("sapling", toJson node.sapling.txCount),
  ("orchard", toJson (node.orchard.map PoolSummary.txCount)),
  ("ironwood", toJson (node.ironwood.map PoolSummary.txCount))]

private def metadata (node : Node) : Json :=
  let pool (summary : PoolSummary) := Json.mkObj [
    ("firstRoot", toJson (encodeHex summary.firstRoot.toWireBytes)),
    ("lastRoot", toJson (encodeHex summary.lastRoot.toWireBytes)),
    ("count", toJson summary.txCount)]
  Json.mkObj [
    ("commitment", toJson (encodeHex node.subtreeCommitment.toWireBytes)),
    ("times", toJson [node.firstTime, node.lastTime]),
    ("bits", toJson [node.firstBits, node.lastBits]),
    ("heights", toJson [node.firstHeight, node.lastHeight]),
    ("sapling", pool node.sapling), ("orchard", node.orchard.elim Json.null pool),
    ("ironwood", node.ironwood.elim Json.null pool), ("work", toJson node.work)]

private def decodeFailure (error : DecodeError) : Json := Json.mkObj [
  ("error", toJson (match error with
    | .outOfRange => "outOfRange"
    | .truncated => "truncated"
    | .nonCanonical => "nonCanonical"
    | other => reprStr other))]

private def wire (format : Zcash.Commitments.History.Format) (encoded : Except DecodeError ByteArray) : Json :=
  match encoded with
  | .error error => decodeFailure error
  | .ok raw =>
    -- The bounded reader must consume just the node, not the surrounding bytes.
    let framed := ⟨#[0x7e]⟩ ++ raw ++ ⟨#[0xd3, 0x29]⟩
    let decoded := match readNode format ⟨framed, 1, framed.size⟩ with
      | .error error => decodeFailure error
      | .ok (node, next) => Json.mkObj [
        ("node", metadata node), ("position", toJson next.position),
        ("limit", toJson next.limit), ("remaining", toJson next.remaining)]
    let bounded := match readNode format ⟨framed, 1, raw.size⟩ with
      | .error error => decodeFailure error
      | .ok (node, _) => metadata node
    Json.mkObj [("preimage", toJson (encodeHex raw)), ("reader", decoded), ("shortView", bounded)]

private def compactNode (node : Node) (value : Nat) : Node :=
  let count (pool : PoolSummary) := { pool with txCount := value }
  { node with
    firstHeight := value, lastHeight := value, sapling := count node.sapling
    orchard := node.orchard.map count, ironwood := node.ironwood.map count }

private inductive Pool where
  | sapling | orchard | ironwood
  deriving Repr

private def Pool.label : Pool → String
  | .sapling => "sapling"
  | .orchard => "orchard"
  | .ironwood => "ironwood"

private def pools : Zcash.Commitments.History.Format → List (Pool × Nat)
  | .v1 => [(.sapling, 2)]
  | .v2 => [(.sapling, 2), (.orchard, 4)]
  | .v3 => [(.sapling, 2), (.orchard, 4), (.ironwood, 6)]

private def withCount (node : Node) (pool : Pool) (count : Nat) : Node :=
  let set (summary : PoolSummary) := { summary with txCount := count }
  match pool with
  | .sapling => { node with sapling := set node.sapling }
  | .orchard => { node with orchard := node.orchard.map set }
  | .ironwood => { node with ironwood := node.ironwood.map set }

private def roleLabel : HashRole → String
  | .carry => "carry"
  | .bag => "bag"
  | .root => "root"

-- Fixed, width-checked responses exercise data flow, not BLAKE2b itself.
private def digest : HashRole → Digest
  | .carry => ⟨⟨Array.replicate 32 0xa1⟩, by decide⟩
  | .bag => ⟨⟨Array.replicate 32 0xc3⟩, by decide⟩
  | .root => ⟨⟨Array.replicate 32 0xb2⟩, by decide⟩

private def tracePlan : Plan Json → Json × List Json
  | .done value => (value, [])
  | .fail (.node error) => (decodeFailure error, [])
  | .fail other => (Json.mkObj [("error", toJson (reprStr other))], [])
  | .hash call resume =>
    let request := Json.mkObj [
      ("role", toJson (roleLabel call.role)), ("start", toJson call.start),
      ("leaves", toJson call.leaves), ("branch", toJson call.epoch.branch.toNat),
      ("message", toJson (encodeHex call.message))]
    let (result, rest) := tracePlan (resume (digest call.role))
    (result, request :: rest)

-- A real two-leaf frontier construction. Both child counts are encodable.
-- The carry binds the two children; only a fitted parent may feed root hashing.
private def construct (epoch : Epoch) (left right : Node) : Json :=
  let (result, requests) := tracePlan do
    let before ← appendPlan epoch Frontier.empty left
    let after ← appendPlan epoch before right
    let root ← rootPlan epoch after
    pure (Json.mkObj [
      ("leaves", toJson after.leafCount), ("nodes", toJson after.nodeCount),
      ("positions", toJson (after.peaks.map fun peak => peak.layout.position)),
      ("peaks", toJson (after.peaks.map fun peak => metadata peak.node)),
      ("root", toJson (encodeHex root.toWireBytes))])
  Json.mkObj [("result", result), ("requests", toJson requests)]

private def max64 : Nat := 2 ^ 64 - 1
private def max256 : Nat := 2 ^ 256 - 1

-- Direct reader fixture: no node encoder supplies its bytes. Vary all
-- endpoints so order matters even without looking at the construction.
private def readerFixture (format : Zcash.Commitments.History.Format) (height : ByteArray) : ByteArray :=
  let repeated (n : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate n byte⟩
  let pool (first last count : UInt8) :=
    repeated 32 first ++ repeated 32 last ++ ⟨#[count]⟩
  let base := repeated 32 0x10 ++
    ⟨#[0x78, 0x56, 0x34, 0x12, 0x79, 0x56, 0x34, 0x12, 2, 0, 0, 3, 3, 0, 0, 3]⟩ ++
    repeated 32 0x21 ++ repeated 32 0x22 ++ ⟨#[2, 1]⟩ ++ repeated 30 0 ++ height ++ ⟨#[18, 3]⟩
  match format with
  | .v1 => base
  | .v2 => base ++ pool 0x31 0x32 5
  | .v3 => base ++ pool 0x31 0x32 5 ++ pool 0x41 0x42 7

private def controls (format : Zcash.Commitments.History.Format) (version : Nat) : IO Unit := do
  let id := s!"v{version}-"
  let epoch : Epoch := ⟨format, 0x10203040 + UInt32.ofNat version⟩
  let leaf := fixture format
  let left := sourceLeafFields leaf 0x0102
  let right := sourceLeafFields (fixture format true) 0x0304
  for value in [252, 253, 65535, 65536, 2 ^ 32 - 1, 2 ^ 32, max64] do
    emit (id ++ s!"compact-{value}") [
      ("wire", wire format (encodeNode format (compactNode left value)))]
  let overflow := max64 + 1
  for (field, invalid) in [("first-height", { left with firstHeight := overflow }),
      ("last-height", { left with lastHeight := overflow })] ++
      ((pools format).map fun (pool, _) => (pool.label, withCount left pool overflow)) do
    emit (id ++ s!"compact-overflow-{field}") [("wire", wire format (encodeNode format invalid))]
  emit (id ++ "reader-directional") [("wire", wire format (.ok (readerFixture format ⟨#[17]⟩)))]
  for (value, word) in [(252, #[0xfd, 0xfc, 0]), (65535, #[0xfe, 0xff, 0xff, 0, 0]),
      (2 ^ 32 - 1, #[0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0])] do
    let bytes := readerFixture format ⟨word⟩
    let result := match readNode format ⟨bytes, 0, bytes.size⟩ with
      | .ok (node, _) => metadata node
      | .error error => decodeFailure error
    emit (id ++ s!"compact-nonminimal-{value}") [("preimage", toJson (encodeHex bytes)), ("reader", result)]
  for value in [max256, max256 + 1] do
    emit (id ++ s!"uint256-{value}") [("wire", wire format (encodeNode format { left with work := value }))]
  for (pool, delta) in pools format do
    for (name, value) in [("max", max64), ("overflow", max64 + 1)] do
      let counted := withCount left pool (value - delta)
      emit (id ++ s!"count-{pool.label}-{name}") [
        ("leftCounts", poolCounts counted), ("rightCounts", poolCounts right),
        ("mergedCounts", poolCounts (sourceParent counted right 0)),
        ("construction", construct epoch counted right)]
  for (name, operand) in [("nonwrapping", left), ("wrapping", { left with work := max256 - 1 })] do
    emit (id ++ s!"work-{name}") [
      ("operands", toJson [operand.work, right.work]), ("construction", construct epoch operand right)]
  for (name, bits) in [("target2", leaf.bits), ("zero", 0x03000000),
      ("negative", 0x03800002), ("overflow", 0x21010000)] do
    let result := makeLeaf format { leaf with bits }
    let made := match result with
      | .ok node => metadata node
      | .error error => decodeFailure error
    emit (id ++ s!"leaf-{name}") [("inputBits", toJson bits), ("leaf", made),
      ("wire", wire format (result >>= encodeNode format))]

#eval do
  controls .v1 1
  controls .v2 2
  controls .v3 3

end Tests.HistoryNumericControls
