module

import Lean.Data.Json
import Zcash.Validation.Historical.PoolEffectsSpec
meta import Zcash.Validation.Historical.PoolEffectsSpec

namespace Tests.CrossPoolAccounting

open Lean
open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.PoolEffects
open Zcash.Accounting.PoolEffects

/-! This is a direct probe of the public contribution projection.  Its values
are compared by `cross_pool_accounting_evidence.py` to a separately authored
public-flow reference; this file does not construct an admitted transaction or
claim byte/native validity. -/

private def orchardRelease : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨true, false, 7, 11, [⟨101, 201⟩], 4992, false⟩

private def ironwoodDeposit : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨false, true, -6, 12, [⟨102, 202⟩], 4992, false⟩

private def mixed : Transaction :=
  ⟨0, 6, true, 0xd884b698, 0, 100, 0, [], [], by decide, [], 0, [], [],
    some (branchId .nu6_3), some 0, some orchardRelease, some ironwoodDeposit⟩

private def projected : Contributions := sourceContributions mixed []

-- A separate supplied V4 component exercises all three older coordinates.
-- Spending the serialized OP_RETURN output is not claimed; it is counted here.
private def legacy : Transaction :=
  { mixed with
    version := 4
    versionGroupId := 0x892f2085
    outputs := [⟨19, ByteArray.empty⟩, ⟨3, ⟨#[0x6a]⟩⟩]
    outputsBounded := by decide
    joinSplits := [⟨5, 0, 0, (1, 2), (3, 4)⟩, ⟨0, 8, 0, (5, 6), (7, 8)⟩]
    saplingBalance := -2
    saplingCommitments := [9]
    consensusBranchId := none
    authDigest := none
    orchard := none
    ironwood := none }

private def legacyFlows : Contributions :=
  sourceContributions legacy [⟨13, ByteArray.empty⟩, ⟨17, ByteArray.empty⟩]

private def exactProjection : Bool :=
  projected.transparent.release == 0 && projected.transparent.deposit == 0 &&
    projected.sprout.release == 0 && projected.sprout.deposit == 0 &&
    projected.sapling.release == 0 && projected.sapling.deposit == 0 &&
    projected.orchard.release == 7 && projected.orchard.deposit == 0 &&
    projected.ironwood.release == 0 && projected.ironwood.deposit == 6 &&
      projected.deltas.orchard == -7 && projected.deltas.ironwood == 6 &&
        projected.deltas.total == -1

private def coordinatesComplete : Bool :=
  Coordinate.all == [.transparent, .sprout, .sapling, .orchard, .ironwood] &&
    Coordinate.all.length == 5

private def coordinateName : Coordinate → String
  | .transparent => "transparent"
  | .sprout => "sprout"
  | .sapling => "sapling"
  | .orchard => "orchard"
  | .ironwood => "ironwood"

private def flowJson (flow : Flow) : Json := Json.mkObj [
  ("release", toJson flow.release), ("deposit", toJson flow.deposit), ("delta", toJson flow.delta)]

private def observation (stage outcome : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("scope", .str "public-projection-component") ::
    ("stage", .str stage) :: ("outcome", .str outcome) :: fields)

private def outcome (accepted : Bool) : String := if accepted then "accepted" else "rejected"

private def report : Json := Json.mkObj [
  ("schema", .str "zpoon.cross-pool-accounting-projection.v1"),
  ("cases", Json.mkObj [
    ("projection-coordinate-inventory", observation "coordinate-inventory" (outcome coordinatesComplete) [
      ("coordinates", .arr (Coordinate.all.toArray.map fun coordinate => .str (coordinateName coordinate))),
      ("count", toJson Coordinate.all.length)]),
    ("projection-modern-distinct", observation "source-contributions" (outcome exactProjection) [
      ("transparent", flowJson projected.transparent), ("sprout", flowJson projected.sprout),
      ("sapling", flowJson projected.sapling), ("orchard", flowJson projected.orchard),
      ("ironwood", flowJson projected.ironwood), ("total_delta", toJson projected.deltas.total),
      ("fee", toJson (1 : Int))]),
    ("projection-legacy-nonzero", observation "source-contributions" "supplied" [
      ("transparent", flowJson legacyFlows.transparent), ("sprout", flowJson legacyFlows.sprout),
      ("sapling", flowJson legacyFlows.sapling), ("orchard", flowJson legacyFlows.orchard),
      ("ironwood", flowJson legacyFlows.ironwood), ("total_delta", toJson legacyFlows.deltas.total)]),
    ("projection-gross-not-net", observation "gross-flow-readback" (outcome exactProjection) [
      ("orchard_release", toJson projected.orchard.release),
      ("orchard_deposit", toJson projected.orchard.deposit),
      ("ironwood_release", toJson projected.ironwood.release),
      ("ironwood_deposit", toJson projected.ironwood.deposit)]),
    ("projection-ironwood-not-orchard", observation "pool-association" (outcome exactProjection) [
      ("orchard_delta", toJson projected.deltas.orchard),
      ("ironwood_delta", toJson projected.deltas.ironwood)])])]

example : Coordinate.all = [.transparent, .sprout, .sapling, .orchard, .ironwood] := Coordinate.all_exact
example : SourceTransactionContributions mixed [] (sourceContributions mixed []) := sourceContributions_sound
example : exactProjection = true := by decide

end Tests.CrossPoolAccounting

open Tests.CrossPoolAccounting in
public def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println report.compress; return 0
  | _ => IO.eprintln "cross_pool_accounting_probe"; return 2
