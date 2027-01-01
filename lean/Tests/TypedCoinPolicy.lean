module

import Zcash.Runtime.FeesProfile
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Experimental.NU8.Coins.LegacyProofs
import Zcash.Experimental.NU8.Coins.FrameExec
import Zcash.Pools.Transparent.Historical.Exec
import Zcash.Validation.Historical.SupportedProjectionExec
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Experimental.NU8.Coins.LegacyProofs
meta import Zcash.Experimental.NU8.Coins.FrameExec
meta import Zcash.Pools.Transparent.Historical.Exec
meta import Zcash.Validation.Historical.SupportedProjectionExec

namespace Tests.TypedCoinPolicy

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Network.Historical
open Zcash.Experimental.NU8.Coins
open Zcash.Validation.Historical

private def hex (s : String) : IO ByteArray :=
  IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex (.str s))

private def cursor (b : ByteArray) : Cursor := ⟨b, 0, b.size⟩

private def wire (v : Nat) (out : Bool) : String :=
  let input := "01092e53789dc2e70c31567ba0c5ea0f34597ea3c8ed12375c81a6cbf0153a5f8400000000"
  let output := if out then "0114000000000000000151" else "00"
  if v == 5 then
    "050000800a27a7265b16a5374030201080706050" ++ input ++ "00ffffffff" ++ output ++ "000000"
  else if v == 6 then
    "0600008098b684d85b16a5374030201080706050" ++ input ++ "00ffffffff" ++ output ++ "00000000"
  else
    (if out then "0700008020a387875b16a53700000000000100003a" else
      "0700008020a387875b16a537000000000001000030") ++ input ++ "ffffffff" ++ output ++
      "00000000000001000003010000"

private def profile : IO Consensus := do
  let raw ← Zcash.Runtime.FeesProfile.load
  IO.ofExcept (Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus)

private def policyCase (base : Consensus) (v : Nat) (shield out mature : Bool) : IO Unit := do
  let bytes ← hex (wire v out)
  let pointBytes ← hex "092e53789dc2e70c31567ba0c5ea0f34597ea3c8ed12375c81a6cbf0153a5f84"
  let some hash := Hash32.ofWireBytes pointBytes | throw (IO.userError "hash width")
  let point : OutPoint := ⟨hash, 0⟩
  let coin : Coin := ⟨point, .legacy ⟨20, ⟨#[0x51]⟩⟩, if mature then 400 else 401, true, 5, none⟩
  let co := {base with subsidy := {base.subsidy with coinbaseMustBeShielded := shield}}
  let x : Occurrence := ⟨1, cursor bytes, .all⟩
  let p : Parameters := ⟨933566043, 17, 200000⟩
  let result := walk co 500 (readFrame p) ∅ 1 ∅ ((∅ : Table).insert point coin) [x]
  let expectedError : Option ResolverRule :=
    if !mature then some (.input 1 0 .immature)
    else if out && (v == 7 || shield) then some (.transaction 1 .coinbaseSpend) else none
  let name := s!"policy-v{v}-shield-{shield}-outputs-{out}-mature-{mature}"
  match expectedError, result with
  | some expected, .error (.rule actual) =>
    unless actual = expected do throw (IO.userError s!"{name}: {repr actual}, expected {repr expected}")
    IO.println s!"{name} {actual.diagnostic}"
  | none, .ok ([row], rest) =>
    unless row.frame.version == v && row.frame.outputs.isEmpty == !out && row.spent == [coin] &&
        rest[point]? == none do throw (IO.userError s!"{name}: wrong consumption")
    IO.println s!"{name} resolved"
  | _, _ => throw (IO.userError s!"{name}: unexpected policy result")

private def historical (base : Consensus) : IO Unit := do
  -- Evaluate the supplied digest interpretation on this one original interval.
  let bytes ← hex "070000000111111111111111111111111111111111111111111111111111111111111111110000000000ffffffff01140000000000000001510000000000"
  let hashed ← IO.Process.output { cmd := "python3", args := #["-I", "-S", "-c",
    "from hashlib import sha256; import sys; print(sha256(sha256(bytes.fromhex(sys.stdin.read())).digest()).hexdigest())"] }
    (some (Zcash.Runtime.LegacyIdentity.encodeHex bytes))
  unless hashed.exitCode == 0 && hashed.stderr.isEmpty &&
      hashed.stdout.trimAscii.toString == "25752b67d4f3089c7912fc7da68ed55e8bdb8eac28af0684e7a599b795863d22" do
    throw (IO.userError "historical creator digest")
  let hashBytes ← hex hashed.stdout.trimAscii.toString
  let some hash := Hash32.ofWireBytes hashBytes | throw (IO.userError "historical hash width")
  let digest : ByteArray → Hash32 := fun input =>
    if input == bytes then hash else panic! "projection changed the creator interval"
  let .ok (tx, view) := Zcash.Validation.Historical.SupportedProjection.decodeExact digest (cursor bytes)
    | throw (IO.userError "historical projection")
  let point : OutPoint := ⟨hash, 0⟩
  let (old, amount) := addOutputs tx 1 false 0 ∅ 0 tx.outputs (by simpa using tx.outputsBounded)
  let some u := old[point]? | throw (IO.userError "historical output missing")
  let coin := embedLegacy u
  let cut : Zcash.Experimental.NU8.Fees.Cut := ⟨"", "", some 481, 0, ByteArray.empty, 499, 500⟩
  let loaded := load base cut (legacyEntries old)
  let ok : Bool := match view, loaded with
    | .legacy (.effectiveV2 _), .ok table =>
      tx.hash == hash && tx.version == 7 && !tx.overwintered && amount == 20 &&
      u.point == point && u.originHeight == 1 && !u.coinbase && u.originVersion == 7 &&
      u.output.value == 20 && u.output.scriptPubKey == ⟨#[0x51]⟩ &&
      coin == ⟨point, .legacy ⟨20, ⟨#[0x51]⟩⟩, 1, false, 7, none⟩ &&
      table[point]? == some coin
    | _, _ => false
  unless ok do throw (IO.userError "raw-7 projection or import differs")
  IO.println "historical-raw-7-creator-load loaded"

def run : IO Unit := do
  let base ← profile
  unless base.subsidy.coinbaseMaturity == 100 do throw (IO.userError "unexpected maturity")
  for v in [5, 6, 7] do
    for shield in [false, true] do
      for out in [false, true] do
        for mature in [false, true] do
          policyCase base v shield out mature
  historical base

end Tests.TypedCoinPolicy

public def main : IO Unit := Tests.TypedCoinPolicy.run
