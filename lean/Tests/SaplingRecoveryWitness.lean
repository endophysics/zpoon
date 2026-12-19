module

public import Lean.Data.Json
public import Tests.HistoricalGenesisFixtures
public import Zcash.Pools.Sapling.Recovery.Exec
public import Zcash.Validation.Historical.Exec
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Pools.Sapling.Recovery.Exec
meta import Zcash.Validation.Historical.Exec

public section

namespace Tests.SaplingRecoveryWitness

open Zcash.Pools.Sapling.Recovery Zcash.Validation.Historical Lean
open Zcash.Accounting.Historical

/- Controlled primitive interpretations, not authorized notes. The two fixed
keys were computed separately by hashlib.blake2b(digest_size=32, person=...).
Changing both the source and evaluator's preimage must not change this oracle. -/
private def ock : ByteArray := ⟨#[225,223,26,57,142,131,188,172,72,252,7,253,201,163,143,72,
  11,206,138,189,172,236,138,148,247,216,70,198,40,56,15,134]⟩
private def kdf : ByteArray := ⟨#[17,101,81,202,120,42,52,131,8,10,30,141,68,21,123,137,
  49,139,16,72,95,96,217,161,169,176,198,34,73,85,111,178]⟩
private def bytes (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩
private def pkd := bytes 32 14
private def gd := bytes 32 9
private def seed := bytes 32 7
private def memo := bytes 511 17 ++ ⟨#[254]⟩
private def amount := bytes 8 255
private def input : Input := ⟨1, 6, 8, bytes 580 11, bytes 80 22⟩

private def model (fault : String) : Primitives where
  aead := fun key nonce aad ct =>
    if nonce != bytes 12 0 || !aad.isEmpty then none
    else if key == ock && ct == bytes 80 22 && fault != "out-auth" then
      let scalar := if fault == "range" then scalarModulus else if fault == "zero" then 0 else 1
      some (if fault == "out-width" then bytes 63 0 else pkd ++ le 32 scalar)
    else if key == kdf && ct == bytes 580 11 && fault != "note-auth" then
      let lead : UInt8 := if fault == "old" then 1 else 2
      some (if fault == "note-width" then bytes 563 0 else
        ByteArray.empty.push lead ++ bytes 11 5 ++ amount ++ seed ++ memo)
    else none
  pkd := fun b => if b != pkd || fault == "subgroup" then none
    else some (if fault == "noncanonical" then bytes 32 99 else pkd)
  mul := fun scalar base =>
    if base == pkd && scalar == le 32 (if fault == "zero" then 0 else 8) then some (bytes 32 23)
    else if base == gd && scalar == le 32 (if fault == "zero" then 0 else 1) then
      some (le 32 (if fault == "epk" then 7 else 8))
    else none
  blake512 := fun personal message =>
    if personal != "Zcash_ExpandSeed".toUTF8 then .empty
    else if message == seed ++ ⟨#[5]⟩ then
      le (if fault == "truncated" then 32 else 64)
        (scalarModulus + (if fault == "esk" then 2 else if fault == "zero" then 0 else 1))
    else if message == seed ++ ⟨#[4]⟩ then le 64 (scalarModulus + 3)
    else .empty
  diversify := fun d => if d == bytes 11 5 && fault != "diversifier" then some gd else none
  commit := fun r g q v => if r == le 32 3 && g == gd && q == pkd && v == amount then
    some (le 32 (if fault == "cmu" then 7 else 6)) else none

private def outcome (fault : String) : String :=
  match run (model fault) input with
  | .error e => (reprStr e).splitOn "." |>.getLast?.getD "error"
  | .ok n =>
    let o := n.project 7
    if n.memo != memo || o.value != 18446744073709551615 || o.recipient != bytes 11 5 ++ pkd || o.outputIndex != 7 then "projection"
    else if recoveredOutputsWellFormed HistoricalGenesisFixtures.controlConsensus 2 [o] then "money-bypass"
    else "ok"

def cases := ["healthy", "out-auth", "out-width", "range", "zero", "subgroup", "noncanonical",
  "note-auth", "note-width", "old", "truncated", "esk", "diversifier", "cmu", "epk"]

def outcomes := cases.map outcome

/-- Exactly the production occurrence-removal operation; the third note is
surplus and cannot pay a different destination. -/
def fundingCounts : List Nat := Id.run do
  let n : Note := ⟨ByteArray.empty.push 2 ++ bytes 11 5 ++ le 8 37 ++ seed ++ memo, pkd⟩
  let payment := CoinbaseOutputObligation.funding ⟨0, ⟨.sapling, "", bytes 11 5 ++ pkd⟩, 37⟩
  let pay := fun rest o => consumeCoinbaseOutputMatch (shieldedCoinbaseOutputMatch o) rest
  let surplus := { n with pkd := bytes 32 13 }
  return [[n.project 0], [n.project 0, surplus.project 1], [n.project 0, n.project 1],
    [n.project 0, n.project 1, surplus.project 2]].map fun outputs =>
      (outputs.foldl pay [payment, payment]).length

end Tests.SaplingRecoveryWitness

def main : IO Unit := IO.println (Lean.toJson Tests.SaplingRecoveryWitness.outcomes).compress
