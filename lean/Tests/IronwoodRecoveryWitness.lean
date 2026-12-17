module

public import Lean.Data.Json
public import Tests.HistoricalGenesisFixtures
public import Zcash.Pools.Orchard.Recovery.Exec
public import Zcash.Validation.Historical.Exec
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Pools.Orchard.Recovery.Exec
meta import Zcash.Validation.Historical.Exec

public section

namespace Tests.IronwoodRecoveryWitness

open Zcash.Pools.Orchard.Recovery Zcash.Validation.Historical Lean

/- These are deterministic interpreted primitives, NOT cryptographic test
 vectors. P = (-1, 2) is a real Pallas point. The request checks model
 primitive responses, not the SDK's private intermediate computations. -/
private def bytes (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩
private def pkd := le 32 (baseModulus - 1)
private def seed := bytes 32 7
private def rho := le 32 254
private def gd := bytes 32 9
private def amount := bytes 8 255
private def memo := bytes 511 17 ++ ⟨#[254]⟩
private def plaintext (lead : UInt8) := (ByteArray.empty.push lead) ++ bytes 11 5 ++ amount ++ seed ++ memo
private def action : Input := ⟨1, 254, 5, 6, 8, bytes 580 11, bytes 80 22⟩

/-- Absolute bit positions for this witness, independent of `le`, `bits`,
and `commitBits`. The point x-coordinate is p - 1, with even y. -/
private def expectedMessage : List Bool :=
  (List.range 1086).map fun i =>
    if i < 256 then i % 8 == 0 || i % 8 == 3  -- 32 copies of 09
    else if i < 512 then
      Nat.testBit 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000000 (i - 256)
    else if i < 576 then true                -- unsigned 2^64 - 1
    else (577 ≤ i && i ≤ 583) || i == 832    -- rho = 254, psi = 2

private def model (fault : String) : Primitives where
  blake256 := fun personal message =>
    if personal == "Zcash_Orchardock".toUTF8 && message == bytes 32 0 ++ le 32 1 ++ le 32 6 ++ le 32 8 then bytes 32 1
    else if personal == "Zcash_OrchardKDF".toUTF8 && message == bytes 32 23 ++ le 32 8 then bytes 32 2
    else .empty
  aead := fun key nonce aad ct =>
    if nonce != bytes 12 0 || !aad.isEmpty then none
    else if key == bytes 32 1 && ct == bytes 80 22 && fault != "out-auth" then
      let point := if fault == "identity" then bytes 32 0 else pkd
      let scalar := if fault == "range" then scalarModulus else if fault == "zero" then 0 else 1
      some (if fault == "out-width" then bytes 63 0 else point ++ le 32 scalar)
    else if key == bytes 32 2 && ct == bytes 580 11 && fault != "note-auth" then
      some (if fault == "note-width" then bytes 52 3 else plaintext (if fault == "old" then 2 else if fault == "future" then 4 else 3))
    else none
  decodePoint := fun _ => some (pkd ++ le 32 (if fault == "bad-point" then 1 else if fault == "parity" then baseModulus - 2 else 2))
  pointMul := fun esk base =>
    if esk != le 32 1 then none else if base == pkd then some (bytes 32 23)
    else if base == gd then some (le 32 (if fault == "epk" then 7 else 8)) else none
  blake512 := fun personal m =>
    if personal != "Zcash_ExpandSeed".toUTF8 then .empty
    else if m == seed ++ ⟨#[4]⟩ ++ rho then le 64 (scalarModulus + (if fault == "esk" then 2 else 1))
    else if m == seed ++ ⟨#[9]⟩ ++ rho then le 64 (baseModulus + 2)
    else if m == seed ++ ⟨#[11]⟩ ++ gd ++ pkd ++ amount ++ rho ++ le 32 2 then le 64 (scalarModulus + 3)
    else .empty
  hashToCurve := fun domain d => if domain == "z.cash:Orchard-gd".toUTF8 && d == bytes 11 5 then gd else .empty
  sinsemilla := fun domain message =>
    if domain == "z.cash:Orchard-NoteCommit-M".toUTF8 && message == expectedMessage && fault != "exception" then
      some (le 32 22) else none
  fixedBaseMul := fun domain rcm =>
    if domain == "z.cash:Orchard-NoteCommit-r".toUTF8 && rcm == le 32 3 then some (le 32 23) else none
  pointAdd := fun a b => if a == le 32 22 && b == le 32 23 then some (le 32 45) else none
  extractX := fun c => if c == le 32 45 then some (le 32 (if fault == "cmx" then 7 else 6)) else none

private def outcome (fault : String) : String :=
  match run (model fault) action with
  | .error e => (reprStr e).splitOn "." |>.getLast?.getD "error"
  | .ok n =>
    let o := n.project 7
    if n.memo != memo || o.value != 18446744073709551615 || o.recipient != bytes 11 5 ++ pkd || o.outputIndex != 7 then "projection"
    else if recoveredOutputsWellFormed HistoricalGenesisFixtures.controlConsensus 3 [o] then "money-bypass"
    else "ok"

def cases := ["healthy", "out-auth", "out-width", "range", "zero", "identity", "bad-point", "parity",
  "note-auth", "note-width", "old", "future", "esk", "exception", "cmx", "epk"]

def outcomes := cases.map outcome

end Tests.IronwoodRecoveryWitness

def main : IO Unit := IO.println (Lean.toJson Tests.IronwoodRecoveryWitness.outcomes).compress
