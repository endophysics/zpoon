import Lean.Data.Json
import Zcash.Header.Historical.Authority
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.LocalHeader

open Lean Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Header.Historical
open Zcash.Validation.Historical Zcash.Runtime.Historical

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def field (α : Type) [FromJson α] (j : Json) (name : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α name)

private def profile (document : Json) (digest : String) : IO Profile := do
  let init := Json.mkObj [
    ("schemaVersion", toJson Protocol.workerSchemaVersion), ("command", toJson "initialize"),
    ("profileId", ← field Json document "profileId"), ("profileSha256", toJson digest),
    ("consensus", ← field Json document "consensus"),
    ("zebraCompatible", ← field Json (← field Json document "network") "zebraCompatible")]
  let .ok result := Protocol.decodeProfileLine init.compress
    | throw (IO.userError "cannot decode the retained historical deployment")
  check (validDeployment result) "historical deployment is invalid"
  return result

private def run (root : System.FilePath) : IO Unit := do
  let fixture := root / "fixtures/historical/short-canopy"
  let manifest ← readJson (fixture / "manifest.json")
  let deployment ← profile (← readJson (fixture / "profile.json")) (← field String manifest "profileSha256")
  let index ← IO.FS.lines (fixture / "prefix.index.jsonl")
  check (index.size == 11) "expected the preserved H0–H10 index"
  let mut records : Array HeaderRecord := #[]
  let mut parent := Hash32.zero
  let mut genesis : Option State := none
  for i in [:index.size] do
    let entry ← IO.ofExcept (Json.parse index[i]!)
    check ((← field Nat entry "height") == i) s!"index height {i}"
    let raw ← IO.FS.readBinFile (fixture / (← field String entry "path"))
    let digest := Sha256.hash raw
    check (Protocol.hexOfBytes digest.val == (← field String entry "rawSha256")) s!"H{i} raw fingerprint"
    let .ok (header, _) := Zcash.Header.Wire.decodePrefix ⟨raw, 0, raw.size⟩
      | throw (IO.userError s!"H{i} header decoding")
    let hash := MixedBlockProjection.headerIdentity Sha256.hash (BlockProjection.originalHeaderBytes header)
    let bits := header.nBits.toNat
    let time := header.time.toNat
    check (header.parentHash == parent && Hash32.ofDisplayHex (← field String entry "blockHash") == some hash)
      s!"H{i} original header linkage"
    if i == 0 then
      let .ok initial := LocalHeader.initializeGenesis deployment raw
        | throw (IO.userError "local full-PoW genesis initialization")
      genesis := some initial
    if i == 10 then
      let some initial := genesis | throw (IO.userError "missing original genesis")
      -- Only the contextual header component is tested here. The other state
      -- coordinates are not reconstructed by a transaction/authorization replay.
      let before := { initial with height := 9, headers := records, tip := parent }
      let block : Block := ⟨digest.toHash32, hash, header.parentHash, Zcash.Header.Wire.signedVersion header.rawVersion,
        time, bits, header.merkleRoot, header.commitment, raw.size, []⟩
      let input : DifficultyInput := ⟨before.height, before.headers, time⟩
      let receivedAt ← field Nat manifest "receivedAt"
      check (eraAt deployment.consensus i == some .canopy && !deployment.consensus.pow.noRetargeting)
        "short profile must genuinely enter Canopy with retargeting enabled"
      check ((headerChecks before block receivedAt).isOk) "original H10 must pass contextual header checks"
      check (bits == 0x200f0f0f && input.originalSdkBits deployment.consensus == some bits &&
        input.calculate deployment.consensus == some bits) "H10 source/SDK threshold"
      check (input.zebraBits deployment.consensus == some 0x200d82f8) "H10 Zebra-model damped limit mean"
      match headerChecks before { block with nBits := 0x200d82f8 } receivedAt with
      | .error (.rejected .prepare .difficulty) => pure ()
      | _ => throw (IO.userError "the divergent compact field must fail contextual difficulty")
    let some work := Zcash.Header.Compact.workFor bits | throw (IO.userError s!"H{i} work")
    records := records.push ⟨hash, time, bits, work⟩
    parent := hash
  let completeText ← IO.FS.readFile (root / "profiles/zcash-historical-canopy-pow-regtest-v4.json")
  let complete ← profile (← IO.ofExcept (Json.parse completeText))
    (Protocol.hexOfBytes (Sha256.hash completeText.toUTF8).val)
  let window := averagingWindowAt complete.consensus 30
  check (complete.consensus.activations.canopy == some 30 && eraAt complete.consensus 30 == some .canopy &&
    !complete.consensus.pow.noRetargeting && window == 17 && window + medianTimeWindow ≤ 30)
    "the distinct H30 profile must have space for both complete median samples"
  IO.println "Canopy H10: original header context accepted; source/SDK 0x200f0f0f; Zebra model 0x200d82f8 refused"
  IO.println "Canopy H30: selected deployment has full 17+11 context; no H30 raw replay or fresh native run"

def main (args : List String) : IO Unit :=
  match args with
  | [root] => run root
  | _ => throw (IO.userError "usage: HistoricalCanopyDifficultyControls <repository>")
