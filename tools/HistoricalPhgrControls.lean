import Zcash.Primitives.PHGR.Verifier
import Zcash.Primitives.Blake2b256.Exec
import Zcash.Primitives.EthLib.Base.Hex
import Zcash.Transaction.Supported.Exec
import Zcash.Validation.Historical.JoinSplitPlan.Exec

open EthLib.Base
open Zcash.Primitives Zcash.Primitives.PHGR
open Zcash.Transaction Zcash.Validation.Historical.JoinSplitPlan

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def fingerprint (raw : ByteArray) (sha256 : Nat) : Bool :=
  (Sha256.hash raw).val == bytesOfVector (ByteOrder.toBE 32 sha256)

structure Site where
  transaction : Nat
  stop : Nat
  word : UInt32
  format : Nat
  jsProof : Nat
  authKey : Nat

private def project (raw : ByteArray) (site : Site) : IO (List Nat × ByteArray) := do
  let .ok parsed := Supported.decodeExact ⟨raw, site.transaction, site.stop⟩
    | throw (IO.userError "original transaction grammar")
  let some tx := TransactionView.select parsed
    | throw (IO.userError "missing original JoinSplit transaction format")
  check (parsed.version.original == site.word && tx.format == site.format) "original word/layout"
  let [description] := tx.descriptions | throw (IO.userError "missing original proof occurrence")
  let some auth := tx.authorization | throw (IO.userError "missing original JoinSplit public key")
  let span := Description.proofSpan description
  check ((decide (Description.revision description = .phgr)) && auth.publicKey.start == site.authKey &&
    span.start == site.jsProof && span.stop == site.jsProof + proofSize) "source proof/authorization intervals"
  let digest := Blake2b256.hash hSigPersonalization (messageFor (auth.publicKey.extract raw) description)
  return (pack .phgr (logicalInputs description digest).packingBytes, span.extract raw)

private def expect (key : SelectedKey) (name : String) (inputs : List Nat) (proof : ByteArray)
    (wanted : Except CheckError Unit) : IO Unit := do
  let verdict := checkProof key inputs proof
  unless verdict = wanted do
    match verdict with
    | .error e => throw (IO.userError s!"{name}: unexpected refusal {repr e}")
    | .ok _ => throw (IO.userError s!"{name}: unexpected acceptance")
  IO.println s!"{name}: {repr verdict}"

private def original (key : SelectedKey) (label : String) (raw : ByteArray) (site : Site)
    (rawSha proofSha inputsSha : Nat) : IO (List Nat × ByteArray) := do
  check (fingerprint raw rawSha) s!"{label}: fixture identity"
  let (inputs, proof) ← project raw site
  let packed := inputs.foldl (fun out n => out ++ bytesOfVector (ByteOrder.toLE 32 n)) ByteArray.empty
  check (fingerprint proof proofSha && fingerprint packed inputsSha) s!"{label}: original proof and input bytes"
  expect key label inputs proof (.ok ())
  return (inputs, proof)

private def controls (key : SelectedKey) (inputs : List Nat) (proof : ByteArray) : IO Unit := do
  let n :: ns := inputs | throw (IO.userError "missing primary inputs")
  expect key "truncated proof" inputs (proof.extract 0 (proofSize - 1)) (.error (.proof .length))
  expect key "trailing proof byte" inputs (proof.push 0) (.error (.proof .length))
  expect key "G1 infinity tag" inputs (proof.set! 0 0) (.error (.proof .tag))
  expect key "wrong G2 wire tag" inputs (proof.set! 66 2) (.error (.proof .tag))
  let big := proof.extract 0 1 ++ bytesOfVector (ByteOrder.toBE 32 q) ++ proof.extract 33 proofSize
  expect key "noncanonical G1 coordinate q" inputs big (.error (.proof .coordinate))
  let big := proof.extract 0 67 ++ bytesOfVector (ByteOrder.toBE 64 (q * q)) ++ proof.extract 131 proofSize
  expect key "noncanonical G2 coordinate q²" inputs big (.error (.proof .coordinate))
  let swapped := proof.extract 33 66 ++ proof.extract 0 33 ++ proof.extract 66 proofSize
  expect key "swapped A/A′" inputs swapped (.error .commitmentA)
  expect key "negated B′" inputs (proof.set! 131 (proof[131]! ^^^ 1)) (.error .commitmentB)
  expect key "negated C′" inputs (proof.set! 197 (proof[197]! ^^^ 1)) (.error .commitmentC)
  expect key "short strong-IC input" ns proof (.error .arity)
  expect key "explicit constant added" (1 :: inputs) proof (.error .arity)
  expect key "noncanonical scalar n+r" ((n + r) :: ns) proof (.error .scalar)
  expect key "changed canonical public input" ((n ^^^ 1) :: ns) proof (.error .divisibility)
  expect key "negated K in otherwise unchanged proof" inputs (proof.set! 230 (proof[230]! ^^^ 1))
    (.error .consistency)
  match loadSelectedKey (sproutKeyBytes.set! 1 (sproutKeyBytes[1]! ^^^ 1)) with
  | .error .keyIdentity => IO.println "changed key bytes: refused"
  | _ => throw (IO.userError "changed key bytes did not reach identity refusal")

/-- Component verification of exact original V2 and V3 transactions, without
claiming to install their blocks or authorize the edited effective-V2 control. -/
def main : List String → IO Unit
  | [root] => do
    let root : System.FilePath := root
    let dir := root / "fixtures/historical/sprout"
    let .ok key := selectedKey | throw (IO.userError "selected Sprout PHGR key could not initialize")
    IO.println s!"selected Sprout PHGR SHA-256: {hexString keySha256.data.toList}"
    let site101 : Site := ⟨298, 2388, 2, 2, 794, 2292⟩
    let h101 ← IO.FS.readBinFile (dir / "blocks/0000000101.raw")
    let (inputs, proof) ← original key "original regtest H101 tx1 JS0 (V2)" h101 site101
      0x1273d3b2b06f6864c4bfc91c37cd385a9c3ae27e1ebc5e9e52cea5fa970727df
      0xe0f1da09e72272e953bdaf4f548c27f304bdb5c93a1a757443b11d1b29710bed
      0x3dcdfc52dc5dd958c3ba85ebca0359a391b55548da074addc252a6e8c1a5d853
    let h102 ← IO.FS.readBinFile (dir / "blocks/0000000102.raw")
    let _ ← original key "original regtest H102 tx1 JS0 (V2)" h102 ⟨298, 2241, 2, 2, 647, 2145⟩
      0x8b07016f5bc7d2ec838121cae5a2527df4f589e11ac920706c0ea72759fe84d6
      0x5541191fd1b715c62bf210569008353ae4e3aabd391f8e3f51f79f981bdff18a
      0x2a8db26e6c3bd6c82eb77c5df67db6897447353bd9debb6e9f653d88008df47a
    let v3Hex ← IO.FS.readFile (root / "vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt")
    let some v3 := hexBytes? v3Hex.trimAscii.toString.toList | throw (IO.userError "Overwinter fixture hex")
    let _ ← original key "original mainnet H347501 tx2 JS0 (V3)" v3 ⟨1881, 3798, 0x80000003, 3, 2204, 3702⟩
      0x6d25e7be962ba7d882280849ac2ef39b04b0bfac5944231a4a942fc123c54625
      0x77fe812c639e14aafccad0c3f21670c2095700b9c4da90a6d915416afc0f5c90
      0xb425201c1830a89c6825267917d3f1085aef826bb749c273527bde00113dad1d
    let (sameInputs, sameProof) ← project (h101.set! site101.transaction 3) {site101 with word := 3}
    check (sameInputs == inputs && sameProof == proof) "edited unflagged word did not keep effective-V2 input construction"
    IO.println "unflagged raw V3/effective-V2 input construction: component only"
    let malformed ← IO.FS.readBinFile (dir / "controls/malformed-phgr.raw")
    check (fingerprint malformed 0x498034f497bd3f6cabd04b2a3a39d78cafdbae6275246a28b8d2b4ebf859f4ef)
      "archived PHGR control identity"
    let (badInputs, badProof) ← project malformed site101
    expect key "archived malformed-phgr tx1 JS0" badInputs badProof (.error .commitmentA)
    controls key inputs proof
  | _ => throw (IO.userError "usage: HistoricalPhgrControls WORKTREE")
