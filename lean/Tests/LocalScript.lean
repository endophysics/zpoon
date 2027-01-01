module

import Tests.ScriptSigopsControls
import Zcash.Validation.Historical.LocalScript
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Tests.ScriptSigopsControls
meta import Zcash.Validation.Historical.LocalScript
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.LocalScript

open Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Pools.Transparent.Script
open Zcash.Upgrades.Historical Tests.HistoricalGenesisFixtures
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def hex (s : String) : ByteArray := (decodeHex (.str s)).toOption.get!
private def fill (n : Nat) (b : UInt8 := 0) : ByteArray := ⟨Array.replicate n b⟩

private def inField (point : ByteArray) (index : UInt8) (unlock sequence : ByteArray) : ByteArray :=
  point ++ ByteArray.mk #[index,0,0,0] ++ ByteArray.mk #[unlock.size.toUInt8] ++ unlock ++ sequence

private def tx (header unlock tail : ByteArray) : ByteArray :=
  header ++ ByteArray.mk #[2] ++ inField (fill 32 1) 0 unlock (hex "feffffff") ++
    inField (fill 32 2) 1 .empty (hex "fdffffff") ++ hex "02e8030000000000000151e903000000000000015201000000" ++ tail

private def coinbase : ByteArray :=
  hex "0100000001" ++ fill 32 ++ hex "ffffffff020000ffffffff010000000000000000015100000000"

/-- Isolate the Script verdict on actual wire decoding and positional
resolution. No proof-of-work, chain or native receipt fixture is required. -/
private def scopeFor (era : Era) (spend : ByteArray) (coins : List Output) :
    Option MixedBlockValidation.Prepared := do
  let raw := fill 141 ++ ByteArray.mk #[2] ++ coinbase ++ spend
  let commitments ← (MixedBlockCommitments.decodeExact Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash ⟨raw, 0, raw.size⟩).toOption
  let .selected policy := selectPolicy controlProfile ⟨⟨0⟩, 1⟩ | none
  let selected := { policy with era, format := formatFor era }
  let block := commitments.projection.block
  let scriptContexts := [[], coins]
  let prepared : Prepared := {
    block, before := controlState, era, scriptContexts,
    candidateUtxos := ∅, candidateSproutNullifiers := ∅, candidateSaplingNullifiers := ∅,
    feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0,
    jobs := buildJobs controlState block selected scriptContexts }
  return ⟨commitments, selected, prepared⟩

private def trials (row : ScriptInput) : List (ByteArray × Bool) :=
  row.events.filterMap fun
    | .verify _ digest ok => some (digest, ok)
    | _ => none

private def p2pkh : ByteArray := hex "76a914751e76e8199196d454941c45d1b3a323f1433bd688ac"
private def spendCoins (lock : ByteArray) : List Output := [⟨5000, lock⟩, ⟨5001, hex "51"⟩]
private def keyPush : ByteArray := hex "210279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
private def v1Unlock : ByteArray := hex "473044022006c306f3520dc05dc68376ea335b2d814e28f76a483bab60c422e495c364b34202200515e26a81276c4b4aa25c3677d348fef1dba91e86ab252e381189be11db97bf01" ++ keyPush

-- Script hashes, one real legacy signing hash, an ordinary no-call input,
-- an empty coinbase transcript, and a negative trial with the same digest.
private def legacy : Bool := Id.run do
  let some scope := scopeFor .sprout (tx (hex "01000000") v1Unlock .empty) (spendCoins p2pkh) | return false
  let job := LocalScript.originalJob scope 1 (spendCoins p2pkh)
  let .ok w := LocalScript.produce scope job | return false
  let [first, second] := w.execution.inputs | return false
  let expected := hex "e8f3ece85fe52784c50752f1fa584260ae14bac2b2fb3d8bf2fbf3e3a68723fd"
  let .ok cb := LocalScript.produce scope (LocalScript.originalJob scope 0 []) | return false
  let some bad := scopeFor .sprout (tx (hex "01000000") (v1Unlock.set! 5 7) .empty) (spendCoins p2pkh)
    | return false
  let .error (.script 1 .falseTop failed) := LocalScript.produce bad (LocalScript.originalJob bad 1 (spendCoins p2pkh))
    | return false
  let .error .association := LocalScript.produce scope (LocalScript.originalJob scope 1 (spendCoins p2pkh).reverse)
    | return false
  return w.receipt.sigops == 0 && trials first == [(expected, true)] && first.signing.length == 1 &&
    trials failed == [(expected, false)] && failed.index == 0 &&
    second.index == 1 && second.events.isEmpty && second.signing.isEmpty && cb.execution.inputs.isEmpty

-- The first genuinely signed spend passes; the second original input fails.
-- If the first signature is also corrupted, the reported site must move
-- back to input zero, not retain the old last input or an association error.
private def lateSecond : Bool := Id.run do
  let coins : List Output := [⟨5000, p2pkh⟩, ⟨5001, hex "00"⟩]
  let some scope := scopeFor .sprout (tx (hex "01000000") v1Unlock .empty) coins | return false
  let .error (.script 1 .falseTop late) := LocalScript.produce scope (LocalScript.originalJob scope 1 coins)
    | return false
  let some bad := scopeFor .sprout (tx (hex "01000000") (v1Unlock.set! 5 7) .empty) coins | return false
  let .error (.script 1 .falseTop first) := LocalScript.produce bad (LocalScript.originalJob bad 1 coins)
    | return false
  return late.index == 1 && late.signing.isEmpty && (trials first).map Prod.snd == [false] && first.index == 0

-- One rejected verification trial must reach the next candidate, not reject
-- the input or get erased from the accepted transcript.
private def multisig : Bool := Id.run do
  let lock := hex "51" ++ keyPush ++ hex "2102c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee552ae"
  let unlock := hex "00493046022100dc26764df4bafbc6497f9ff9b8e6b622ef8daf623d3b891ef4f12cb221783471022100b7cbb2a6169ce7c10f34778f4db91db547938be6f544e89e271ec58a29b8ed2601"
  let coins := spendCoins lock
  let some scope := scopeFor .sprout (tx (hex "01000000") unlock .empty) coins | return false
  let .ok w := LocalScript.produce scope (LocalScript.originalJob scope 1 coins) | return false
  let [first, _] := w.execution.inputs | return false
  let digest := hex "92ec30d72a644bebe8bb1ae8ca94b19f9fb6e2abfc9842979bddb1d6e1298a7a"
  return trials first == [(digest, false), (digest, true)] && first.signing.length == 2

-- Raw version word 5 is unflagged effective V2, including in its signed
-- preimage. Undefined tag zero is allowed here, not under modern policy.
private def aliasRedeem : Bool := Id.run do
  let unlock := hex "48304502210091ab72de5edb456ccc68817ab7870d63f5bee4fc66bacdded4660ba39694aad0022028bfa29f26cd8bf8b3842a7169ee2ea431a4be92034b88172e2aa3f4365350f20023" ++ keyPush ++ hex "ac"
  let coins := spendCoins (hex "a91423b0ad3477f2178bc0b3eed26e4e6316f4e83aa187")
  let raw := tx (hex "05000000") unlock (hex "00")
  let some scope := scopeFor .sprout raw coins | return false
  let some retired := scopeFor .overwinter raw coins | return false
  let .error .context := LocalScript.produce retired (LocalScript.originalJob retired 1 coins) | return false
  let .ok w := LocalScript.produce scope (LocalScript.originalJob scope 1 coins) | return false
  let [first, _] := w.execution.inputs | return false
  return w.execution.version == 2 && w.receipt.sigops == 1 &&
    trials first == [(hex "80be9734e1c848facd429ed33ebd2f86840aa46ed43c2c9e95eda6a4fee6c713", true)]

-- ZIP 143 signs over fresh personalized BLAKE results. The concrete
-- verification is present with the expected digest but no SHA signing event.
private def zipSpend : Bool := Id.run do
  let unlock := hex "473044022057e620b85b6ae417fc48888f4a97fef1de9b3db9666187806862a17b6956f7cc02203ad27a5a60b0d5785e4abe3e30de90722d622efad3312832467a50819f13012f01" ++ keyPush
  let coins := spendCoins p2pkh
  let raw := tx (hex "030000807082c403") unlock (hex "1400000000")
  let some scope := scopeFor .overwinter raw coins | return false
  let .ok w := LocalScript.produce scope (LocalScript.originalJob scope 1 coins) | return false
  let [first, _] := w.execution.inputs | return false
  return w.execution.branch == 0x5ba81b19 && first.signing.isEmpty &&
    trials first == [(hex "844f30235ad76bdc88c87a5b7d02077f8c5758ff7a7dfd6936b3c4f2c6a7b8a1", true)]

private def boundary (over : Bool) : Option Nat := do
  -- Script never executes the inactive signature opcodes, but accurate
  -- P2SH counting still charges 125 sixteen-key multisigs per redeem.
  let skipped := (List.replicate 125 (hex "60ae")).foldl ByteArray.append (hex "0063")
  let inputs := (List.range 10).map fun i =>
    let redeem := (if over && i == 0 then skipped.push 172 else skipped) ++ hex "6851"
    let unlock := ByteArray.mk #[76, redeem.size.toUInt8] ++ redeem
    let field := Zcash.Encoding.Fields.appendVarBytes (fill 36 (i + 1).toUInt8) unlock ++ fill 4 255
    let lock := hex "a914" ++ (ScriptHashes.hash .hash160 redeem).val ++ hex "87"
    (field, (⟨1, lock⟩ : Output))
  let raw := (inputs.map Prod.fst).foldl ByteArray.append (hex "010000000a") ++ hex "010000000000000000015100000000"
  let coins := inputs.map Prod.snd
  let scope ← scopeFor .sprout raw coins
  let w ← (LocalScript.produce scope (LocalScript.originalJob scope 1 coins)).toOption
  return w.receipt.sigops

#guard legacy
#guard lateSecond
#guard multisig
#guard aliasRedeem
#guard zipSpend
#guard (boundary false).map (fun n => (n, Tests.ScriptSigopsControls.limit n)) == some (20000, "past-limit")
#guard (boundary true).map (fun n => (n, Tests.ScriptSigopsControls.limit n)) == some (20001, "sigops")

end Tests.LocalScript
