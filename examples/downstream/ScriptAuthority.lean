module

public import Zcash.Chain.Historical.ScriptAuthority

open Zcash.Chain.Historical.Branch Zcash.Network.Historical Zcash.Primitives.Historical Zcash.Types
open Zcash.Upgrades.Historical Zcash.Validation.Historical Zcash.Pools.Transparent.Script

private def bytes (s : String) : IO ByteArray := do
  let some b := EthLib.Base.hexBytes? s.toList | throw (IO.userError "non-hexadecimal input")
  return b

/-- Configured activation component only. The profile is checked by the real
selector; no genesis, ancestry or block acceptance is claimed by this run. -/
private def deployment : Profile :=
  { profileId := "signing-authority-component"
    profileSha256 := String.ofList (List.replicate 64 '0')
    zebraCompatible := true
    consensus := {
      genesis := ⟨Hash32.zero, Hash32.zero, "", Hash32.zero, .empty, Hash32.zero, .empty⟩
      activations := ⟨some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8,
        some 9, some 10, none, none⟩
      pow := ⟨48, 5, 1, 17, 16, 32, 150, 75, true, none⟩
      subsidy := ⟨2100000000000000, 1250000000, 0, 840000, 1680000, 100, false,
        #[⟨"component", ⟨#[81]⟩⟩], 35000, #[], #[]⟩
      exceptions := ⟨7200, none, 5400, true, none⟩ } }

private def select (height : Nat) (expected : Era) : IO Policy := do
  let .selected policy := selectPolicy deployment ⟨⟨height - 1⟩, height⟩
    | throw (IO.userError "invalid configured deployment")
  unless policy.era == expected do throw (IO.userError "wrong containing era")
  return policy

private def decode (raw : ByteArray) : IO Zcash.Transaction.Supported.View := do
  let .ok view := Zcash.Transaction.Supported.decodeExact ⟨raw, 0, raw.size⟩
    | throw (IO.userError "transaction did not decode exactly")
  return view

private def input (policy : Policy) (view : Zcash.Transaction.Supported.View) (previous : List Output)
    (i : Nat) : IO (List VM.Event × Except VM.Failure Unit) := do
  let tx := ScriptDigest.TxView.ofView policy.era view
  unless ScriptExecution.admittedAt policy.era tx do throw (IO.userError "wrong contextual format or branch")
  let some wire := tx.supported.inputs[i]? | throw (IO.userError "no such input")
  let some coin := previous[i]? | throw (IO.userError "no resolved output")
  let .ok (events, signing, verdict) := LocalScript.drive tx previous i (ScriptExecution.program tx i wire coin) [] []
    | throw (IO.userError "signing demand error")
  unless signing.isEmpty do throw (IO.userError "unexpected SHA signing call")
  return (events, verdict)

/-- Existing V4 overlap vector `execution-v4-p2pkh-nu5-1-input-0` from
`tools/historical_script_qualification.py`. Resolve the original outpoint at
index 0 and check the actual VM verification, not just the branch constant. -/
private def nu5V4 : IO Unit := do
  let raw ← bytes ("0400008085202f89020101010101010101010101010101010101010101010101010101010101010101000000006c" ++
    "493046022100c2a96585d54ac11698b8440a1cc70071093e75ca5e8aafe0c99e050659bb5264022100fa9f2b3832ddc02f8a136817e0e881ab8cf14dc79219331b52ae14fe8515451f01" ++
    "210279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798feffffff" ++
    "02020202020202020202020202020202020202020202020202020202020202020100000000fdffffff" ++
    "02e8030000000000000151e903000000000000015201000000140000000000000000000000000000")
  let lock ← bytes "76a914751e76e8199196d454941c45d1b3a323f1433bd688ac"
  let expected ← bytes "9c39fbd80f369afde597e1e6fbf54c9efe096f8a531d44279d0715c3c4c7951c"
  let previous : List Output := [⟨5000, lock⟩, ⟨5001, ⟨#[81]⟩⟩]
  let .v4 v ← decode raw | throw (IO.userError "expected original V4")
  let policy ← select 6 .nu5
  let ([.hash .., .attempt c, .verify trial actual true], .ok ()) ← input policy (.v4 v) previous 0
    | throw (IO.userError "NU5 V4 signing did not accept")
  unless c == trial.candidate && actual == expected do throw (IO.userError "wrong reached V4 signing digest")
  let disputed : ScriptDigest.TxView := .zip (.v4 v) 0xf919a198
  unless !ScriptExecution.admittedAt policy.era disputed do throw (IO.userError "prose literal admitted contextually")
  let .ok rawDemand := ScriptDigest.message Zcash.Primitives.Blake2b256.hash disputed previous 0 trial
    | throw (IO.userError "raw V4 digest incorrectly enforces deployment branch admission")
  let different := rawDemand.value ScriptLocal.primitives
  unless different != actual && !ScriptLocal.primitives.verify trial.candidate.key trial.der different do
    throw (IO.userError "wrong-branch V4 control did not separate")

/-- Bytes for the supplied V5/V6 `undefined-not` and `single-missing-not`
components. The legal `ALL` control changes only the tag: false ECDSA can be
negated, but a prohibited digest cannot. The zero-output components exercise
Script and do not claim independent transaction admission. -/
private def modernCases (v6 : Bool) : IO Unit := do
  let key ← bytes "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  let lock := (ByteArray.mk #[33] ++ key).push 172 |>.push 145
  let previous : List Output := [⟨10000, lock⟩]
  let head ← bytes (if v6 then "0600008098b684d85b16a537" else "050000800a27a726b4d0d6c2")
  let beforeTag ← bytes "070000000a093006020100020100"
  let out ← bytes "0128230000000000000151"
  let sequence ← bytes "feffffff"
  let txBytes (tag : UInt8) (output : ByteArray) := head ++
    (ByteArray.mk (Array.replicate 8 0)).push 1 ++ ByteArray.mk (Array.replicate 32 0x21) ++
    beforeTag.push tag ++ sequence ++ output ++ ByteArray.mk (Array.replicate (if v6 then 4 else 3) 0)
  let policy ← if v6 then select 10 .nu6_3 else select 6 .nu5
  for (tag, outputs, failure) in [(4, out, VM.Failure.hashType), (3, ⟨#[0]⟩, .single)] do
    let tx ← decode (txBytes tag outputs)
    let ([.attempt c], .error cause) ← input policy tx previous 0
      | throw (IO.userError "prohibited digest did not stop at the attempt")
    unless cause == failure && c.site.opcode == 172 && (VM.makeTrial c).tag == tag do
      throw (IO.userError "wrong reached signing refusal")
  for tag in [1, 3, 0x83] do
    let tx ← decode (txBytes tag out)
    let ([.attempt _, .verify _ _ false], .ok ()) ← input policy tx previous 0
      | throw (IO.userError "legal digest did not reach false ECDSA then NOT")
  unless v6 do
    let disputed ← bytes "98a119f9"
    let raw := txBytes 1 out
    let wrongBranch ← decode (raw.extract 0 8 ++ disputed ++ raw.extract 12 raw.size)
    unless !ScriptExecution.admittedAt policy.era (ScriptDigest.TxView.ofView policy.era wrongBranch) do
      throw (IO.userError "serialized V5 prose literal admitted as NU5")

/-- The mixed-authorization client reads the verification at its actual
receipt, input and event positions. The receipt slot is in the filtered
schedule; the spent coin comes from preparation, not from the caller. -/
example {p : Interpreters} {state edge} {slot i j : Nat} {job : Job}
    {v : Zcash.Transaction.V4.View} {wire : Zcash.Transaction.Transparent.Wire.InputView}
    {transcript : ScriptTranscript} {row : ScriptInput} {trial : VM.Trial} {digest : ByteArray} {valid : Bool}
    (observed : LocalStateObserved p state (.actionFull true) edge) (prior : StateInvariant edge.before)
    (era : sourceEraAt edge.before.profile.consensus (edge.before.height + 1) = some .nu5)
    (scheduled : ((MixedBlockValidation.ReceiptMode.actionFull true).jobs edge.result.checked.scope)[slot]? = some job)
    (selected : state.owner job.kind = .scripts)
    (original : edge.result.commitments.projection.view.transactions[job.txIndex]? = some (.v4 v))
    (found : (Zcash.Transaction.Supported.View.v4 v).inputs[i]? = some wire)
    (returned : edge.result.receipts[slot]?.bind Receipt.scriptExecution = some transcript)
    (atInput : transcript.inputs[i]? = some row)
    (atTrial : row.events[j]? = some (VM.Event.verify trial digest valid)) :
    ∃ (coin : Output) (d : Zcash.Primitives.Blake2b256.Digest),
      job.previousOutputs[i]? = some coin ∧ d.val = digest ∧
      Zcash.Transaction.SignatureDigest.V4.DigestSpec LocalScript.blake v
        ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
      valid = LocalScript.primitives.verify trial.candidate.key trial.der digest := by
  obtain ⟨coin, _, _, _, _, _, _, d, _, input, _, _, _, exactDigest, spec, verified⟩ :=
    observed.nu5_v4_digest prior era scheduled selected original found returned atInput atTrial
  exact ⟨coin, d, input.spent, exactDigest, spec, verified⟩

public def main : IO Unit := do
  nu5V4
  modernCases false
  modernCases true
  IO.println "NU5 V4 uses ZIP 252; V5/V6 prohibited demands stop before ECDSA; legal false can be negated"
