module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedPallas.Session
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.RedJubjub.Route
import Zcash.Validation.Historical.ScriptLocal

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedJubjub
open Zcash.Runtime.Historical.MixedBlockProbe

private def atJob (kind code : String) (job : Job) (extra : List (String × Json) := []) : Refusal :=
  { failure := (kind, code)
    detail := some (Json.mkObj (("txIndex", toJson job.txIndex) :: extra)) }

private def signatureFailure (kind : String) (job : Job) (index : Option Nat) : Refusal :=
  atJob kind (if index.isSome then "spend" else "binding") job [("spend", toJson index)]

private def failure : RedJubjub.Error → Refusal
  | .association => plain ("association", "redjubjub")
  | .fields job error => atJob "source" "redjubjub-fields" job [("fieldError", toJson (reprStr error))]
  | .invalid job index => signatureFailure "signature-invalid" job index
  | .disagreement job index => signatureFailure "disagreement" job index
  | .discrepancy job => atJob "provider" "redjubjub-discrepancy" job
  | .nativeItem job => atJob "provider" "redjubjub-native-item" job
  | .validation e => validationFailure e

private def observation (item : Sigma Checked) : Json :=
  let source := item.fst
  let plan := item.snd.plan
  let batch := plan.batch source
  let hex := fun b => toJson (Zcash.Runtime.LegacyIdentity.encodeHex b)
  Json.mkObj [
    ("job", ((Protocol.encodeJobs [source.job]).getArrVal? 0).toOption.getD .null),
    ("bindingKey", hex plan.bindingKey.representation.toWireBytes),
    ("sighash", hex plan.message.val),
    ("spends", .arr (batch.spends.zipIdx.toArray.map fun (row, index) => Json.mkObj [
      ("index", toJson index), ("rk", hex row.rk.toWireBytes), ("signature", hex row.signature)])),
    ("bindingSignature", hex source.bindingSignature)]

private def authorize : SignatureCheck := fun _ scope rows =>
  match RedJubjub.check scope rows with
  | .error e =>
    let owner := match e with
      | .invalid job _ | .disagreement job _ | .discrepancy job | .nativeItem job => some job
      | .association | .fields .. | .validation _ => none
    (.arr #[], .error (owner, failure e))
  | .ok items => (.arr (items.toArray.map observation), .ok ())

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH [--local-redjubjub] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--redpallas-history|--sinsemilla-history] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let (flags, tail) := rest.span (·.startsWith "--")
  let signatures := flags.contains "--local-redjubjub"
  unless signatures || flags.contains "--local-pedersen" || flags.contains "--local-sprout" || flags.contains "--local-recovery-keys" ||
      flags.contains "--local-recovery" || flags.any ScriptLocal.isFlag do return ← usage
  LocalSignatures.run sha blake (flags.erase "--local-redjubjub" ++ tail) usage (if signatures then some authorize else none)
