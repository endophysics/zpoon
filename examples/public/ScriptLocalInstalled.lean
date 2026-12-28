module

import Zcash.Chain.Historical.ScriptInstalled
meta import Zcash.Validation.Historical.ScriptLocal

open Zcash.Validation.Historical Zcash.Chain.Historical.Branch
open Zcash.Pools.Transparent.Script

/-- The successful replacement, not a supplied Script certificate, gives the
actual input and branch-local ancestry of the selected occurrence. -/
example {p : Interpreters} {backend : Backend Id} {c : Controller} {keys blocks} {edge : Edge}
    {n i dto wire} {view : Zcash.Transaction.Supported.View}
    (transport : Refines p (validateM backend)) (prior : ScriptCertified p ScriptLocal.combined c.active)
    (ok : (switchM (validateScriptsM backend ScriptLocal.combined) c keys blocks).failure = none)
    (mem : edge ∈ (switchM (validateScriptsM backend ScriptLocal.combined) c keys blocks).published.active.records)
    (ordinary : 0 < n) (projected : edge.result.commitments.projection.block.transactions[n]? = some dto)
    (original : edge.result.commitments.projection.view.transactions[n]? = some view) (found : view.inputs[i]? = some wire) :
    ScriptOccurrence p edge ScriptLocal.primitives n dto view i wire :=
  published_input transport prior ok mem ordinary projected original found

example {sha hash before raw time result ordinal dto tx i wire previous coin events}
    (accepted : ScriptExecution.AcceptedInput sha hash ScriptLocal.primitives before raw time result ordinal dto
      tx i wire previous coin events) {n : Nat} {trial : VM.Trial} {digest : ByteArray} {b : Bool}
    (atTrial : events[n]? = some (.verify trial digest b)) :
    ScriptDigest.DigestSpec hash ScriptLocal.primitives tx previous i trial digest ∧
      (b = true ↔ ScriptEcdsa.Valid trial.candidate.key trial.der digest) :=
  ⟨(ScriptLocal.reached_verification accepted atTrial).1, (ScriptLocal.reached_verification accepted atTrial).2.1⟩

private def bytes (s : String) : IO ByteArray := do
  let some b := EthLib.Base.hexBytes? s.toList | throw (IO.userError "non-hexadecimal input")
  return b

/-- Configured H300 V5 P2PKH: raw key, stripped DER and raw signing digest.
This executable checks these values, not the ancestry of a block. -/
public def main : IO Unit := do
  let key ← bytes "030add3a0b74e0053ff5884654468d7ee8ec40d7cbd7fe15f2fd9a596616a7c337"
  let der ← bytes "3045022100f65216385704ce5f1cdb599b3da702a3987828e4652eb97d402256220669628c022038057392887069908910f0abd14cc9a8fd77acfedcfec5ba599a6de056b5a051"
  let digest ← bytes "3143e7ddaed6b9674cc184a7090fe864cc927fda8953ddf1f50d501aa84d58df"
  let h ← bytes "0ada1792c85edf8f4ec5a867105457f8db037121"
  let p := ScriptLocal.primitives
  unless (p.hash .hash160 key).val == h && p.verify key der digest && !p.verify key der (digest.set! 0 0) do
    throw (IO.userError "P2PKH hash or verification disagreement")
  IO.println "configured V5: HASH160 matched; raw ECDSA true; changed message false"
