module

public import Zcash.Runtime.NU8ParallelVM
meta import Zcash.Runtime.NU8ParallelVM
meta import Zcash.Runtime.NU8ScriptBackend
meta import Zcash.Runtime.V7LegacyDriver
meta import Zcash.Experimental.NU8.Authorization.LegacyExec

open Lean Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport
open Zcash.Experimental.NU8.Authorization.Legacy Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical

private def bytes (s : String) : IO ByteArray := IO.ofExcept (decodeHex (.str s))
private def push (s : ByteArray) : ByteArray := (ByteArray.empty.push s.size.toUInt8) ++ s

private def require (name : String) (actual : Bool) : IO Unit :=
  unless actual do throw (IO.userError name)

private def digest (input : ByteArray) : IO Zcash.Primitives.Blake2b256.Digest :=
  if width : input.size = 32 then pure ⟨input,width⟩ else throw (IO.userError "message width")

public def main : IO Unit := do
  let (profile, rest) ← IO.ofExcept (NU8ScriptBackend.options ["--local-script-hashes", "--workers", "2", "--local-ecdsa"])
  let (reversed, _) ← IO.ofExcept (NU8ScriptBackend.options ["--local-ecdsa", "--local-script-hashes"])
  require "ownership flags" (profile.name == "combined" && reversed.name == profile.name && rest == ["--workers", "2"])
  require "overlapping ownership" ((NU8ScriptBackend.options ["--local-ecdsa", "--local-script"]).isOk == false)
  IO.FS.withTempDir fun dir => do
    let missing := (dir / "must-not-be-opened").toString
    let backend ← ScriptBackend.Backend.create missing profile
    -- Preserve the primitive witness from Tests.ScriptEcdsaExample, including its raw message.
    let key ← bytes "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
    let der ← bytes "304402200908103d02f1870206cb87e064b77c2b149d29d7a259a4b0806a5c6587132cd20220069c3a53a5b7f8d0ce7f16b5d1051ecdac70e5f4e36a157e893d6add2c8542fa"
    let message ← bytes "030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc"
    let wrong := message.set! 0 (message[0]! ^^^ 1)
    let context : VM.Context := ⟨2,3,0,0,.modern,true⟩
    let good : Job := ⟨1,context,push (der.push 1),(push key).push 0xac,← digest message⟩
    let bad : Job := { good with occurrence := 2, message := ← digest wrong, lock := good.lock.push 0x91 }
    let (events,result) ← ScriptTrace.drive (V7LegacyProbe.answer backend "local" 11 good) (program good)
    let [.attempt _, .verify _ raw true] := events | throw (IO.userError "positive trial")
    require "original positive message" (raw == message && result.isOk)
    let task ← NU8ParallelVM.legacyTask missing "local" 11 bad profile
    let .ok row := task.value | throw (IO.userError "selected worker failed")
    let [.attempt cand, .verify trial raw false] := row.record.events | throw (IO.userError "negative trial")
    require "OP_NOT consumes false" (row.failure.isNone && task.operations == 2 && raw == wrong)
    let wrongResult : Record := ⟨bad,[.attempt cand,.verify trial raw true]⟩
    require "true-for-false substitution" (!scriptCheck profile [wrongResult])
    let foreign : Record := ⟨bad,[.attempt cand,.verify trial message true]⟩
    let .error .foreign := replay foreign | throw (IO.userError "foreign message accepted")
    let rows := [
      (0xa6, "9c1185a5c5e9fc54612808977ee8f548b2258d31"),
      (0xa7, "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
      (0xa8, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
      (0xa9, "b472a266d0bd89c13706a4132ccfb16f7c3b9fcb"),
      (0xaa, "5df6e0e2761359d30a8275058e299fcc0381534545f55cf43e41983f5d4c9456")]
    let mut lock := ByteArray.empty
    let mut expected := #[]
    for (op, hex) in rows do
      let digest ← bytes hex
      expected := expected.push digest
      lock := ((lock.push 0).push op ++ push digest).push 0x88
    let hashJob : Job := { good with unlock := .empty, lock := lock.push 0x51 }
    let (hashed, verdict) ← ScriptTrace.drive (V7LegacyProbe.answer backend "local" 11 hashJob) (program hashJob)
    let outputs := hashed.filterMap fun e => match e with
      | .hash _ _ input digest => if input.isEmpty then some digest else none
      | _ => none
    require "five reached original empty-operand hashes" (verdict.isOk && outputs.toArray == expected)
    let inProcessContext := (List.range 40).foldl (fun j _ => Json.arr #[j]) Json.null
    let localResult ← NU8ScriptBackend.call backend inProcessContext (.verify trial raw false)
    require "fully local Script does not inherit context nesting from the native frame"
      (localResult == .verify trial raw false)
    let invalid := NU8ScriptBackend.call backend .null (.verify trial .empty false)
    let errored ← try invalid *> pure false catch _ => pure true
    let cause ← backend.takeFailure
    require "invalid selected message is a protocol failure, not false or native fallback"
      (errored && (cause.map (·.kind)) == some .protocol)
  IO.println "NU8 selected Script callbacks: exact hash bytes, positive and negative VM continuations, foreign readback, typed invalid request"
