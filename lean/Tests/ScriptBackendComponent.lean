module

import Zcash.Runtime.Historical.ScriptBackend
meta import Zcash.Runtime.Historical.ScriptBackend

open Lean
open Zcash.Pools.Transparent.Script
open Zcash.Runtime.Historical.ScriptBackend
open Zcash.Runtime.LegacyIdentity (encodeHex)

private def site : VM.Site := ⟨.lock, ⟨#[0xa8]⟩, 0, 0xa8, 0⟩
private def input : ByteArray := ⟨#[0x61, 0x62, 0x63]⟩
private def empty : ByteArray := ⟨#[]⟩
private def request : Zcash.Primitives.Blake2b256.Batch.Request := {
  job := 1, occurrence := 2, stage := .primitive, index := 3
  personalization := ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, by decide⟩
  input := empty }

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

public def main (args : List String) : IO UInt32 := do
  let (path, badPath) ← match args with
    | [path] => pure (path, none)
    | [path, badPath] => pure (path, some badPath)
    | _ => throw (IO.userError "expected native worker path and optional bad worker path")
  let backend ← Backend.create path
  try
    let context := Json.mkObj [("occurrence", toJson (7 : Nat))]
    let event ← backend.call context (.hash site .sha256 input empty)
    match event with
    | .hash actualSite .sha256 actualInput output =>
      require (actualSite == site && actualInput == input &&
        encodeHex output == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "hash association or digest"
    | _ => throw (IO.userError "unexpected hash event")
    let replies ← backend.blake [request, { request with index := 4 }]
    match replies with
    | [a, b] =>
      require (a.request == request && b.request.index == 4 &&
        encodeHex a.digest == "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8" &&
        a.digest == b.digest) "BLAKE batch association or digest"
    | _ => throw (IO.userError "BLAKE cardinality")
    let mut refused := false
    try
      let _ ← backend.call context (.attempt ⟨site, 0, 0, empty, empty⟩)
    catch _ => refused := true
    require refused "attempt was sent as a primitive"
    let event ← backend.call context (.hash site .sha1 input empty)
    match event with
    | .hash _ .sha1 _ output => require (encodeHex output == "a9993e364706816aba3e25717850c26c9cd0d89d") "restart digest"
    | _ => throw (IO.userError "unexpected restarted hash event")
  finally
    backend.stop
  if let some badPath := badPath then
    let bad ← Backend.create badPath
    try
      for index in [3:9] do
        let mut refused := false
        try
          let _ ← bad.blake [{ request with index := index }]
        catch _ => refused := true
        require refused s!"accepted malformed reply {index}"
    finally
      bad.stop
  return 0
