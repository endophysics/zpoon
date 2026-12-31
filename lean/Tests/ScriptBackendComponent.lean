module

import Zcash.Runtime.Historical.ScriptBackendCapacity
import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Runtime.Historical.ScriptBackendCapacity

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

/-- 1025 associated replies require at least two native frames. Distinct
identities and alternating digests expose omissions, reversal and duplication. -/
private def batchBoundary (backend : Backend) : IO Unit := do
  let requests := (List.range (maxBatch + 1)).map fun i =>
    { request with index := i, input := if i % 2 == 0 then empty else input }
  let replies ← backend.blake requests
  let expected ← Backend.localBlake [request, { request with input }]
  let [a, b] := expected | throw (IO.userError "missing BLAKE reference values")
  require (replies.map (·.request) == requests && replies.all (fun r =>
    r.digest == (if r.request.index % 2 == 0 then a.digest else b.digest))) "partitioned BLAKE order or result"

open Zcash.Encoding.Fields (appendCompactSize64 appendVarBytes)
open Zcash.Encoding.Words (appendUInt32)
open Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Primitives.Blake2b256

/-- One compact V5 spending transaction, with independently supplied resolved
coins. The large scripts each use legal bounded elements and fewer than 201
ops. The selected CHECKSIG hashes **all** prior scripts under ZIP 244. This is
a supplied-state integration test, not an accepted historical-chain fixture. -/
private def digestBoundary (backend : Backend) : IO Unit := do
  let unlock : ByteArray := ⟨#[9, 0x30, 6, 2, 1, 1, 2, 1, 1, 1, 33, 2,
    0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
    0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98]⟩
  let others := 1700
  let mut raw := appendCompactSize64
    ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (others + 1)
  for i in [:others + 1] do
    raw := raw.fastAppend ⟨Array.replicate 32 0x42⟩
    raw := appendUInt32 raw (UInt32.ofNat i)
    raw := appendVarBytes raw (if i == 0 then unlock else empty)
    raw := appendUInt32 raw 0xffffffff
  raw := raw.fastAppend ⟨#[0, 0, 0, 0]⟩
  let .ok view := Zcash.Transaction.V5.decodeExact ⟨raw, 0, raw.size⟩
    | throw (IO.userError "malformed ZIP 244 boundary transaction")
  let first : Output := ⟨1, ⟨#[0xac]⟩⟩
  let pushed : ByteArray := (⟨#[0x4d, 8, 2]⟩ : ByteArray).fastAppend ⟨Array.replicate 520 0x42⟩
  let script := (List.range 19).foldl (fun acc _ => (acc.fastAppend pushed).push 0x75) empty
  let script := script.push 0x51
  let previous := first :: List.replicate others (⟨1, script⟩ : Output)
  let some wire := view.inputs[0]? | throw (IO.userError "missing reached input")
  let tx := ScriptDigest.TxView.v5 view
  let plan := ScriptExecution.program tx 0 wire first
  let batches ← IO.mkRef #[]
  let signing ← IO.mkRef #[]
  let (events, _) ← ScriptTrace.drive
    (ScriptTrace.answer backend batches signing 9 2 tx previous 0 (.str "zip244-boundary")) plan
  let [.attempt _, .verify trial observed _] := events
    | throw (IO.userError "ZIP 244 input did not reach ECDSA")
  let recorded ← batches.get
  require (recorded.any fun rows =>
    match rows.dropWhile (fun row => row.request.stage != .v5Amounts) with
    | amounts :: scripts :: sequences :: _ =>
      amounts.request.input.size ≤ Batch.maxInputBytes &&
      scripts.request.stage == .v5ScriptPubKeys && scripts.request.input.size > Batch.maxInputBytes &&
      sequences.request.stage == .v5Sequence && sequences.request.input.size ≤ Batch.maxInputBytes
    | _ => false) "expected a regular / streamed / regular ZIP 244 frontier"
  let reference ← IO.mkRef #[]
  let localExchange := fun requests => do
    let replies ← Backend.localBlake requests
    reference.modify (·.push replies)
    return replies
  let .ok (.ready expected) ← ScriptDigest.messageM localExchange 9 2 tx previous 0 1 trial
    | throw (IO.userError "local ZIP 244 reference failed")
  require (recorded == (← reference.get)) "mixed physical batches changed reply order, identity or digest"
  require (observed == expected.val) "streamed ZIP 244 digest differs from the original schedule"

public def main (args : List String) : IO UInt32 := do
  let capacity := args.contains "--capacity"
  let (path, badPath) ← match args.filter (· != "--capacity") with
    | [path] => pure (path, none)
    | [path, badPath] => pure (path, some badPath)
    | _ => throw (IO.userError "expected native worker path, optional bad worker path and optional --capacity")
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
    if capacity then
      batchBoundary backend
      digestBoundary backend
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
