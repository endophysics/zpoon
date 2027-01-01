module

import Tests.NU8Witness.Originals
import Zcash.Experimental.NU8.Authorization.LegacyExec
import Zcash.Experimental.NU8.Coins.InventoryExec
import Zcash.Experimental.NU8.Coins.EconomicsExec
import Zcash.Transaction.V7.Envelope.Writer
import Zcash.Transaction.V7.Transparent.Writer
import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Validation.Historical.ScriptLocal

open Zcash.Encoding.Fields Zcash.Types Zcash.Transaction.V7
open Zcash.Experimental.NU8 Zcash.Transaction.Digest.V7

private def sites : Nat := 202

/-- PUSHDATA2 520 bytes, DROP, repeated 19 times, then OP_TRUE. Each
actual locking program is below 10,000 bytes, has 19 ops and no sigops. -/
private def lock : ByteArray :=
  let chunk := (ByteArray.mk #[0x4d, 0x08, 0x02]).fastAppend
    (ByteArray.mk (Array.replicate 520 0)) |>.push 0x75
  (List.range 19).foldl (fun b _ => b.fastAppend chunk) ByteArray.empty |>.push 0x51

private def inputs : List Transparent.Input :=
  (List.range sites).map fun i => ⟨⟨1, i.toUInt32⟩, 0xffffffff⟩

private def raw : Except DecodeError ByteArray := do
  let records := List.replicate sites (⟨ByteArray.mk #[0], .empty⟩ : Transparent.AuthValue)
  let t ← Transparent.encode ⟨inputs, [⟨1, ByteArray.mk #[0x51]⟩], [], [], some 0,
    some ⟨records, []⟩⟩
  let surplus := Int.ofNat sites - 1
  Envelope.encode ⟨⟨0x80000007, 0x8787a320, Zcash.Network.NU8.branchId.toNat, 0⟩,
    [⟨⟨0, 0⟩, surplus⟩, ⟨⟨5, 0⟩, -surplus⟩],
    [⟨⟨0, 0⟩, t.effect⟩], t.auth.toList.map (⟨⟨0, 0⟩, ·⟩)⟩

private def check (reason : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError reason)

private def fromExcept (r : Except Coins.ResolverError α) : IO α :=
  match r with
  | .error e => throw (IO.userError (reprStr e))
  | .ok a => pure a

open Zcash.Encoding.Words Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
  Zcash.Validation.Historical Zcash.Primitives.Blake2b256 in
/-- Supplied parent scripts, not accepted ancestry. Capture one genuine
CHECKSIG trial and replay its signing transcript beyond the former ceiling.
The DER signature encodes zero for s, so Script must reject. -/
private def historicalWorkspace : IO Unit := do
  let count := 1687
  let selected := 17
  let job := 11
  let occurrence := 42
  let unlock := (ByteArray.mk #[9, 0x30, 6, 2, 1, 1, 2, 1, 0, 1, 33, 2]).fastAppend
    (ByteArray.mk (Array.replicate 32 0))
  let header := ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
    0, 0, 0, 0, 0, 0, 0, 0]
  let raw := (List.range count).foldl (fun out i =>
    let point := (1 : Hash32).appendWireBytes out
    let sig := if i == selected then unlock else .empty
    appendUInt32 (appendVarBytes (appendUInt32 point i.toUInt32) sig) 0xffffffff)
    (appendCompactSize64 header count)
  let raw := (appendVarBytes (appendI64 (raw.push 1) 1) (ByteArray.mk #[0x51])).fastAppend
    (ByteArray.mk #[0, 0, 0])
  let .ok view := Zcash.Transaction.V5.decodeExact ⟨raw, 0, raw.size⟩ |
    throw (IO.userError "historical V5 source")
  let tx := ScriptDigest.TxView.v5 view
  let some wire := view.inputs[selected]? | throw (IO.userError "missing historical input")
  check "wrong historical source" (ScriptExecution.admittedAt .nu5 tx &&
    view.inputs.length == count && raw.size < Zcash.Types.maxBlockBytes)
  let checksig := ByteArray.mk #[0xac]
  let last := lock.set! (lock.size - 1) 0x52
  let parents (large : Bool) : List Zcash.Validation.Historical.Output := (List.range count).map fun i =>
    let script := if i == selected then checksig
      else if !large then ByteArray.mk #[0x51]
      else if i == count - 1 then last else lock
    ⟨1, script⟩
  let backend ← ScriptBackend.Backend.create ""
  let coin : Zcash.Validation.Historical.Output := ⟨1, checksig⟩
  let collect (previous : List Zcash.Validation.Historical.Output) :
      IO (Array (List Batch.Reply) × List VM.Event) := do
    let batches ← IO.mkRef #[]
    let signing ← IO.mkRef #[]
    let (events, verdict) ← ScriptTrace.drive (fun ordinal event =>
      ScriptTrace.answer backend batches signing job occurrence tx previous selected Lean.Json.null
        ordinal event (concrete := true) (profile := ScriptLocal.ecdsa))
      (ScriptExecution.program tx selected wire coin)
    match events, verdict with
    | [.attempt c, .verify trial _ false], .error .falseTop =>
      check "historical trial changed sites" (c == trial.candidate && trial.tag == 1)
    | _, _ => throw (IO.userError "did not reach the expected historical signature refusal")
    check "unexpected historical SHA signing work" (← signing.get).isEmpty
    return (← batches.get, events)
  let previous := parents true
  let (batches, events) ← collect previous
  let (small, _) ← collect (parents false)
  let first := batches[0]?.getD []
  let scriptsRequest (replies : List Batch.Reply) :=
    (replies.find? (fun r => decide (r.request.stage = .v5ScriptPubKeys))).map (·.request)
  let (some scripts, some short) := (scriptsRequest first, scriptsRequest (small[0]?.getD [])) |
    throw (IO.userError "missing historical scripts preimage")
  let firstBytes := appendVarBytes .empty lock
  let selectedOffset := selected * firstBytes.size
  let expected := (count - 1) * firstBytes.size + 2
  check "historical size must depend on parent scripts"
    (scripts.input.size == expected && expected > Batch.maxInputBytes &&
      short.input.size == count * 2 && short.input.size < Batch.maxInputBytes)
  check "historical script order or framing changed"
    (scripts.personalization.val == "ZTxTrScriptsHash".toUTF8 &&
      scripts.input.extract 0 firstBytes.size == firstBytes &&
      scripts.input.extract selectedOffset (selectedOffset + 2) == appendVarBytes .empty checksig &&
      scripts.input.extract (expected - firstBytes.size) expected == appendVarBytes .empty last)
  let stages : List Batch.Stage := first.map (fun r => r.request.stage)
  let transparent : List Batch.Stage :=
    [.v5Prevouts, .v5Amounts, .v5ScriptPubKeys, .v5Sequence, .v5Outputs, .v5SelectedInput]
  check "historical frontier order changed" (decide ((stages.drop 1).take 6 = transparent))
  check "historical scope changed" (batches.all fun rs => rs.all fun r =>
    let q := r.request
    q.job == job && q.occurrence == occurrence && q.index == selected &&
      q.signingRequest == some (ScriptDigest.signingRequest selected 1) && q.version.isNone)
  let replay : ScriptTrace.Capture :=
    ⟨[], batches, ← IO.mkRef 0, true, ← IO.mkRef false, false, #[]⟩
  let exchange := replay.exchange (m := IO) fun _ =>
    throw (IO.userError "historical signing escaped the retained exchange")
  let result ← ScriptDigest.checkM exchange job occurrence tx previous selected events []
  check "historical checked replay did not exhaust the captured requests"
    (result.isOk && (← replay.exhausted) && !(← replay.replayMismatch))
  replay.position.set 0
  let changed ← ScriptDigest.checkM exchange job occurrence tx (parents false) selected events []
  check "historical replay accepted a different parent vector"
    (!changed.isOk && (← replay.replayMismatch) && !(← replay.exhausted))
  IO.println s!"historical V5 signing: {raw.size} original bytes, {scripts.input.size} reached spent-script bytes (short parent: {short.input.size}), checked local replay"

/-- Original wire is decoded, parent entries are validated and consumed in
order by the actual resolver, and every selected job uses actual cached
signing output. The parent inventory is supplied, not accepted ancestry. -/
public def main : IO Unit := do
  let .ok bytes := raw | throw (IO.userError "source writer")
  let profile := Tests.NU8Witness.profile
  let co := profile.consensus
  let cut : Fees.Cut := ⟨profile.profileSha256, Fees.revision, co.activations.nu8,
    co.subsidy.maxSubsidy, (1 : Hash32).toWireBytes, 499, 500⟩
  let parameters : Coins.Parameters := ⟨Zcash.Network.NU8.branchId.toNat, 42, 2000000⟩
  let occurrence : Coins.Occurrence := ⟨1, ⟨bytes, 0, bytes.size⟩, .all⟩
  let entries := inputs.map fun input =>
    let point := input.previousOutput
    (point, (⟨point, .legacy ⟨1, lock⟩, 490, false, 5, none⟩ : Coins.Coin))
  let inventory ← fromExcept (Coins.load co cut entries)
  let ([row], after) ← fromExcept (Coins.walk co cut.height (Coins.readFrame parameters)
      (.ofList [(1 : Hash32)]) 1 ∅ inventory [occurrence]) | throw (IO.userError "not one resolved row")
  check "spent order or installation changed" (row.spent.map (·.point) == inputs.map (·.previousOutput) &&
    after.size == 1 && after[(⟨row.frame.txid, 0⟩ : OutPoint)]?.isSome)
  let economic ← fromExcept (Coins.economicRow co row)
  check "wrong source fee" (economic.paid == Int.ofNat sites - 1)
  let .modern _ roots := row.frame.body | throw (IO.userError "not modern")
  let some signed ← fromExcept (Coins.sign parameters row) | throw (IO.userError "missing signing")
  let added := signed.result.trace.drop roots.trace.length
  let amounts :: scripts :: pq :: messages := added | throw (IO.userError "missing spent roots")
  let expectedBytes := sites * (lock.size + 3)
  check "did not cross old workspace limit" (expectedBytes > 2000000 && bytes.size < 2000000)
  check "wrong framed scripts root" (decide (scripts.role = .scripts) && scripts.request.input.size == expectedBytes &&
    scripts.request.input.extract 0 (lock.size + 3) == appendVarBytes .empty lock &&
    decide (amounts.role = .amounts) && decide (pq.role = .pqSpent) && pq.request.input.isEmpty)
  let jobs := Authorization.Legacy.jobsFor row (some signed)
  check "missing signing jobs" (jobs.length == sites && messages.length == sites &&
    jobs.map (·.message) == signed.result.signatures &&
    messages.map (fun m => m.request.signingRequest) == (List.range sites).map (fun i => some (i + 1)))
  for job in jobs do
    match Authorization.Legacy.replay ⟨job, []⟩ with
    | .ok (.ok ()) => pure ()
    | _ => throw (IO.userError s!"locking script failed at input {job.context.inputIndex}")
  IO.println s!"supplied-state workspace growth: {bytes.size} wire bytes, {scripts.request.input.size} reached spent-script preimage bytes, {jobs.length} ordered signing jobs and successful Script executions"
  historicalWorkspace
