module

import Tests.NU8Witness.Originals
import Zcash.Experimental.NU8.Authorization.LegacyExec
import Zcash.Experimental.NU8.Coins.InventoryExec
import Zcash.Experimental.NU8.Coins.EconomicsExec
import Zcash.Transaction.V7.Envelope.Writer
import Zcash.Transaction.V7.Transparent.Writer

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

private def fromExcept (r : Except String α) : IO α :=
  match r with
  | .error e => throw (IO.userError e)
  | .ok a => pure a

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
