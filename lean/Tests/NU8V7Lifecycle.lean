import Zcash.Runtime.NU8Selection
import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Formal

open Lean Zcash.Types Zcash.Runtime Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Primitives.Ironwood

private def hex (x : ByteArray) : Json := .str (Zcash.Runtime.WireV7.Transport.encodeHex x)
private def word (x : Hash32) : Json := hex x.toWireBytes
private def hash (x : ByteArray) : Json := hex (Digest.sha x).val

private def formal {b e} (rows : CheckedRows b e) (context : Policy.Context) : Option Bool := do
  let i := rows.input context
  if rev : i.revision = .postNu63 then
    if count : 0 < i.actions.length ∧ i.actions.length < 65536 then
      if len : i.proof.size = 2720 + 2272 * i.actions.length then
        some (i.check ⟨rev,count,len,rows.matrix.domain⟩ postNu63)
      else none
    else none
  else none

private def exchangeControl (b : ActionPlan) (e : MixedShielded.Evidence) (check : CheckedRows b e) : Json :=
  match b.actions, check.rows with
  | a :: a' :: _, row :: row' :: tail =>
    let key := a.effect.rk
    let signatureRejected := !Zcash.Primitives.RedPallas.verify .spendAuth key.toWireBytes
      a.auth.message.val a'.auth.signature
    let messageRejected := !Zcash.Primitives.RedPallas.verify .spendAuth key.toWireBytes
      a'.auth.message.val a.auth.signature
    let bindingRejected := !Zcash.Primitives.RedPallas.verify .binding e.derived.toWireBytes
      a.auth.message.val b.binding.signature
    Json.mkObj [
      ("distinguishable", toJson (a.auth.message.val != a'.auth.message.val && row != row')),
      ("swappedRowsRejected", toJson (!actionRowsValid b check.flags b.actions (row' :: row :: tail))),
      ("swappedSignaturesRejected", toJson signatureRejected),
      ("swappedMessagesRejected", toJson messageRejected),
      ("spendInsteadOfBindingMessageRejected", toJson bindingRejected)]
  | _, _ => Json.null

/-- Read the same prepared job and real response delivered to the normal
validator. The formal diagnostic does not write state, set a receipt bit,
or turn a missing private witness into a rejection. -/
private def observe (height : Nat) (out : IO.FS.Stream) : NU8Acceptance.ExchangeMap := fun b => {b with
  collect := fun c plan => do
    let result ← b.collect c plan
    if c.prepared.request.parent.economics.cut.height != height then return result
    let .ok replies := result | return result
    for ((job,e),index) in ((MixedShielded.jobs plan).zip replies.shielded).zipIdx do
      let .modern call := job | continue
      let .protocol action := call.bundle | continue
      if Checked : checkAction e.derived action e.receipts = true then
        let checked := checkedRows Checked
        let input := checked.input c.prepared.flight.context
        let report := Json.mkObj [
          ("candidate", word c.prepared.block.headerId), ("original",word c.prepared.block.fingerprint),
          ("height",toJson height), ("job",toJson c.prepared.request.parameters.job), ("index",toJson index),
          ("pool",toJson action.pool.typeId), ("source",toJson (NU8MixedShieldedWire.requestJob NU8MixedShieldedWire.productionLimits c.prepared job).toOption),
          ("proofSha256",hash input.proof), ("matrix",toJson (checked.rows.map (List.map word))),
          ("native",toJson (e.receipts.map Receipt.accepted)), ("formal",toJson (formal checked c.prepared.flight.context)),
          ("controls",exchangeControl action e checked)]
        out.putStrLn report.compress
        out.flush
    return result}

def main (args : List String) : IO Unit := do
  let file :: rawHeight :: rest := args | throw (IO.userError "expected REPORT HEIGHT and NU8 selection arguments")
  let some height := rawHeight.toNat? | throw (IO.userError "invalid observation height")
  IO.FS.withFile file .write fun handle =>
    NU8Selection.runWith rest (observe height (IO.FS.Stream.ofHandle handle))
