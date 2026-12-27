module

public import Zcash.Runtime.Historical.SaplingTree
public import Zcash.Validation.Historical.ConcretePedersen
import all Zcash.Runtime.Historical.SaplingTree

public section

namespace Zcash.Runtime.Historical.Pedersen

open Lean Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Pools.Sapling.NoteTree (nodeBytes)

/-- Observe the request and actual returned value. This does not open a native
    compressor; it uses the same wire-shaped records as the other tree route. -/
def exchange (trace : IO.Ref (Array Json)) (request : SaplingTreeStaged.Request) :
    IO (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)) := do
  let .ok sent := SaplingTree.requestJson request | return .error .requestLimit
  let received := ConcretePedersen.exchange request
  let .ok replies := received | return received
  let encoded := replies.mapM fun reply => do
    let echoed ← SaplingTree.requestJson reply.echo
    pure (Json.mkObj [("request", echoed), ("result", .str (encodeHex (nodeBytes reply.result)))])
  match encoded with
  | .error e => return .error e
  | .ok rows =>
    trace.modify (·.push (Json.mkObj [("request", sent), ("replies", .arr rows.toArray)]))
    return received

/-- Each observation names the selected original occurrence (transaction 0 in
    the plan), and represents one reached, structurally associated recomputation.
    A bad reply retains its observation; a native refusal reaches no such call. -/
def recover (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except MixedBlockValidation.Error Unit × Array Json :=
  (ConcretePedersen.checkRecoveryM (m := StateM (Array Json)) (fun trace op supplied answer =>
    modify (·.push (Json.mkObj [("txIndex", toJson (0 : Nat)), ("outputIndex", toJson trace.outputIndex),
      ("rawSha256", .str trace.rawSha256.displayHex), ("branchId", toJson trace.branchId),
      ("format", toJson (reprStr trace.format)), ("start", toJson trace.start),
      ("role", .str op.role), ("input", .str (encodeHex op.input)),
      ("supplied", .str (encodeHex supplied)), ("local", (answer.map (.str ∘ encodeHex)).getD .null),
      ("match", toJson (answer.any (· == supplied)))]))) scope receipts).run #[]

end Zcash.Runtime.Historical.Pedersen
