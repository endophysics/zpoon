module

public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.RecoveryKeys

public section

namespace Zcash.Runtime.Historical.RecoveryKeys

open Lean Zcash.Validation.Historical Zcash.Primitives.Historical
open Protocol (hexOfBytes)

/-- The legacy Sapling observation remains separate from the key observations.
    Both contain the actual computation from the same dependent replay. -/
def recover (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (profile : Zcash.Validation.Historical.RecoveryKeys.Profile := {})
    (mode : MixedBlockValidation.ReceiptMode := .native) :
    Except MixedBlockValidation.Error Unit × (Array Json × Array Json) :=
  (Zcash.Validation.Historical.RecoveryKeys.checkM (m := StateM (Array Json × Array Json))
    (fun site role input supplied answer => do
      let row := [
        ("txIndex", toJson site.job.txIndex), ("outputIndex", toJson site.ordinal),
        ("rawSha256", .str site.job.rawSha256.displayHex), ("branchId", toJson site.branch),
        ("start", toJson site.start), ("role", .str role), ("input", .str (hexOfBytes input)),
        ("supplied", .str (hexOfBytes supplied)), ("local", (answer.map (.str ∘ hexOfBytes)).getD .null),
        ("match", toJson (answer.any (· == supplied)))]
      if site.job.kind == .coinbaseRecovery && (role == "gd" || role == "commit") then
        modify (fun (pedersen, keys) => (pedersen.push (Json.mkObj (("format", toJson (reprStr site.format)) :: row)), keys))
      else
        let pool := if site.job.kind == .coinbaseRecovery then "sapling" else "ironwood"
        let fields := [("pool", toJson pool), ("format", toJson site.format), ("source", .str (hexOfBytes site.source)),
          ("job", ((Protocol.encodeJobs [site.job]).getArrVal? 0).toOption.getD .null)]
        modify (fun (pedersen, keys) => (pedersen, keys.push (Json.mkObj (fields ++ row))))) scope receipts profile mode
  ).run (#[], #[])

end Zcash.Runtime.Historical.RecoveryKeys
