module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Check
public import Zcash.Runtime.WireV7.Transport

public section
namespace Zcash.Runtime.NU8RedPallas
open Lean Zcash.Experimental.NU8.Acceptance Zcash.Runtime.WireV7.Transport

def render (row : RedPallas.Observation) : Json :=
  let op := row.op
  let (tx, version, variant) := match op.job with
    | .old r _ => (r.ordinal, (match r.view with | .v5 _ => 5 | .v6 _ => 6), Json.null)
    | .modern j => (j.ordinal, 7, toJson j.bundle.owner.key.variant)
  let pool := match op.job.pool with
    | .orchard => "orchard" | .ironwood => "ironwood" | .sapling => "sapling"
  .mkObj [("job",toJson op.jobIndex), ("transaction",toJson tx), ("pool",.str pool),
    ("version",toJson version), ("variant",variant), ("index",toJson op.ordinal),
    ("role",.str (if op.ordinal.isSome then "actionSignature" else "binding")),
    ("key",.str (encodeHex op.key.toWireBytes)), ("message",.str (encodeHex op.message.val)),
    ("signature",.str (encodeHex op.signature)), ("accepted",toJson row.accepted), ("native",toJson row.native)]

/-- The output sink belongs to one attempt. No retained ticket, provider reply
or worker completion can inject a local decision into a later generation. -/
def observe (log : IO.Ref Json) (rows : List RedPallas.Observation) : IO Unit :=
  log.set (.arr (rows.toArray.map render))

def observed (log : IO.Ref Json) : Backend IO → Backend IO := RedPallas.withObserver (observe log)

end Zcash.Runtime.NU8RedPallas
