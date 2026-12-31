module

public import Zcash.Runtime.WireV7.Transport
public import Zcash.Transaction.Digest.V7.Exec
public import Zcash.Transaction.Digest.V7.Reconstruction
import Zcash.Runtime.NU8Report

public section

namespace Zcash.Runtime.WireV7.DigestObservation
open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256 Zcash.Runtime.WireV7.Transport

private def number (j : Json) (name : String) := j.getObjVal? name >>= Json.getNat?
private def hex (b : ByteArray) := toJson (encodeHex b)
private def kindName : Kind → String
  | .legacy => "legacy" | .pq => "pq" | .spend => "spend" | .action => "action" | .binding => "binding"

def siteId (j : Json) : Except String SiteId := do
  let name ← j.getObjValAs? String "kind"
  let some kind := [Kind.legacy, .pq, .spend, .action, .binding].find? (kindName · == name)
    | throw "unknown signing-site kind"
  return ⟨⟨← number j "type", ← number j "variant"⟩, kind, ← j.getObjValAs? (Option Nat) "index"⟩

private def siteFields (s : Site) :=
  [("type", toJson s.id.key.typeId), ("variant", toJson s.id.key.variant),
   ("kind", toJson (kindName s.id.kind)), ("index", toJson s.id.index), ("info", hex s.info)]

private def roles := #["header", "deltas", "prevouts", "sequence", "outputs", "pqEffects", "transparent",
  "coinbase", "spendCompact", "spendNoncompact", "spends", "outputCompact", "outputMemos",
  "outputNoncompact", "saplingOutputs", "sapling", "orchardCompact", "orchardMemos", "orchardNoncompact",
  "orchard", "ironwoodCompact", "ironwoodMemos", "ironwoodNoncompact", "ironwood", "effects", "txid",
  "pqAuth", "transparentAuth", "saplingAuth", "orchardAuth", "ironwoodAuth", "auths", "auth", "amounts",
  "scripts", "pqSpent", "signature"]

private def checkedRole (o : Observation) : Except String String := do
  let r := o.request
  let some name := roles[r.index]? | throw "unknown digest role"
  unless r.stage = .primitive ∧ r.index = Staged.roleIndex o.role do throw "incorrect primitive role"
  return name

private def observation (o : Observation) (name : String) : Json :=
  let r := o.request
  Json.mkObj [("role", toJson name), ("person", hex r.personalization.val),
    ("job", toJson r.job), ("occurrence", toJson r.occurrence), ("version", toJson r.version),
    ("signingRequest", toJson r.signingRequest), ("input", hex r.input), ("digest", hex o.digest.val)]

/-- Check the logical trace shape before rendering optional copies of its
messages, which may contain the entire spent-script input. -/
def check (out : Computed) : Except String Unit := do
  let rows := out.work.elim [] Prod.snd
  unless rows.length = out.result.signatures.length do throw "wrong signing cardinality"
  for o in out.result.trace do discard (checkedRole o)

private def render (id route : String) (out : Computed) : Json :=
  let q := out.query
  let rows := out.work.elim [] Prod.snd
  let signatures := rows.zipWith (fun s d => Json.mkObj (siteFields s.site ++
    [("context", hex s.context), ("digest", hex d.val)])) out.result.signatures
  let trace := out.result.trace.filterMap fun o => (checkedRole o).toOption.map (observation o)
  Json.mkObj [("id", toJson id), ("status", toJson "ok"), ("route", toJson route),
    ("job", toJson q.scope.job), ("occurrence", toJson q.scope.occurrence),
    ("start", toJson q.cursor.position), ("limit", toJson q.cursor.limit),
    ("branch", toJson out.view.envelope.header.branch), ("contextual", toJson q.branch.isSome),
    ("reconstructed", hex (fields out.view).reassemble), ("txid", hex out.result.txid.val),
    ("auth", hex out.result.auth.val), ("sites", toJson ((inventory out.view).map (Json.mkObj ∘ siteFields))),
    ("signatures", toJson signatures), ("trace", toJson trace)]

def success (id route : String) (out : Computed) : Except String Json :=
  (check out).map fun _ => render id route out

open Zcash.Runtime.NU8Report (Document array object value)

private def siteDocumentFields (s : Site) :=
  [("type",value s.id.key.typeId),("variant",value s.id.key.variant),
    ("kind",value (kindName s.id.kind)),("index",value s.id.index),("info",NU8Report.hex s.info)]

private def renderDocument (id route : String) (out : Computed) : Document :=
  let q := out.query
  let rows := out.work.elim [] Prod.snd
  object [("id",value id),("status",value "ok"),("route",value route),
    ("job",value q.scope.job),("occurrence",value q.scope.occurrence),
    ("start",value q.cursor.position),("limit",value q.cursor.limit),
    ("branch",value out.view.envelope.header.branch),("contextual",value q.branch.isSome),
    ("reconstructed",fun write => NU8Report.hex (fields out.view).reassemble write),
    ("txid",NU8Report.hex out.result.txid.val),("auth",NU8Report.hex out.result.auth.val),
    ("sites",array fun emit => do for site in inventory out.view do emit (object (siteDocumentFields site))),
    ("signatures",array fun emit => do
      let mut digests := out.result.signatures
      for signing in rows do
        let d :: rest := digests | throw (IO.userError "wrong signing cardinality")
        emit (object (siteDocumentFields signing.site ++
          [("context",NU8Report.hex signing.context),("digest",NU8Report.hex d.val)]))
        digests := rest),
    ("trace",array fun emit => do
      for o in out.result.trace do
        let name ← IO.ofExcept (checkedRole o)
        let r := o.request
        emit (object [("role",value name),("person",NU8Report.hex r.personalization.val),
          ("job",value r.job),("occurrence",value r.occurrence),("version",value r.version),
          ("signingRequest",value r.signingRequest),("input",NU8Report.hex r.input),
          ("digest",NU8Report.hex o.digest.val)]))]

end Zcash.Runtime.WireV7.DigestObservation
