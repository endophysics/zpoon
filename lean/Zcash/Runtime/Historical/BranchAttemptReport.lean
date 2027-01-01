module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Runtime.Historical.BranchReport
public import Zcash.Runtime.Report
public import Zcash.Runtime.Historical.Ironwood
public import Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.JoinSplitProofs
import all Zcash.Runtime.Historical.Ironwood
import all Zcash.Runtime.Historical.RedJubjub.Gate

namespace Zcash.Runtime.Historical.BranchProbe
open Lean Zcash.Validation.Historical Zcash.Chain.Historical.Branch Zcash.Primitives.Historical
open Zcash.Runtime.Report (Document value json object array text)

private def saplingSitesDocument {scope : MixedBlockValidation.Prepared}
    (inventory : Zcash.Validation.Historical.Ironwood.SaplingInventory scope) : Document :=
  array fun emit => do
    for site in inventory.2.sites do
      match site with
      | .v4 _ proof => emit (json (RedJubjub.v4Observation proof))
      | .modern source proof => emit (json (RedJubjub.observation ⟨source, proof.signatures⟩ true true))

/-- The inventories carried by this exact checked occurrence, independent of
the optional trace sink. `null` denotes an unselected authorizer, not an
empty selected inventory. The Action signature policy comes from each site. -/
public def localAuthorizationDocument {c : Controller} {input : Candidate}
    (accepted : Checked c input) : Document :=
  object [
    ("sapling", (accepted.localAuthorization.map saplingSitesDocument).getD (text "null")),
    ("action", match accepted.localAction with
      | none => text "null"
      | some ⟨_, inventory⟩ => object [
        ("fullCoverage", value inventory.fullCoverage),
        ("sites", array fun emit => do
          for site in inventory.val do
            let policy := if site.signatureCheck.isSome then .fullLocal else .localOnly
            emit (json (Zcash.Runtime.Historical.Ironwood.siteJson policy site)))])]

/-- The legacy per-attempt stderr trace is optional. Do not turn a closed
trace sink into a negative authorization or disturb the native sessions. -/
public def traceAttempt (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (sprout : JoinSplitPlan.Groth16Mode) (signatureMode : Option JoinSplitPlan.LocalSignatureMode)
    (state : List (String × Json)) (wire : List Job → List Job) (c : Controller) {input : Candidate}
    (accepted : Checked c input) : IO Unit := do
  let saplingFields : List (String × Document) := accepted.localAuthorization.toList.flatMap fun inventory =>
    [("saplingProofMode", value "local-sapling"), ("localSapling", saplingSitesDocument inventory)]
  let actionFields : List (String × Document) := match accepted.localAction with
    | none => []
    | some ⟨_, inventory⟩ => [("ironwoodProofMode", value mode.name),
        ("localAction", array fun emit => do
          for site in inventory.val do emit (json (Zcash.Runtime.Historical.Ironwood.siteJson mode site)))]
  let sproutFields : List (String × Document) := if sprout == .native then [] else
    [("sproutGroth16Mode", value sprout.name),
      ("sproutGroth16Proofs", array fun emit => do
        for row in accepted.result.receipts do
          if row.job.kind == .sproutGroth16 then
            if let some proof := row.sproutProof then
              emit (object <| [("txIndex",value row.job.txIndex), ("joinSplitIndex",value row.job.joinSplitIndex)] ++
                Protocol.sproutProofFields proof))]
  let signatures := match signatureMode with
    | none => []
    | some mode => [("joinSplitSignatureMode", value (JoinSplitSignatures.name mode)),
        ("joinSplitSignatures", JoinSplitSignatures.observationsDocument mode accepted.result)]
  unless saplingFields.isEmpty && actionFields.isEmpty && sproutFields.isEmpty && signatures.isEmpty &&
      state.isEmpty do
    let row := object <| (state.map fun (k,v) => (k,json v)) ++
      saplingFields ++ actionFields ++ sproutFields ++ signatures ++ [
        ("finished", value true), ("issued", value (c.generation + 1)),
        ("height", value accepted.result.after.height),
        ("receiptJobs", Protocol.encodeJobsDocument (wire (accepted.result.receipts.map (·.job))))]
    let write : IO Unit := do
      let out ← IO.getStderr
      row out.write
      out.putStrLn ""
      out.flush
    discard <| write.toBaseIO

end Zcash.Runtime.Historical.BranchProbe
