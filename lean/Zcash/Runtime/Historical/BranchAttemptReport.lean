module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Runtime.Historical.BranchAuthorizationReport
public import Zcash.Runtime.Report
public import Zcash.Runtime.Historical.Ironwood
public import Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.JoinSplitProofs

namespace Zcash.Runtime.Historical.BranchProbe
open Lean Zcash.Validation.Historical Zcash.Chain.Historical.Branch Zcash.Primitives.Historical
open Zcash.Runtime.Report (Series Document value json object)
open AuthorizationReport (saplingSites actionSite sproutProofs)

/-- The inventories carried by this exact checked occurrence, independent of
the optional trace sink. `null` denotes an unselected authorizer, not an
empty selected inventory. The Action signature policy comes from each site. -/
public def localAuthorizationSeries {c : Controller} {input : Candidate}
    (accepted : Checked c input) : Series :=
  Series.object [
    ("sapling", (accepted.localAuthorization.map saplingSites).getD (Series.text "null")),
    ("action", match accepted.localAction with
      | none => Series.text "null"
      | some ⟨_, inventory⟩ => Series.object [
        ("fullCoverage", Series.value inventory.fullCoverage),
        ("sites", Series.arrayList inventory.val fun site =>
          actionSite (if site.signatureCheck.isSome then .fullLocal else .localOnly) site)])]

@[expose] public def localAuthorizationDocument {c : Controller} {input : Candidate}
    (accepted : Checked c input) : Document :=
  (localAuthorizationSeries accepted).document

/-- The legacy per-attempt stderr trace is optional. Do not turn a closed
trace sink into a negative authorization or disturb the native sessions. -/
public def traceAttempt (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (sprout : JoinSplitPlan.Groth16Mode) (phgr : JoinSplitPlan.PhgrMode)
    (signatureMode : Option JoinSplitPlan.LocalSignatureMode)
    (state : List (String × Json)) (wire : List Job → List Job) (c : Controller) {input : Candidate}
    (accepted : Checked c input) : IO Unit := do
  let saplingFields : List (String × Document) := accepted.localAuthorization.toList.flatMap fun inventory =>
    [("saplingProofMode", value "local-sapling"), ("localSapling", (saplingSites inventory).document)]
  let actionFields : List (String × Document) := match accepted.localAction with
    | none => []
    | some ⟨_, inventory⟩ => [("ironwoodProofMode", value mode.name),
        ("localAction", (Series.arrayList inventory.val (actionSite mode)).document)]
  let sproutFields : List (String × Document) := if sprout == .native then [] else
    [("sproutGroth16Mode", value sprout.name),
      ("sproutGroth16Proofs", (sproutProofs .sproutGroth16 accepted.result.receipts).document)]
  let phgrFields : List (String × Document) := if phgr == .native then [] else
    [("sproutPhgrMode", value (JoinSplitPlan.PhgrMode.name phgr)),
      ("sproutPhgrProofs", (sproutProofs .phgr accepted.result.receipts).document)]
  let signatures := match signatureMode with
    | none => []
    | some mode => [("joinSplitSignatureMode", value (JoinSplitSignatures.name mode)),
        ("joinSplitSignatures", JoinSplitSignatures.observationsDocument mode accepted.result)]
  unless saplingFields.isEmpty && actionFields.isEmpty && sproutFields.isEmpty && signatures.isEmpty &&
      phgrFields.isEmpty && state.isEmpty do
    let row := object <| (state.map fun (k,v) => (k,json v)) ++
      saplingFields ++ actionFields ++ sproutFields ++ phgrFields ++ signatures ++ [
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
