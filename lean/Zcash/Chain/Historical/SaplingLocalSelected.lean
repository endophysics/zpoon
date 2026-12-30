module

public import Zcash.Chain.Historical.SaplingLocalLifecycle
public import Zcash.Chain.Historical.SaplingSelectedCircuit
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open SaplingCircuit SaplingEquationCircuit

/-- The selected Bellman systems use the very keys of the local run. The
verifier establishes the rows before any setup or extraction premise. -/
theorem LocalSite.selectedRows {keys artifact} (site : LocalSite keys) :
    CheckedRows (selection keys artifact) site.plan site.proofBytes :=
  site.checkedRows (fun _ _ _ h => checked_iff_equation.mpr h)

set_option maxRecDepth 2048 in
/-- The selected key/matrix association comes from the offline certificates.
Extraction remains an assumption on this exact locally accepted transcript;
no batch verdict, provider coordinates or private runtime input enter here. -/
theorem AcceptedSite.openSelected {keys} {accepted : LocalAccepted keys} {raw ordinal tx site artifact parameters}
    (siteAt : AcceptedSite accepted raw ordinal tx site)
    (matrices : checkSystems artifact = true) (certs : Certificates keys artifact parameters)
    {r : BalanceReturns LocalTranscript}
    (events : site.BalanceSecurity (selected matrices) r)
    (extract : ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes) :
    ∃ a, OpenedBundle accepted raw ordinal tx site (selected matrices) r a :=
  siteAt.openCircuit (sel := selection keys artifact) (selected matrices) (certifiedSetup certs)
    events extract site.selectedRows

/-- The source-derived local checker and actual installed tree from the
original-byte public entrypoint. This is the producer for history consumers. -/
theorem LocalStep.ofExact {keys sha blake sinsemilla pedersen before raw time receipts}
    {accepted : LocalAccepted keys}
    (done : validateExactLocal keys sha blake sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted) :
    LocalStep sha blake pedersen before raw time accepted := by
  refine ⟨validateExactLocal_sound done, ?_⟩
  cases ready : MixedBlockValidation.prepare sha blake before ⟨raw, 0, raw.size⟩ time with
  | error error => simp [validateExactLocal, ready, bind, Except.bind, Except.mapError] at done
  | ok scope =>
    have finished : finishLocal keys blake sinsemilla pedersen scope (receipts scope.prepared) = .ok accepted := by
      simpa [validateExactLocal, ready, bind, Except.bind, Except.mapError] using done
    exact finishLocal_saplingTree finished

end Zcash.Validation.Historical.SaplingGroth16
