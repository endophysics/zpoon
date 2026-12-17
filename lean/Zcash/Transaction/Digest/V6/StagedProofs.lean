module

public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.Digest.V6.Staged
public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Transaction.AuthorizationCommitment.V6.Exec
public import Zcash.Transaction.SignatureDigest.V6.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Staged

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Transaction
open Zcash.Transaction.Digest.V5.Staged (runM WithinLimit run_truthful)

/-- A raw version tag is checked for every request, including inherited stages. -/
theorem request_version (job occurrence index : Nat) (request : Option Nat) (stage person input) :
    ((scope job occurrence index request).request stage person input).version = some 6 := rfl

/-- The selected partial order is finite and succeeds when its messages fit
and the provider truthfully answers each associated layer. -/
theorem identity_truthful (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful hash batch (exchange batch)) (job occurrence limit : Nat)
    (view : V6.View) (fits : WithinLimit (Identity.V6.tree view) limit) :
    runM (m := Id) exchange (scope job occurrence 0 none) (Identity.V6.tree view) limit =
      .ok (Identity.V6.digest hash view).raw :=
  run_truthful hash exchange truth _ _ fits

theorem authorization_truthful (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful hash batch (exchange batch)) (job occurrence limit : Nat)
    (view : V6.View) (fits : WithinLimit (AuthorizationCommitment.V6.tree view) limit) :
    runM (m := Id) exchange (scope job occurrence 0 none) (AuthorizationCommitment.V6.tree view) limit =
      .ok (AuthorizationCommitment.V6.digest hash view).raw :=
  run_truthful hash exchange truth _ _ fits

/-- The same checked explicit-context plan is used by the pure and staged
signers. Input ordinal and the external request identity remain separate. -/
theorem signature_truthful (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful hash batch (exchange batch)) (job occurrence request limit : Nat)
    (view : V6.View) (context : SignatureDigest.V6.Context) {node : Digest.V5.Node}
    (plan : SignatureDigest.V6.tree view context = .ok node) (fits : WithinLimit node limit) :
    ∃ signature, SignatureDigest.V6.digest hash view context = .ok signature ∧
      runM (m := Id) exchange (scope job occurrence (match context.target with
        | .shielded => 0
        | .transparent index _ => index) (some request)) node limit = .ok signature.raw := by
  refine ⟨⟨node.eval hash⟩, ?_, run_truthful hash exchange truth _ _ fits⟩
  simp [SignatureDigest.V6.digest, plan, bind, Except.bind, pure, Except.pure]

end Zcash.Transaction.Digest.V6.Staged
