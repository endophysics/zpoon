module

import all Zcash.Runtime.Historical.RedPallas.Session
import all Zcash.Runtime.Historical.Pallas.Transport
meta import Zcash.Runtime.Historical.RedPallas.Session
meta import Zcash.Runtime.Historical.Pallas.Transport

namespace Tests.SproutRedPallasRouting

open Lean Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical

private def job (kind : JobKind) (ordinal : Nat) : Job :=
  ⟨kind, 1, 0, 0, 0, "", ordinal, 0, [], .empty, .empty, [], none, .empty, .empty⟩

private def row (kind : JobKind) (ordinal proofs spends binding : Nat) : Receipt :=
  { job := job kind ordinal, ok := true, code := .ok, sigops := 0, merkleRoot := none,
    mutated := false, sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs, spendSignatures := spends,
    bindingSignatures := binding }

private def actionReport : Zcash.Validation.Historical.Pallas.SdkInputs :=
  let sig := ByteArray.mk (Array.replicate 64 0)
  ⟨.orchard, 5, .insecurePreNu62, 3, -5, 0, ⟨ByteArray.mk (Array.replicate 32 0), rfl⟩, .empty, 0, sig,
    [⟨0, 1, 2, 3, 4, 5, sig, []⟩]⟩

private def routesAction (proofs : JoinSplitPlan.Groth16Mode) (nativeProof : Bool) : Bool :=
  let rows := [row .header 0 0 0 0, row .sproutAppend 0 0 0 0, row .joinSplitSignature 1 0 0 0,
    row .sproutGroth16 1 1 0 0, row .orchardVerify 2 1 1 1]
  let report := Json.mkObj [("actionAuthorization", Pallas.Transport.sdkJson actionReport)]
  let empty := Json.mkObj []
  let finalize := Json.mkObj [("receipts", .arr (if nativeProof then #[empty, empty, report] else #[empty, report]))]
  match Zcash.Primitives.Groth16.selectedSproutKey with
  | .error _ => false
  | .ok key =>
    let route : JoinSplitPlan.ProofRoute := { groth16 := match proofs with
      | .standalone => .standalone key
      | .compare => .compare key
      | .native => .native }
    match LocalSignatures.attachments {trees := true, recovery := true} true route finalize rows with
    | .ok [none, none, none, none, some action] =>
        action.balance == -5 && action.actions.length == 1 && action.actions.head?.any (·.nullifier == 2)
    | _ => false

-- The exact Action report stays with the later external Action job even
-- though three earlier rows are locally owned. Compare retains proof input.
#guard routesAction .standalone false
#guard routesAction .compare true
#guard !routesAction .compare false
#guard !routesAction .standalone true

end Tests.SproutRedPallasRouting
