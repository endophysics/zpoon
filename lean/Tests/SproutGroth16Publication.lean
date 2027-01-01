module

import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.JoinSplitSignatures
import Zcash.Runtime.Historical.SproutPublication
import Zcash.Runtime.Historical.AuthorizationMode

namespace Tests.SproutGroth16Publication

open Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe

-- A proof may be adjacent to another proof of the same transaction. Both
-- local slots disappear without reordering or deduplicating PHGR or signatures.
example (template : Job) :
    let phgr := { template with kind := .phgr, joinSplitIndex := 0 }
    let signed := { template with kind := .joinSplitSignature, txIndex := 3 }
    let first := { template with kind := .sproutGroth16, txIndex := 3, joinSplitIndex := 0 }
    let second := { first with joinSplitIndex := 1 }
    let jobs := [phgr, signed, first, second, phgr]
    Groth16Mode.standalone.wireJobs jobs = [phgr, signed, phgr] ∧
      Groth16Mode.compare.wireJobs jobs = jobs := ⟨rfl, rfl⟩

example : AuthorizationMode.retained ["--local-state-trees", "--local-sapling", "--local-sprout-groth16"] =
    some ⟨.native, .fullLocal, {trees := true}, .standalone, .native⟩ := rfl

example : AuthorizationMode.select ["--local-sprout-groth16", "--compare-sprout-groth16"] = none := rfl

-- The documented Pedersen CLI selects these exact owners, not the
-- separate covered validator (which the Pedersen entrypoint rejects).
example : route "local" ["--local-state-trees", "--local-coinbase-recovery", "--local-sapling",
    "--local-action-authorization"] =
    some (⟨.fullLocal, .fullLocal, { trees := true, recovery := true }, .native, .native⟩, none, none) := rfl

-- The ordinary worker exposes the decoded original interval and equation.
example {p providers limit c x tx row} {ok : Checked c x}
    (selected : providers.sproutGroth16.mode ≠ .native)
    (laws : StateIOExchanges p providers (withState providers.state providers.receiptMode))
    (ran : Returned (attemptWith providers limit (withState providers.state providers.receiptMode) c x) (.ok ok))
    (checked : MixedBlockValidation.CheckedJoinSplit Zcash.Primitives.Blake2b256.hash ok.result tx row)
    (covered : row.input.revision = .groth16) :
    row.OriginalGroth16 tx.authorization x.source.raw := by
  have installed := attemptWith_groth16_installed laws (fun _ issued => worker_sproutAuthorizer selected issued false) ran
  exact installed.checked checked covered

-- Signature ownership follows from the actual backend, not a caller proof
-- that the signature fields survived Script or state authorizers.
example {p providers limit c x tx row mode} {ok : Checked c x}
    (selected : providers.joinSplitSignatures = some mode)
    (laws : StateIOExchanges p providers (withState providers.state providers.receiptMode))
    (ran : Returned (attemptWith providers limit (withState providers.state providers.receiptMode) c x) (.ok ok))
    (checked : MixedBlockValidation.CheckedJoinSplit p.blake ok.result tx row) :
    (mode.deployment.adapter ok.result.prepared.era).Valid Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512
      tx.authorization.input := by
  exact checked.localAuthorization (attemptWith_joinsplitAuthorization laws
    (fun _ issued => worker_signatureAuthorizer selected issued false) ran)

-- Consume the actual returned replay and then the original statement at a
-- selected occurrence, with no native proof interpretation or extractor.
example {p providers limit book key result} (equihash : Bool)
    (selected : providers.sproutGroth16.mode ≠ .native)
    (laws : StateIOExchanges p providers (replayBackend providers
      (fun b => withState providers.state providers.receiptMode (if equihash then withEquihash b else b))))
    (ran : Returned (publishRetained providers limit
      (fun b => withState providers.state providers.receiptMode (if equihash then withEquihash b else b)) book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Suffix base fresh result.book.current.active ∧
      ∀ edge ∈ fresh, ∀ site ∈ SproutSource.fromOriginal edge.result.commitments.projection,
        Description.revision site.description = .groth16 →
        ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
          row.OriginalGroth16 tx.authorization edge.source.raw := by
  obtain ⟨tip, base, fresh, _, ticket, _, _, suffix, _, proof, _⟩ :=
    publishRetained_groth16 laws (fun _ issued => worker_sproutAuthorizer selected issued equihash) ran success
  exact ⟨tip, base, fresh, ticket, suffix, fun edge mem site source => (proof edge mem).atOccurrence source⟩

end Tests.SproutGroth16Publication
