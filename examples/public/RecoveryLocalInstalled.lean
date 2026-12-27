module

public import Zcash.Chain.Historical.RecoveryLocal
meta import Zcash.Validation.Historical.RecoveryLocal

open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Chain.Historical.Branch

namespace RecoveryLocalInstalled

example (p : Interpreters) (c : Controller) (x : Candidate) :
    validateRecoveryKeys p c x = (show Checker Id from validateRecoveryKeys p) c x := rfl

example [Monad m] (backend : Backend m) (c : Controller) (x : Candidate) :
    validateRecoveryKeysM backend c x = (show Checker m from validateRecoveryKeysM backend) c x := rfl

open Zcash.Pools.Sapling in
/-- The selected published output consumes its actual funding occurrence.
    No interpretation of the supplied AEAD output is an input. -/
public theorem publishedFunding {interp c keys blocks} {edge : Edge} {v r i a}
    (prior : RecoveryKeyCertified interp c.active RecoveryLocal.profile)
    (success : (switchM (validateRecoveryWith interp RecoveryLocal.profile) c keys blocks).failure = none)
    (member : edge ∈ (switchM (validateRecoveryWith interp RecoveryLocal.profile) c keys blocks).published.active.records)
    (selected : SaplingRecovery.selected edge.result.commitments.projection = some v)
    (present : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (response : SaplingRecovery.responses edge.result.receipts = [r])
    (found : (SaplingAuthorization.componentOf v).outputs[i]? = some a) :
    let result := edge.result
    ∃ n tx priorObligations next remaining,
      Recovery.Related (Recovery.keyPrimitives Recovery.localPrimitives) (a.materialize edge.source.raw) n ∧
      result.completion.recovered[i]? = some (n.project i) ∧
      result.prepared.block.transactions.head? = some tx ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.take i)
        (sourceActiveCoinbaseOutputObligations result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy) priorObligations ∧
      SourceConsumeCoinbaseOutput (SourceShieldedCoinbaseOutputMatch (n.project i)) priorObligations next ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.drop (i+1)) next remaining ∧
      SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch tx.outputs remaining [] := by
  have step := RecoveryKeys.Step.ofSwitch (validateRecoveryKeys_refines interp RecoveryLocal.profile) prior success member
  exact (RecoveryLocal.saplingInstalled (ironwood := RecoveryLocal.profile.ironwood) step selected present response).1.fundingAt found

open Zcash.Pools.Orchard in
/-- Staged deployment still owes its hash/tree/resource refinement. Every
    unselected interpretation gives the same selected trace and ledger. -/
public theorem publishedIronwood (p : Recovery.Primitives) {interp c keys blocks} {backend : Backend Id}
    {edge : Edge} {v r i a} (sound : Refines interp (validateM backend))
    (prior : RecoveryKeyCertified interp c.active RecoveryLocal.profile)
    (success : (switchM (validateRecoveryWithM backend RecoveryLocal.profile) c keys blocks).failure = none)
    (member : edge ∈ (switchM (validateRecoveryWithM backend RecoveryLocal.profile) c keys blocks).published.active.records)
    (selected : IronwoodRecovery.selected edge.result.commitments.projection = some v)
    (response : IronwoodRecovery.responses edge.result.receipts = [r]) (found : v.ironwood.actions[i]? = some a) :
    Zcash.Chain.Historical.SourceLedgerDelta edge.before edge.result.commitments.projection.block
      edge.result.prepared.feeTotal edge.result.after ∧
    ∃ t o n, r.ironwoodRecovery[i]? = some t ∧ edge.result.completion.ironwoodRecovered[i]? = some o ∧
      IronwoodRecovery.Entry (Recovery.localPrimitives p) edge.source.raw edge.result.prepared.block.rawSha256
        v.branchId.toNat i a t o n := by
  have step := RecoveryKeys.Step.ofSwitch (validateRecoveryKeysM_refines sound RecoveryLocal.profile) prior success member
  have result := RecoveryLocal.ironwoodInstalled p step selected response
  obtain ⟨_, t, o, n, trace, _, installed, entry, _⟩ := result.1.actionAt found
  exact ⟨result.2.2.2, t, o, n, trace, installed, entry⟩

public theorem lateVetoRetry {backend : Backend Id} {c : Controller} {keys blocks base scope x y prepared reason}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (validateRecoveryWithM backend RecoveryLocal.profile) ⟨base, c.generation⟩ blocks scope x)
    (progressed : c.generation < scope.generation)
    (ready : prepareM backend scope x.source = .ok prepared)
    (veto : RecoveryKeys.check prepared (backend.authorize prepared x.receipts : Exchanges Id).receipts
      RecoveryLocal.profile = .error reason)
    {retry : Checked ⟨c.active, scope.generation + 1⟩ y}
    (candidate : validateM backend ⟨c.active, scope.generation + 1⟩ y = .ok retry)
    (healthy : RecoveryKeys.check retry.result.checked.scope retry.result.receipts RecoveryLocal.profile = .ok ()) :
    let check := validateRecoveryWithM backend RecoveryLocal.profile
    let failed := switchM check c keys blocks
    failed.failure = some (.finish reason) ∧ 0 < failed.progress ∧ failed.published.active = c.active ∧
      scope.generation < failed.published.generation ∧
      switchM check failed.published [] [y] = ⟨install retry, none, 1⟩ := by
  have stopped := switch_validateRecoveryKeysM_veto cut issued ready veto
  obtain ⟨parent, _, fresh, retried⟩ := retry_after_validateRecoveryKeysM_veto cut issued ready veto candidate
  exact ⟨by rw [stopped], by simpa only [stopped] using Nat.sub_pos_of_lt progressed,
    parent, fresh, by simpa only [healthy] using retried⟩

end RecoveryLocalInstalled

open Zcash.Pools.Orchard.Recovery Zcash.Primitives.ChaCha20Poly1305 in
public def main : IO Unit := do
  let key := zeros 32
  let plaintext := le 64 1
  let .ok wire := encryptBytes key (zeros 12) ByteArray.empty plaintext | throw (IO.userError "outgoing fixture")
  let check := fun (ciphertext supplied : ByteArray) =>
    let op := Operation.Out key ciphertext
    let program : Plan ByteArray := .request op .done
    (program.replayKeysM (m := StateM (List (Option ByteArray))) (fun _ _ answer => modify (answer :: ·))
      [⟨op.role, op.input, supplied⟩] RecoveryLocal.profile.ironwood).run []
  let (.ok original, [some actual]) := check wire plaintext | throw (IO.userError "authenticated answer refused")
  unless original == plaintext && actual == plaintext do throw (IO.userError "changed plaintext")
  let (.error .transcript, [some honest]) := check wire (zeros 64) | throw (IO.userError "provider contradiction passed")
  unless honest == plaintext do throw (IO.userError "observer reported supplied answer")
  let badTag := wire.set! 79 (wire[79]! ^^^ 1)
  let (.error .transcript, [none]) := check badTag plaintext | throw (IO.userError "authentication refusal fell through")
  IO.println "ok: selected recovery rejects contradictory and unauthenticated answers before use"
