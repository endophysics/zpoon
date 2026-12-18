module

import Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs

namespace Tests.V7AuthorizationSchemes
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Pools.Orchard.Statement
open Zcash.Transaction.V7.Shielded (Pool)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Types (Hash32)

-- Model only: vary the operation, never infer it from the bytes or the pool.
private def spendOnly : ActionAlgorithms where
  proof := fun _ _ _ _ => True
  spendSignature := fun _ _ _ _ => True
  bindingSignature := fun _ _ _ _ => False

variable (pool : Pool) (i : Nat) (key : Hash32) (msg : Digest) (sig : ByteArray)

theorem spendControl :
    spendOnly.callMeaning pool ⟨.actionSignature i, .signature key msg sig⟩ := True.intro

#print axioms spendControl

theorem sharedTuple :
    spendOnly.callMeaning pool ⟨.actionSignature i, .signature key msg sig⟩ ∧
    ¬ spendOnly.callMeaning pool ⟨.binding, .signature key msg sig⟩ := by
  first | exact ⟨True.intro, id⟩ | fail "scheme-check: shared tuple"

theorem bindingReceipt :
    ¬ ActionReceiptMeaning spendOnly pool [⟨⟨.binding, .signature key msg sig⟩, true⟩] := by
  intro meaning
  first | exact meaning ⟨⟨.binding, .signature key msg sig⟩, true⟩ (by simp) rfl
        | fail "scheme-check: receipt"

theorem malformed (alg : ActionAlgorithms) (rows : List (List Hash32)) :
    ¬ alg.callMeaning pool ⟨.aggregateProof, .signature key msg sig⟩ ∧
    ¬ alg.callMeaning pool ⟨.actionSignature i, .proof rows sig⟩ ∧
    ¬ alg.callMeaning pool ⟨.binding, .proof rows sig⟩ ∧
    ¬ alg.callMeaning pool ⟨.spendSignature i, .signature key msg sig⟩ ∧
    ¬ alg.callMeaning pool ⟨.spendProof i, .proof rows sig⟩ ∧
    ¬ alg.callMeaning pool ⟨.outputProof i, .proof rows sig⟩ :=
  ⟨id, id, id, id, id, id⟩

private def representedSpendOnly : ActionSemanticAlgorithms where
  proof := fun _ _ _ _ => True
  spendSignature := fun _ _ _ _ => True
  bindingSignature := fun _ _ _ _ => False

theorem noSpendOnlyVerification {g adapter b inputs anchor flags} :
    ¬ ActionVerified g adapter representedSpendOnly b inputs anchor flags := by
  intro verified
  first | exact verified.binding | fail "scheme-check: represented binding"

theorem bindingBridge {raw sem adapter b inputs}
    (bridge : ActionVerifierMeaning raw sem adapter b inputs) (point : Point)
    (derived : adapter.bindingKey b = point.representation) :
    raw.bindingSignature b.pool (adapter.bindingKey b) b.binding.message b.binding.signature →
    sem.bindingSignature b.pool point b.binding.message b.binding.signature := by
  first | exact bridge.binding point derived | fail "scheme-check: verifier bridge"

-- Consume the actual existential answer, not an independently supplied receipt
-- or verification predicate. Both roles use the same checked adapter and plan.
theorem fromPlan {p q plan j x r v roots s bs answers b}
    (planned : Planned p q plan j x r v roots s bs) (covered : Covered plan answers)
    (mem : Bundle.protocol b ∈ bs) :
    ∃ a ∈ answers, a.job = job q.parent.economics.cut s (.protocol b) ∧
      ∃ flags rows, b.source.body.effects.flags = some flags ∧
        actionRowsValid b flags b.actions rows = true ∧
        let adapter := actionAdapterFromRows rows a.derived
        (∀ raw, ActionReceiptMeaning raw b.pool a.receipts →
          raw.bindingSignature b.pool (adapter.bindingKey b) b.binding.message b.binding.signature ∧
          ∀ pair ∈ b.actions.zipIdx, raw.spendSignature b.pool pair.1.effect.rk
            pair.1.auth.message pair.1.auth.signature) ∧
        (∀ g inputs anchor raw sem, ActionRepresentation g adapter b inputs anchor flags →
          ActionReceiptMeaning raw b.pool a.receipts → ActionVerifierMeaning raw sem adapter b inputs →
          sem.bindingSignature b.pool (g.bindingKey (b.actions.map (fun a => (inputs a).cv))
            b.source.owner.balance) b.binding.message b.binding.signature ∧
          ∀ (n : Nat) (a : Action), b.actions[n]? = some a → sem.spendSignature b.pool (inputs a).rk
            a.auth.message a.auth.signature) := by
  obtain ⟨a, ha, eq, flags, rows, atFlags, valid, _, rawResult, represented⟩ := planned.actions covered mem
  refine ⟨a, ha, eq, flags, rows, atFlags, valid, ?_⟩
  first
  | exact ⟨fun alg meaning =>
      let result := rawResult alg meaning
      ⟨result.binding, result.actions⟩,
      fun g inputs anchor raw sem representation receipt verifier =>
      let result := represented g inputs anchor raw sem representation receipt verifier
      ⟨result.binding, fun _ _ selected => result.actionAt selected⟩⟩
  | fail "scheme-check: plan"

theorem bindingAntecedent {g primitives sem b inputs transcript t}
    (extraction : ActionExtraction g primitives sem b inputs transcript t) :
    sem.bindingSignature b.pool (g.bindingKey (b.actions.map (fun a => (inputs a).cv))
      b.source.owner.balance) b.binding.message b.binding.signature →
      ∃ zero, extraction.bindingReturned zero := by
  first | exact extraction.bindingSignature | fail "scheme-check: binding extraction"

end Tests.V7AuthorizationSchemes
