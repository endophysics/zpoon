module

public import Zcash.Experimental.NU8.Acceptance.SaplingInputsOpening

public section
namespace Downstream.NU8SaplingInputs

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.SaplingInputs
open Zcash.Pools.Sapling.Statement

/-- Read the Spend at an original transaction and description ordinal on a
locally verified edge. No independently assembled Sapling certificate or
native signature truth is required. -/
theorem readSpend {m q child build c work answers authorized trees mmr i tx}
    (edge : Transition (Acceptance.RedJubjub.meaning m) q child build c work answers authorized trees mmr)
    (atTx : c.prepared.block.view.transactions[i]? = some (.v7 tx)) :
    ∃ row view roots, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern view roots ∧
      ∀ owner, view.shielded.sapling = some owner →
        ∀ (j : Nat) effect, owner.body.effects.spends[j]? = some effect →
          ∃ s bs k bundle rep evidence spend,
            V7BundleAt c.prepared work.plan answers.shielded i tx row view s bs k bundle rep evidence
              (Acceptance.RedJubjub.primitives m.shielded) ∧ bundle.source = owner ∧
            V7SpendAt i row view s bundle rep evidence j effect spend ∧
            Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend spend).rk
              spend.auth.message.val spend.auth.signature := by
  obtain ⟨row,view,roots,resolved,body,read⟩ := v7Readback edge atTx
  refine ⟨row,view,roots,resolved,body,?_⟩
  intro owner present j effect atEffect
  obtain ⟨s,bs,k,bundle,rep,evidence,bound,ownerEq⟩ := read owner present
  rw [← ownerEq] at atEffect
  obtain ⟨spend,selected⟩ := bound.spendAt atEffect
  exact ⟨s,bs,k,bundle,rep,evidence,spend,bound,ownerEq,selected,bound.protocolSpend selected⟩

/-- Witness extraction is conditional; it does not require the binding
extractor or any trust in a caller-selected nullifier. -/
theorem extractedSpend {p plan es i tx row view s bs k bundle rep evidence prim j effect spend extractor}
    (bound : V7BundleAt p plan es i tx row view s bs k bundle rep evidence prim)
    (selected : V7SpendAt i row view s bundle rep evidence j effect spend)
    (proofs : ProofExtraction prim bundle rep evidence.receipts extractor) :
    ∃ assignment witness, Extracted bundle rep evidence.receipts extractor assignment ∧
      assignment.spends[j]? = some witness ∧ Concrete.SpendEquations (rep.spend spend) witness ∧
      effect.nullifier = (Concrete.derive witness).nullifier := by
  obtain ⟨assignment,returned⟩ := bound.extract proofs
  obtain ⟨witness,atWitness,_,equations,nullifier⟩ := selected.extracted returned
  exact ⟨assignment,witness,returned,atWitness,equations,nullifier⟩

end Downstream.NU8SaplingInputs
