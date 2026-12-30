module

public import Zcash.Experimental.NU8.Acceptance.SaplingLocal
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalCreators
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalReplay

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Validation.Historical
open Zcash.Pools.Sapling.Statement
open SaplingCircuit SaplingEquationCircuit
open SaplingAuthorization (Ordered componentOf)

/-- Read the deterministic Groth16 judgments from the exact selected V7
bundle. The receipt provenance does not supply a native proof premise. -/
theorem V7BundleAt.localProofs {keys residual p plan es i tx row v s bs k b rep e}
    (use : V7BundleAt p plan es i tx row v s bs k b rep e (SaplingLocal.primitives keys residual)) :
    V7Proofs keys b rep := by
  obtain ⟨spend, output⟩ := SaplingLocal.v7Proofs use
  exact ⟨spend, output⟩

/-- The suffix's original old-format Outputs also use the selected key, and
this readback keeps their original proof spans and local indices. -/
theorem OldOutputsAt.localOutputProof {keys residual p plan es i v r row k e inputs} {j : Nat} {effect}
    (use : OldOutputsAt p plan es i v r row k e (SaplingLocal.primitives keys residual) inputs)
    (atEffect : (componentOf v).outputs[j]? = some (effect : Zcash.Pools.Sapling.WireV5.Output.View)) :
    ∃ (input : OutputInputs) (proof : Zcash.Encoding.Fields.Span),
      inputs[j]? = some input ∧ (componentOf v).outputProofs[j]? = some proof ∧
      keys.Computed .output input (proof.extract v.bytes) := by
  obtain ⟨input, proof, _, atInput, atProof, _, _, _, _, valid⟩ := use.proofAt j effect atEffect
  exact ⟨input, proof, atInput, atProof, SaplingLocal.outputProof valid⟩

/-- Includes output-only and zero-balance bundles. The nonempty bundle's
original Binding site is verified locally, and its opening is conditional
on the same transcript and assignment used for the proof judgments. -/
theorem V7BundleAt.localCircuitNet {keys residual p plan es i tx row v s bs k b rep e artifact}
    (use : V7BundleAt p plan es i tx row v s bs k b rep e (SaplingLocal.primitives keys residual))
    (matrices : checkSystems artifact = true) (setup : (selection keys artifact).Setup)
    {returns : BalanceReturns V7CircuitTranscript}
    (extract : SaplingCircuit.ProofExtraction (selection keys artifact) returns.assignments use.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b))
    (binding : V7BalanceSecurity use.circuitTranscript returns) :
    ∃ a, returns.assignments use.circuitTranscript = some a ∧
      SatisfiedRows artifact (v7CircuitPlan b rep) a ∧
      Ordered group Concrete.primitives (v7CircuitPlan b rep) (projectAssignment a) ∧
      Fees.delta v.envelope 2 = (projectAssignment a).net := by
  obtain ⟨a, returned, sat, ordered⟩ := use.localProofs.circuitOrdered use.saplingSource matrices setup extract
  obtain ⟨balance, range⟩ := RedJubjub.modern_balance use.source use.owner
  exact ⟨a, returned, sat, ordered, balance.symm.trans (binding.net returned ordered use.protocolBinding use.bounds range)⟩

end Zcash.Experimental.NU8.Acceptance.SaplingInputs

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Validation.Historical
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Circuit (spendWitness)
open SaplingInputs (v7CircuitPlan v7CircuitProofBytes V7BalanceSecurity V7CircuitTranscript)
open SaplingCircuit SaplingEquationCircuit

variable {m localKeys past recent q child c work replies i j tx row v s bs k b rep e effect x a artifact returns assignment raw}
  {use : AcceptedSpend (SaplingLocal.meaning localKeys m) past recent q child c work replies i j tx row v s bs k b rep e effect x a}

/-- The selected worker's installed result supplies the same source step to
retained replay. The `prior` premise is the actual parent's fidelity, not
another authorization verdict. -/
theorem installedPreserves {m localKeys q out}
    (readback : ∀ _ : Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning localKeys m)) q.before,
      SaplingLocal.Installed localKeys (ProtocolPedersen.meaning m) q out) :
    Preserves (ProtocolPedersen.meaning (SaplingLocal.meaning localKeys m)) q out.after := by
  intro prior
  obtain ⟨build,c,work,replies,auth,trees,mmr,step,_⟩ := readback prior
  exact ⟨build,c,work,replies,auth,trees,mmr,step⟩

/-- An installation proof returned by the local worker is a producer for
this exact occurrence query. The worker's ordered local inventory remains
attached to the very transition from which the Spend is selected. -/
theorem installedSelectSpends {m localKeys past recent q out}
    (ran : SaplingLocal.Installed localKeys (ProtocolPedersen.meaning m) q out)
    (parent : Parent (SaplingLocal.meaning localKeys m) past recent q.before) :
    ∃ build c work replies auth trees mmr,
      Transition (ProtocolPedersen.meaning (SaplingLocal.meaning localKeys m)) q out.after build c work replies auth trees mmr ∧
      SaplingLocal.Used out work.plan replies.shielded ∧
      SpendSelection (SaplingLocal.meaning localKeys m) past recent q out.after c work replies := by
  obtain ⟨build,c,work,replies,auth,trees,mmr,step,inventory⟩ := ran
  exact ⟨build,c,work,replies,auth,trees,mmr,step,inventory,selectSpends parent step⟩

/-- Use the checked V7 input rows and both canonical signatures of this
selected original Spend; extraction neither replaces nor reselects them. -/
theorem AcceptedSpend.openLocalCircuit
    (used : AcceptedSpend (SaplingLocal.meaning localKeys m) past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    (matrices : checkSystems artifact = true) (setup : (selection localKeys artifact).Setup)
    (extract : SaplingCircuit.ProofExtraction (selection localKeys artifact) returns used.bundle.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b)) :
    ∃ assignment raw, CircuitSpend used (artifact := artifact) returns assignment raw ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .binding (v7CircuitPlan b rep).bindingKey b.binding.message.val b.binding.signature := by
  obtain ⟨assignment, raw, opened⟩ := used.circuitSpend used.bundle.localProofs matrices setup extract
  exact ⟨assignment, raw, opened, used.bundle.protocolSpend used.verifier, used.bundle.protocolBinding⟩

/-- The association comes from the same public certificate for the exact
selected keys, artifacts and parameter bytes. Extraction stays explicit. -/
theorem AcceptedSpend.openCertifiedCircuit {parameterBytes}
    (used : AcceptedSpend (SaplingLocal.meaning localKeys m) past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    (matrices : checkSystems artifact = true) (certs : Certificates localKeys artifact parameterBytes)
    (extract : SaplingCircuit.ProofExtraction (selection localKeys artifact) returns used.bundle.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b)) :
    ∃ assignment raw, CircuitSpend used (artifact := artifact) returns assignment raw ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .binding (v7CircuitPlan b rep).bindingKey b.binding.message.val b.binding.signature :=
  used.openLocalCircuit matrices (certifiedSetup certs) extract

/-- On the original transition the local Binding signature is sufficient
for the conditional accounting reduction, with no additional native gate. -/
theorem CircuitSpend.localInstalledBalance {r : BalanceReturns V7CircuitTranscript}
    (spent : CircuitSpend use (artifact := artifact) r.assignments assignment raw)
    (binding : V7BalanceSecurity use.bundle.circuitTranscript r) :
    Fees.delta v.envelope 2 = (projectAssignment assignment).net ∧
    child.sapling.valueBalance = q.before.sapling.valueBalance -
      (((work.effects.rows.take i).map (·.balance .sapling)).sum + (projectAssignment assignment).net +
        ((work.effects.rows.drop (i+1)).map (·.balance .sapling)).sum) :=
  spent.installedBalance binding use.bundle.protocolBinding

/-- The selected local Binding judgment also closes the full per-row
accounting readback, retaining the actual checked gross and pool steps. -/
theorem CircuitSpend.localInstalledNet {r : BalanceReturns V7CircuitTranscript} {build auth trees mmr}
    (spent : CircuitSpend use (artifact := artifact) r.assignments assignment raw)
    (step : Transition (ProtocolPedersen.meaning (SaplingLocal.meaning localKeys m))
      q child build c work replies auth trees mmr)
    (binding : V7BalanceSecurity use.bundle.circuitTranscript r) :
    ∃ economic, c.prepared.proposal.economics.rows[i]? = some economic ∧ economic.resolved = row ∧
      economic.flows = {Fees.flows7 v.shielded with transparent := row.flow} ∧
      economic.flows.sapling = Zcash.Accounting.PoolEffects.Flow.ofBalance (projectAssignment assignment).net ∧
      economic.flows.deltas.sapling = -(projectAssignment assignment).net ∧
      SourceMoney q.before.profile.consensus (economic.gross Zcash.Accounting.PoolEffects.Flow.release) ∧
      SourceMoney q.before.profile.consensus (economic.gross Zcash.Accounting.PoolEffects.Flow.deposit) ∧
      Coins.EconomicPoolSteps q.before.profile.consensus q.before.balances.physical
        c.prepared.proposal.economics.rows child.balances.physical ∧
      child.sapling.valueBalance = q.before.sapling.valueBalance +
        (Zcash.Accounting.PoolEffects.Deltas.sum
          (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas)).sapling :=
  spent.installedNet step binding use.bundle.protocolBinding

/-- Select the positive creator on either side of activation. A V7 creator's
proof checks come from its own local transition, not the spender's or a
caller-supplied verification result. -/
theorem CircuitSpend.localOrdinary {old suffix model}
    (spent : CircuitSpend use (artifact := artifact) returns assignment raw)
    (anchor : AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix)
    (positive : (spendWitness raw.get).value ≠ 0)
    (laws : LocalCreatorLaws (SaplingLocal.meaning localKeys m) localKeys past model artifact old suffix
      (spendWitness raw.get).path.position.toNat (spendWitness raw.get).oldCommitment.u)
    (matrices : checkSystems artifact = true) (setup : (selection localKeys artifact).Setup)
    (noCollision : ¬ PathDiscrepancy old suffix (spendWitness raw.get))
    (opening : ∀ creator, LocalCreator (SaplingLocal.meaning localKeys m) localKeys past model artifact old suffix
        (spendWitness raw.get).path.position.toNat (spendWitness raw.get).oldCommitment.u creator →
      ¬ Zcash.Validation.Historical.UtxoProvenance.SaplingOpening.ExtractionAmbiguity creator (spendWitness raw.get) ∧
      ¬ Zcash.Validation.Historical.UtxoProvenance.SaplingOpening.BindingFailure creator (spendWitness raw.get)) :
    ∃ creator, LocalCreator (SaplingLocal.meaning localKeys m) localKeys past model artifact old suffix
      (spendWitness raw.get).path.position.toNat (spendWitness raw.get).oldCommitment.u creator ∧
      Zcash.Validation.Historical.UtxoProvenance.SaplingOpening.Agrees creator (spendWitness raw.get) :=
  spent.ordinary anchor positive laws (fun h => h.localProofs) matrices setup noCollision opening

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
