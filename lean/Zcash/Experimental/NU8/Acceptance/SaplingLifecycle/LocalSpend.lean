module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
public import Zcash.Experimental.NU8.Acceptance.SaplingInputsCircuit

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Types Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open SaplingInputs (V7Proofs v7CircuitPlan v7CircuitProofBytes V7CircuitTranscript V7BalanceSecurity)
open SaplingCircuit SaplingEquationCircuit
open SaplingAuthorization (Ordered)

/-- The selected witness is the projection at the Spend's exact raw
assignment index, including in the installed net of the whole bundle. -/
structure CircuitSpend {m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    {artifact} (returns : V7CircuitTranscript → Option Assignments) (assignment : Assignments)
    (raw : R1CS.Assignment) : Prop where
  returned : returns accepted.bundle.circuitTranscript = some assignment
  satisfied : SatisfiedRows artifact (v7CircuitPlan b rep) assignment
  ordered : Ordered Coordinates.group Concrete.primitives (v7CircuitPlan b rep) (projectAssignment assignment)
  atRaw : assignment.spends[j]? = some raw
  atWitness : (projectAssignment assignment).spends[j]? = some (spendWitness raw.get)
  atInput : SatisfiesInput (artifact .spend) (rep.spend x) raw
  meaning : SpendMeaning Coordinates.group Concrete.primitives (rep.spend x) (spendWitness raw.get)
  equations : Concrete.SpendEquations (rep.spend x) (spendWitness raw.get)
  nullifier : effect.nullifier = (Concrete.derive (spendWitness raw.get)).nullifier

variable {m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
  {artifact localKeys returns assignment raw}
  {accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a}

theorem AcceptedSpend.circuitSpend
    (used : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    (checked : V7Proofs localKeys b rep) (matrices : checkSystems artifact = true)
    (setup : (selection localKeys artifact).Setup)
    (extract : SaplingCircuit.ProofExtraction (selection localKeys artifact) returns used.bundle.circuitTranscript
      (v7CircuitPlan b rep) (v7CircuitProofBytes b)) :
    ∃ assignment raw, CircuitSpend used (artifact := artifact) returns assignment raw := by
  obtain ⟨assignment, returned, sat, ordered⟩ :=
    checked.circuitOrdered used.bundle.saplingSource matrices setup extract
  have atInput : (v7CircuitPlan b rep).spends[j]? = some (rep.spend x) := by
    simp [v7CircuitPlan, List.getElem?_map, used.verifier.plan]
  obtain ⟨raw, atRaw, sx⟩ := sat.spends.atLeft atInput
  have projected : (projectAssignment assignment).spends[j]? = some (spendWitness raw.get) := by
    simp [projectAssignment, List.getElem?_map, atRaw]
  obtain ⟨w, atW, meaning⟩ := ordered.spends.atLeft atInput
  rw [Option.some.inj (atW.symm.trans projected)] at meaning
  have equations := Concrete.spendEquations meaning
  exact ⟨assignment, raw, returned, sat, ordered, atRaw, projected, sx, meaning, equations,
    used.verifier.input.nullifier.symm.trans equations.nullifier⟩

/-- Reopen the creator coordinate at the chosen eligible registration, not
at the tip or at any sibling with an equal root. -/
theorem CircuitSpend.physicalOrigin {old suffix}
    (spent : CircuitSpend accepted (artifact := artifact) returns assignment raw)
    (anchor : AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix)
    (positive : (spendWitness raw.get).value ≠ 0) :
    let w := spendWitness raw.get
    PhysicalOutput m past old suffix w.path.position.toNat w.oldCommitment.u ∨ PathDiscrepancy old suffix w :=
  (accepted.parent.anchorCut anchor).physicalOriginOrDiscrepancy accepted.parent accepted.anchor spent.meaning positive

/-- Membership alone is waived at value zero. No creator or allocated tree
position is claimed, and the same nullifier is still checked and installed. -/
theorem CircuitSpend.zero
    (spent : CircuitSpend accepted (artifact := artifact) returns assignment raw)
    (value : (spendWitness raw.get).value = 0)
    (signed : Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature) :
    let w := spendWitness raw.get
    w.value = 0 ∧ Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature ∧
    Concrete.SpendEquations (rep.spend x) w ∧
    (Concrete.derive w).nullifier ∉ keys (Branch.occurrences past) recent ++
      (ShieldedState.Inventory.keys .sapling work.effects.rows).take (spendOffset work.effects.rows i j) ∧
    child.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier ∧
    AccountingAt q.before child c work.effects.rows i row v b.source.owner.balance :=
  ⟨value, signed, spent.equations, (accepted.state.current spent.nullifier).1,
    (accepted.state.current spent.nullifier).2, accepted.state.accounted⟩

/-- The exact global insertion position is independent of which eligible
anchor the client selected; the parent inventory supplies non-reuse. -/
theorem CircuitSpend.installedIndex
    (spent : CircuitSpend accepted (artifact := artifact) returns assignment raw) :
    let next := SuffixOccurrence.ofTransition q c work replies child
    (keys (Branch.occurrences past) (next :: recent))[
      (keys (Branch.occurrences past) recent).length + spendOffset work.effects.rows i j]? =
        some (Concrete.derive (spendWitness raw.get)).nullifier := by
  intro next
  rw [keys_cons, ← spent.nullifier]
  exact accepted.state.insert.global

/-- A prior consumption of the same creator at the same position with the
same nullifier key preimage would violate the actual insertion's freshness. -/
theorem CircuitSpend.noPriorConsumption {other : SpendWitness} {creator : OutputWitness} {n pos : Nat}
    (spent : CircuitSpend accepted (artifact := artifact) returns assignment raw)
    (prior : (keys (Branch.occurrences past) recent)[n]? = some (Concrete.derive other).nullifier)
    (currentOpens : SaplingOpening.Agrees creator (spendWitness raw.get))
    (priorOpens : SaplingOpening.Agrees creator other)
    (currentPosition : (spendWitness raw.get).path.position.toNat = pos)
    (priorPosition : other.path.position.toNat = pos)
    (key : SaplingNullifier.KeyConsistent (spendWitness raw.get) other) : False := by
  have same := SaplingNullifier.repeatPreimage
    (SaplingNullifier.sameNotePreimage currentOpens priorOpens currentPosition priorPosition key)
  exact (accepted.state.current spent.nullifier).1
    (List.mem_append_left _ (same.symm ▸ List.mem_of_getElem? prior))

/-- The original public delta is the net of the same bundle assignment
that supplied the Spend at this exact transaction position. -/
theorem CircuitSpend.installedBalance {r : BalanceReturns V7CircuitTranscript}
    (spent : CircuitSpend accepted (artifact := artifact) r.assignments assignment raw)
    (binding : V7BalanceSecurity accepted.bundle.circuitTranscript r)
    (signed : Zcash.Primitives.RedJubjub.ProtocolValid .binding
      (v7CircuitPlan b rep).bindingKey b.binding.message.val b.binding.signature) :
    Fees.delta v.envelope 2 = (projectAssignment assignment).net ∧
    child.sapling.valueBalance = q.before.sapling.valueBalance -
      (((work.effects.rows.take i).map (·.balance .sapling)).sum + (projectAssignment assignment).net +
        ((work.effects.rows.drop (i+1)).map (·.balance .sapling)).sum) := by
  obtain ⟨balance, range⟩ := RedJubjub.modern_balance accepted.bundle.source accepted.bundle.owner
  have net := balance.symm.trans (binding.net spent.returned spent.ordered signed accepted.bundle.bounds range)
  exact ⟨net, (accepted.state.accounted.delta.trans net) ▸ accepted.state.accounted.installed⟩

/-- Keep the physical economic row, the source resolver link and all checked
pool steps in addition to the signed net of the selected wire assignment. -/
theorem CircuitSpend.installedNet {r : BalanceReturns V7CircuitTranscript} {build auth trees mmr}
    (spent : CircuitSpend accepted (artifact := artifact) r.assignments assignment raw)
    (step : Transition (ProtocolPedersen.meaning m) q child build c work replies auth trees mmr)
    (binding : V7BalanceSecurity accepted.bundle.circuitTranscript r)
    (signed : Zcash.Primitives.RedJubjub.ProtocolValid .binding
      (v7CircuitPlan b rep).bindingKey b.binding.message.val b.binding.signature) :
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
          (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas)).sapling := by
  obtain ⟨economic, atRow, same, flows, sapling, physical, steps, installed⟩ :=
    SaplingInputs.v7InstalledNet step accepted.bundle (spent.installedBalance binding signed).1
  obtain ⟨acct, position, _, _, release, deposit, _⟩ := accepted.state.accounted.indexed
  have eq := Option.some.inj (position.symm.trans atRow)
  subst acct
  exact ⟨economic, atRow, same, flows, sapling, physical, release, deposit, steps, installed⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
