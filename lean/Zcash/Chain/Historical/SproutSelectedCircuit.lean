module

public import Zcash.Chain.Historical.SproutGroth16Installed
public import Zcash.Chain.Historical.Monetary.SproutInventory
public import Zcash.Chain.Historical.SproutLifecycle.AssignmentLocal
public import Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation JoinSplitPlan
open Zcash.Pools.Sprout.Circuit Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Chain.Historical.Monetary (SproutInventory)

/-- Read packing from the very plan in which this proof row occurred. -/
theorem SproutProofAt.packed {blake path i j} (call : SproutProofAt blake path i j) :
    call.row.input.packed = pack call.row.input.revision call.row.input.inputs.packingBytes := by
  obtain ⟨_, ok, selected⟩ := call.checked.inventory
  obtain ⟨ports, packed⟩ := plannedPacking (JoinSplitPlan.check_success ok).1 selected call.checked.row
  rw [packed, ports]

variable {p : Interpreters} {script : ScriptLocal.Profile} {path : Path} {i j : Nat}

/-- These are consequences of the structural and certificate checkers and
one explicitly scoped security premise. This also supplies the two fields
needed by the historical publisher, without rerunning the proof or setup. -/
theorem SproutProofAt.certifiedMeaning {blake} (call : SproutProofAt blake path i j)
    (c : CertifiedCircuit) (knowledge : call.row.Knowledge c.key c.artifact) :
    call.row.LocalExtracts (selectedCircuit c.artifact) ∧
      call.row.CircuitCorrespondence (selectedCircuit c.artifact) :=
  ⟨c.extract call.packed knowledge, ProofCall.selectedCorrespondence c.recognized call.packed⟩

/-- Reuse the installed equation and transaction-level signature at this
exact coordinate. The proof interval, matrix assignment, checked adapter
and recovered witness are kept together. No native proof receipt is needed. -/
theorem SproutProofAt.assignCertified {native deployment}
    (call : SproutProofAt p.blake path i j) (history : SproutHistory p script path)
    (c : CertifiedCircuit) (installed : LocalSproutGroth16 p call.edge)
    (hash : p.blake = Blake2b256.hash) (revision : call.row.input.revision = .groth16)
    (signed : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (knowledge : call.row.Knowledge c.key c.artifact) :
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw ∧
      Groth16.SproutProofEquation c.key (primary call.row.input.inputs).tail
        (call.row.proofSpan.extract call.edge.source.raw) ∧
      ∃ selected : SproutAssignment native (selectedCircuit c.artifact) Ed25519.concreteSha512 p.blake path i j,
        selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era := by
  have accepted := installed.checkedLocal (by simpa only [hash] using call.checked) revision
  have original := call.originalGroth16 history accepted
  obtain ⟨extract, correspondence⟩ := call.certifiedMeaning c knowledge
  exact ⟨original, original.selectedEquation c.key,
    call.assignFromLocalGroth16 accepted signed extract correspondence⟩

/-- Make one choice per opened occurrence, not per input, output or proof
consequence. The inherited prefix may contain PHGR proofs and needs no new
extractor. All arguments refer to the installed edge and its original row. -/
noncomputable def SproutInventoryContext.fromCertificates {native deployment}
    (start : Nat) (history : SproutHistory p script path) (c : CertifiedCircuit)
    (hash : p.blake = Blake2b256.hash)
    (reached : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt p.blake path i j,
      LocalSproutGroth16 p call.edge ∧ call.row.input.revision = .groth16 ∧
      LocalJoinSplitAuthorization deployment p.blake call.edge.result ∧
      call.row.Knowledge c.key c.artifact) :
    SproutInventoryContext p script native (selectedCircuit c.artifact) Ed25519.concreteSha512 path :=
  .ofMeaning start history
    (fun call selected => selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era)
    fun scope call => by
      obtain ⟨installed, revision, signed, knowledge⟩ := reached scope call
      exact (call.assignCertified (native := native) history c installed hash revision signed knowledge).2.2

/-- The selected assignment uses the exact deployment adapter at its source
edge, even when multiple adapters share the same validity predicate. -/
theorem SproutInventoryContext.fromCertificates_selection_adapter {native deployment}
    (start : Nat) (history : SproutHistory p script path) (c : CertifiedCircuit)
    (hash : p.blake = Blake2b256.hash)
    (reached : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt p.blake path i j,
      LocalSproutGroth16 p call.edge ∧ call.row.input.revision = .groth16 ∧
      LocalJoinSplitAuthorization deployment p.blake call.edge.result ∧
      call.row.Knowledge c.key c.artifact)
    {edge : Edge} {site : SproutSource.Occurrence} :
    let ctx := fromCertificates (native := native) start history c hash reached
    ∀ (issued : ctx.EdgeAt i edge) (row : edge.sproutSites[j]? = some site),
      (ctx.selection issued row).adapter = deployment.adapter edge.result.prepared.era := by
  intro ctx issued row
  let call := Classical.choice (history.proofAt (⟨edge, site, issued.indexed, row⟩ : SproutOriginalAt path i j))
  have picked : (ctx.selection issued row).call = call ∧
      (ctx.selection issued row).adapter = deployment.adapter call.edge.result.prepared.era := by
    dsimp only [ctx, selection, fromCertificates, ofMeaning]
    obtain ⟨installed, revision, signed, knowledge⟩ := reached issued.inScope call
    exact Classical.choose_spec (call.assignCertified (native := native)
      history c installed hash revision signed knowledge).2.2
  rw [picked.2, ← picked.1, ctx.selection_edge issued row]

/-- Inspect an already selected assignment. In particular restriction or
extension does not choose a new witness to explain a spent holding. -/
theorem SproutAssignment.certifiedReadback {native sha512 blake} {artifact : Artifact.Validated}
    (entry : SproutAssignment native (selectedCircuit artifact) sha512 blake path i j) :
    let a : Assignment := entry.assignment
    Satisfied artifact.system a ∧ a.publicInputs = primary entry.call.row.input.inputs ∧
      JoinSplit.project a = entry.witness ∧
      entry.witness.hiddenDelta = publicDelta entry.call.row.input.inputs := by
  obtain ⟨revision, _, _, ports, sat⟩ := entry.satisfies
  rw [entry.call.packed, revision] at ports
  exact ⟨sat, ports, Option.some.inj entry.projects, entry.holds.balance.hiddenDelta⟩

/-- The selected creator's two notes, never the projected output of a
second extraction for the same proof. Disappearance requires a concrete
reached spend at this origin and with exactly this note. -/
theorem certifiedHolding {native sha512} {artifact : Artifact.Validated}
    {ctx : SproutInventoryContext p script native (selectedCircuit artifact) sha512 path}
    {base initial openings live producer site}
    (history : SproutInventory.History ctx base initial openings path live)
    (afterCut : base.records.reverse.length ≤ i) (atProducer : ctx.EdgeAt i producer)
    (atRow : producer.sproutSites[j]? = some site) (slot : Slot) :
    let a : Assignment := (ctx.selection atProducer atRow).assignment
    let held := SproutInventory.output producer site j (JoinSplit.project a) slot
    held ∈ live ∨ SproutInventory.SpentBeforeBlock ctx path.records.reverse.length held := by
  have bound := (List.getElem?_eq_some_iff.mp atProducer.indexed).1
  have same := (ctx.selection atProducer atRow).certifiedReadback.2.2.1
  dsimp only
  rw [same]
  exact history.creator_kept_or_spent afterCut bound atProducer atRow slot

end Zcash.Chain.Historical.Branch
