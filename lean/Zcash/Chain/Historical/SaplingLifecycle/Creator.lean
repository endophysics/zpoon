module

public import Zcash.Chain.Historical.SaplingAuthorityProofs
public import Zcash.Chain.Historical.SaplingLifecycle.OutputOpening

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (Span Cursor)
open Zcash.Chain.Historical
open CheckedHistory (AcceptedOccurrence)
open SaplingHistory (OutputSite)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)

local notation "saplingTree" => Zcash.Primitives.Pedersen.Protocol.tree

/-- The selected Output call, before making assumptions about proof meaning.
The output ordinal indexes the physical Output, proof and call arrays. -/
structure ConcreteOutputAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (time : Nat) (result : Accepted)
    (ordinal index : Nat) (tx : Transaction) (transaction : TxView) (cmu : Hash32)
    (source : Occurrence) (receipt : Receipt) (plan : Plan) (inputs : OutputInputs) (proof : Span) : Prop where
  site : OutputSite raw result.commitments.projection.view ordinal index cmu
  accounting : AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction source receipt plan
  indexed : plan.outputs[index]? = some inputs
  commitment : decodeBase cmu = some inputs.cmu
  proofAt : source.component.outputProofs[index]? = some proof
  nativeRow : (plan.batch source).outputs[index]? = some (outputCall raw inputs proof)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {cmu : Hash32}
  {source : Occurrence} {receipt : Receipt} {plan : Plan} {inputs : OutputInputs} {proof : Span}

/-- The V5/V6 source selector does not invent an Output verifier for V4. -/
theorem FixedSaplingStep.concreteOutput (history : FixedSaplingHistory sha hash saplingTree blocks before)
    (observed : FixedSaplingStep sha hash saplingTree before raw time result)
    (initial : InitialRootAgreement saplingTree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    ∃ source receipt plan inputs proof,
      ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
        source receipt plan inputs proof := by
  obtain ⟨site, source, receipt, plan, inputs, proof, _, accounting, row, cmu, span, call, _⟩ :=
    observed.verifiedOutput history initial atTx indexed selected
  exact ⟨source, receipt, plan, inputs, proof, ⟨site, accounting, row, cmu, span, call⟩⟩

theorem saplingSourceView_unique {cursor : Cursor} {p q : MixedBlockProjection.Projection}
    (first : MixedBlockProjection.Source sha hash cursor p)
    (second : MixedBlockProjection.Source sha hash cursor q) : p.view = q.view := by
  obtain ⟨a, _, wireA, _, _, rfl⟩ := first
  obtain ⟨b, _, wireB, _, _, rfl⟩ := second
  exact (Zcash.Block.Supported.viewWireSpec_unique wireA wireB).1

/-- The selected historical record determines its own accepted step and parent,
independently of the transaction format or any proof meaning. -/
theorem FixedSaplingHistory.outputOwner (history : FixedSaplingHistory sha hash saplingTree blocks before)
    {n : Nat} {block : AcceptedOccurrence} (atBlock : blocks[n]? = some block) :
    ∃ parent time result,
      FixedSaplingHistory sha hash saplingTree (blocks.take n) parent ∧
      FixedSaplingStep sha hash saplingTree parent block.raw time result ∧
      saplingRecord parent block.raw result = block ∧ parent.profile = before.profile := by
  induction history with
  | genesis _ => simp at atBlock
  | @step blocks before raw time result prior observed ih =>
    by_cases earlier : n < blocks.length
    · rw [List.getElem?_append_left earlier] at atBlock
      rw [List.take_append_of_le_length earlier.le]
      obtain ⟨parent, time, result, earlierHistory, seen, owner, profile⟩ := ih atBlock
      exact ⟨parent, time, result, earlierHistory, seen, owner, profile.trans observed.frame.1.symm⟩
    · have last : n = blocks.length := by
        have bound := (List.getElem?_eq_some_iff.mp atBlock).1
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst n
      simp only [List.take_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at atBlock ⊢
      subst block
      exact ⟨before, time, result, prior, observed, rfl, observed.frame.1.symm⟩

/-- Resolve the allocated historical occurrence back to its own accepted
step. The original source fixes the modern transaction row by decoding,
not by a digest, root, or equality of output payloads. -/
theorem FixedSaplingHistory.concreteOutputAt (history : FixedSaplingHistory sha hash saplingTree blocks before)
    (initial : InitialRootAgreement saplingTree before.profile)
    {n : Nat} {block : AcceptedOccurrence} {projection : MixedBlockProjection.Projection}
    (atBlock : blocks[n]? = some block)
    (original : MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection)
    (atTx : block.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    ∃ parent time result source receipt plan inputs proof,
      FixedSaplingHistory sha hash saplingTree (blocks.take n) parent ∧
      FixedSaplingStep sha hash saplingTree parent block.raw time result ∧
      saplingRecord parent block.raw result = block ∧
      ConcreteOutputAt sha hash (blocks.take n) parent block.raw time result ordinal index tx transaction cmu
        source receipt plan inputs proof := by
  obtain ⟨parent, time, result, prior, observed, owner, profile⟩ := history.outputOwner atBlock
  have indexed' := saplingSourceView_unique original observed.observation.source.1.1.commitments.projection ▸ indexed
  have atTx' : result.commitments.projection.block.transactions[ordinal]? = some tx := by
    rw [show result.commitments.projection.block = block.block from congrArg AcceptedOccurrence.block owner]
    exact atTx
  obtain ⟨source, receipt, plan, inputs, proof, out⟩ :=
    observed.concreteOutput prior (profile ▸ initial) atTx' indexed' selected
  exact ⟨parent, time, result, source, receipt, plan, inputs, proof, prior, observed, owner, out⟩

/-- For a fixed plan assignment, select its original Output ordinal. The
receipt premises separately establish proof acceptance and statement admission. -/
theorem ConcreteOutputAt.proofWitness {native alg witnesses}
    (atOutput : ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (ordered : Ordered Coordinates.group Concrete.primitives plan witnesses) :
    inputs.Admitted Coordinates.group ∧ alg.outputProof outputKey inputs.instanceValues (proof.extract raw) ∧
      ∃ w, witnesses.outputs[index]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w := by
  have use := atOutput.accounting.use
  obtain ⟨_, _, _, _, _, _, _, related, _⟩ := use.inputs.outputAt use.original atOutput.indexed
  have admitted : inputs.Admitted Coordinates.group := ⟨related.cv.external, related.ephemeral.external⟩
  obtain ⟨call, row, _, valid⟩ := (use.verifiedProofs adapter sound).output index inputs atOutput.indexed
  have same : call = outputCall raw inputs proof := Option.some.inj (row.symm.trans atOutput.nativeRow)
  subst call
  exact ⟨admitted, valid, ordered.outputs.atLeft atOutput.indexed⟩

/-- Proof extraction for the exact transcript and ordered plan rows, without
extracting a binding key or pairing two returns. -/
def OrderedProofExtraction (g : GroupOps) (p : Primitives) (alg : Algorithms)
    (extraction : Extraction) (t : Transcript) : Prop :=
  VerifiedProofs alg t → ∃ witnesses, extraction.proofs t = some witnesses ∧ Ordered g p t.plan witnesses

/-- Use the extractor's return on the actual transcript. One `Extraction.proofs`
function fixes all such returns; there is no independent choice of a witness
for each conclusion. -/
theorem ConcreteOutputAt.proofOpening {native alg} {extraction : Transcript → Option Witnesses}
    (atOutput : ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (finite : VerifiedProofs alg (transcript source receipt plan) →
      ∃ witnesses, extraction (transcript source receipt plan) = some witnesses ∧
        Ordered Coordinates.group Concrete.primitives plan witnesses) :
    ∃ witnesses, extraction (transcript source receipt plan) = some witnesses ∧
      Ordered Coordinates.group Concrete.primitives plan witnesses ∧
      inputs.Admitted Coordinates.group ∧ alg.outputProof outputKey inputs.instanceValues (proof.extract raw) ∧
      ∃ w, witnesses.outputs[index]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w := by
  obtain ⟨witnesses, returned, ordered⟩ := finite (atOutput.accounting.use.verifiedProofs adapter sound)
  exact ⟨witnesses, returned, ordered, atOutput.proofWitness adapter sound ordered⟩

/-- Statement consequences and the indexed opening from the given assignment. -/
theorem ConcreteOutputAt.orderedWitness {native alg red witnesses}
    (atOutput : ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red)
    (ordered : Ordered Coordinates.group Concrete.primitives plan witnesses) :
    inputs.Admitted Coordinates.group ∧ alg.outputProof outputKey inputs.instanceValues (proof.extract raw) ∧
      ∃ w, witnesses.outputs[index]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w := by
  obtain ⟨_, _, admitted, _⟩ := (atOutput.accounting.use.concreteStatements adapter sound meaning).output
    index inputs atOutput.indexed
  exact ⟨admitted, (atOutput.proofWitness adapter sound ordered).2⟩

/-- Recover the selected proof opening through the existing modern extraction contract. -/
theorem ConcreteOutputAt.extract {native alg red extraction}
    (atOutput : ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red)
    (finite : OrderedProofExtraction Coordinates.group Concrete.primitives alg extraction (transcript source receipt plan)) :
    ∃ witnesses, extraction.proofs (transcript source receipt plan) = some witnesses ∧
      Ordered Coordinates.group Concrete.primitives plan witnesses ∧
      inputs.Admitted Coordinates.group ∧ alg.outputProof outputKey inputs.instanceValues (proof.extract raw) ∧
      ∃ w, witnesses.outputs[index]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w := by
  obtain ⟨ws, returned, ordered⟩ := finite (atOutput.accounting.use.verifiedProofs adapter sound)
  exact ⟨ws, returned, ordered, atOutput.orderedWitness adapter sound meaning ordered⟩

/-- Use the same Spend witness as any other theorem using this assignment,
including hidden balance. Authority refers to the original signature span. -/
theorem ConcreteSpendAt.orderedWitness {spend : Zcash.Pools.Sapling.Spend} {i : SpendInputs}
    {signature : Span} {native alg red witnesses}
    (atSpend : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan i proof signature)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red)
    (ordered : Ordered Coordinates.group Concrete.primitives plan witnesses) :
    i.Admitted Coordinates.group ∧
      RedJubjub.SpendValid Coordinates.group red i.rk plan.message (signature.extract raw) ∧
      ∃ w, witnesses.spends[index]? = some w ∧ SpendMeaning Coordinates.group Concrete.primitives i w ∧
        Concrete.SpendEquations i w ∧ spend.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨_, sig, _, sigAt, admitted, _, auth⟩ :=
    (atSpend.accounting.use.concreteStatements adapter sound meaning).spend index i atSpend.indexed
  have sameSig : sig = signature := Option.some.inj (sigAt.symm.trans atSpend.signatureAt)
  obtain ⟨w, selected, h⟩ := ordered.spends.atLeft atSpend.indexed
  have eqs := Concrete.spendEquations h
  exact ⟨admitted, sameSig ▸ auth, w, selected, h, eqs, atSpend.nullifier.symm.trans eqs.nullifier⟩

/-- The selected Spend can also be taken from the finite extraction used to
supply the balance witness assignment for this very transcript. -/
theorem ConcreteSpendAt.extract {spend : Zcash.Pools.Sapling.Spend} {i : SpendInputs}
    {signature : Span} {native alg red extraction}
    (atSpend : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan i proof signature)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red)
    (finite : FiniteExtraction Coordinates.group Concrete.primitives red alg extraction (transcript source receipt plan)) :
    ∃ witnesses, extraction.proofs (transcript source receipt plan) = some witnesses ∧
      Ordered Coordinates.group Concrete.primitives plan witnesses ∧ i.Admitted Coordinates.group ∧
      RedJubjub.SpendValid Coordinates.group red i.rk plan.message (signature.extract raw) ∧
      ∃ w, witnesses.spends[index]? = some w ∧ SpendMeaning Coordinates.group Concrete.primitives i w ∧
        Concrete.SpendEquations i w ∧ spend.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨witnesses, returned, ordered⟩ := finite.proofs (atSpend.accounting.use.verifiedProofs adapter sound)
  exact ⟨witnesses, returned, ordered, atSpend.orderedWitness adapter sound meaning ordered⟩

end Zcash.Validation.Historical.UtxoProvenance
