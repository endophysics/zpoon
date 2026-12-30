module

public import Zcash.Chain.Historical.SaplingLocalOccurrence
public import Zcash.Chain.Historical.SaplingLifecycle.Opening

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Pools.Sapling.NoteTree (Node)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Chain.Historical SaplingHistory
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical.PoolEffects
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement TreeRepresents)
open UtxoProvenance SaplingCircuit
open SaplingAuthorization (Ordered Witnesses)

/-- One actual raw assignment inventory is also the inventory whose projected
witnesses supply every value, nullifier, path, and opening below. -/
structure OpenedBundle {keys : Keys} (accepted : LocalAccepted keys) (raw : ByteArray) (ordinal : Nat)
    (tx : Transaction) (site : LocalSite keys) {artifact} (c : Correspondence artifact)
    (r : BalanceReturns LocalTranscript) (a : Assignments) : Prop where
  selected : AcceptedSite accepted raw ordinal tx site
  returned : r.assignments site.transcript = some a
  satisfied : SatisfiedRows artifact site.plan a
  ordered : Ordered Coordinates.group Concrete.primitives site.plan (c.project a)
  balance : tx.saplingBalance = (c.project a).net

/-- Common algebraic consumer. The selected specialization supplies the
checked rows directly from the individual deterministic proof equations. -/
theorem AcceptedSite.openCircuit {keys} {accepted : LocalAccepted keys} {raw ordinal tx site}
    (selected : AcceptedSite accepted raw ordinal tx site) {system : ProofSystem} {sel : Selection system}
    (c : Correspondence sel.artifact) (setup : sel.Setup) {r : BalanceReturns LocalTranscript}
    (events : site.BalanceSecurity c r)
    (extract : ProofExtraction sel r.assignments site.transcript site.plan site.proofBytes)
    (rows : CheckedRows sel site.plan site.proofBytes) :
    ∃ a, OpenedBundle accepted raw ordinal tx site c r a := by
  obtain ⟨a, returned, sat, ordered, net⟩ := site.balance_of_extraction selected.original c setup events extract rows
  exact ⟨a, selected, returned, sat, ordered, selected.balance.trans net⟩

variable {sha hash before raw time keys} {accepted : LocalAccepted keys}
  {blocks : List AcceptedOccurrence} {ordinal index : Nat} {tx : Transaction} {site : LocalSite keys}
  {artifact} {c : Correspondence artifact} {r : BalanceReturns LocalTranscript} {a : Assignments}

/-- Transaction-level flow has the signed contribution of the very same
ordered witnesses, even for an output-only coinbase. -/
theorem OpenedBundle.contribution (opening : OpenedBundle accepted raw ordinal tx site c r a) :
    (sourceContributions tx site.job.previousOutputs).sapling.delta = -(c.project a).net := by
  rw [sourceContributions_sound.sapling, Flow.ofBalance_delta, opening.balance]

/-- This particular bundle's extracted net appears between its actual
transaction prefix and suffix in the installed block delta. Only the
original prepared fold and installed transition are needed. -/
theorem OpenedBundle.installedBalance_of_transition (opening : OpenedBundle accepted raw ordinal tx site c r a)
    (binding : PreparationBinding before accepted.result.commitments.projection.block accepted.result.prepared)
    (fold : SourcePreparedFold before accepted.result.commitments.projection.block accepted.result.prepared)
    (transition : SourceCompletionRules accepted.result.prepared accepted.result.completion accepted.result.after) :
    let txs := accepted.result.commitments.projection.block.transactions
    accepted.result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - (c.project a).net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  intro txs
  have atTx := opening.selected.atTx
  change txs[ordinal]? = some tx at atTx
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atTx
  have split : txs.take ordinal ++ (tx :: txs.drop (ordinal + 1)) = txs := by
    rw [← eq, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := transition
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, balance, _⟩ := effects
  rw [balance, binding.1, prepared_sapling_delta fold]
  change _ + -((txs.map Transaction.saplingBalance).sum) = _
  have sum := congrArg (fun ys : List Transaction => (ys.map Transaction.saplingBalance).sum) split
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, opening.balance] at sum
  omega

theorem OpenedBundle.installedBalance (opening : OpenedBundle accepted raw ordinal tx site c r a)
    {p} (step : LocalStep sha hash p before raw time accepted) (prior : StateInvariant before) :
    let txs := accepted.result.commitments.projection.block.transactions
    accepted.result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - (c.project a).net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum :=
  opening.installedBalance_of_transition step.source.preparation.binding (step.fold prior) step.source.transition

/-- Exact Spend effect, including the private wire assignment used by the
opened bundle, and the public proof, signature and installed nullifier. -/
structure SpendLifecycle (before : State) (blocks : List AcceptedOccurrence)
    (result : MixedBlockValidation.Accepted) (raw : ByteArray) (ordinal index : Nat) (tx : Transaction)
    (site : LocalSite keys) (spend : Spend) {artifact} (c : Correspondence artifact) (a : Assignments)
    (i : SpendInputs) (x : R1CS.Assignment) : Prop where
  physical : SpendSite raw result.commitments.projection.view ordinal index spend
  atInput : site.plan.spends[index]? = some i
  atAssignment : a.spends[index]? = some x
  satisfied : SatisfiesInput (artifact .spend) i x
  atWitness : (c.project a).spends[index]? = some (c.spendWitness x.get)
  meaning : SpendMeaning Coordinates.group Concrete.primitives i (c.spendWitness x.get)
  checked : ∃ bytes, site.proofBytes.spends index = some bytes ∧ Groth16.SaplingProofEquation (keys.get .spend) i bytes
  signed : ∃ signature, site.SpendSigned index i signature
  equations : Concrete.SpendEquations i (c.spendWitness x.get)
  nullifier : spend.nullifier = (Concrete.derive (c.spendWitness x.get)).nullifier
  anchor : decodeBase spend.anchor = some i.anchor
  knownParent : before.sapling.anchors[spend.anchor]? = some spend.anchor
  freshParent : before.sapling.nullifiers[spend.nullifier]? = none
  insertion : ∃ cut : HashSet,
    ShieldedInventory.Exact cut (SaplingHistory.nullifiers blocks ++
      ((result.commitments.projection.block.transactions.take ordinal).flatMap fun t => t.saplingSpends.map Spend.nullifier) ++
      (tx.saplingSpends.take index).map Spend.nullifier) ∧
    cut[spend.nullifier]? = none ∧ result.after.sapling.nullifiers[spend.nullifier]? = some spend.nullifier

/-- This witness is not selected independently from the projected net. The
private assignment slot, the Spend statement, and insertion all share the
original block, transaction and Spend indices. -/
theorem OpenedBundle.spend (opening : OpenedBundle accepted raw ordinal tx site c r a)
    {p} (history : LocalHistory sha hash p keys blocks before) (step : LocalStep sha hash p before raw time accepted)
    {spend : Spend} (atSpend : tx.saplingSpends[index]? = some spend) :
    ∃ i x, SpendLifecycle before blocks accepted.result raw ordinal index tx site spend c a i x := by
  have atTx := opening.selected.atTx
  obtain ⟨i, atInput, anchor, nullifier, _⟩ := opening.selected.spendAt step atSpend
  obtain ⟨x, atX, sx⟩ := opening.satisfied.spends.atLeft atInput
  have atWitness : (c.project a).spends[index]? = some (c.spendWitness x.get) := by
    simp [Correspondence.project, List.getElem?_map, atX]
  obtain ⟨_, found, meaning⟩ := opening.ordered.spends.atLeft atInput
  rw [Option.some.inj (found.symm.trans atWitness)] at meaning
  have eqs := Concrete.spendEquations meaning
  have entries := transitionEntries step.source.preparation.admission (step.fold history.invariant) step.source.transition
  have map := history.mapInventory
  have insertion := map.nullifierCut entries.1 atTx atSpend
  have known := entries.2 tx (List.mem_of_getElem? atTx) spend (List.mem_of_getElem? atSpend)
  have knownParent : before.sapling.anchors[spend.anchor]? = some spend.anchor := by
    cases found : before.sapling.anchors[spend.anchor]? with
    | none => simp [SourceKnownSaplingAnchor, found] at known
    | some value => simp [((map.anchors _ _).mp found).1]
  have freshParent : before.sapling.nullifiers[spend.nullifier]? = none := by
    apply (map.nullifiers.absent_iff _).mpr
    intro member
    obtain ⟨cut, exactCut, fresh, _⟩ := insertion
    have present := (exactCut.contains_iff spend.nullifier).mpr (by simp [member])
    rw [fresh] at present
    contradiction
  exact ⟨i, x, spendReadback step.source.preparation.commitments.projection atTx atSpend, atInput, atX, sx,
    atWitness, meaning, site.spendEquation atInput, site.spendSigned atInput, eqs,
    nullifier.symm.trans eqs.nullifier, anchor, knownParent, freshParent, insertion⟩

/-- Resolve an installed anchor from the actual parent's map. Equal roots
can have more than one eligible registration; this does not assert uniqueness. -/
theorem SpendLifecycle.someAnchor {spend : Spend} {i x}
    (used : SpendLifecycle before blocks accepted.result raw ordinal index tx site spend c a i x)
    {p} (history : LocalHistory sha hash p keys blocks before)
    (initial : InitialRootAgreement p before.profile) :
    ∃ (n : Nat) (cut : State), (anchorValues before.profile blocks)[n]? = some spend.anchor ∧
      LocalHistory sha hash p keys (blocks.take n) cut ∧ cut.profile = before.profile ∧
      cut.height = n ∧ cut.sapling.current.root = spend.anchor ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
      SaplingTreeAt p (blocks.take n) cut := by
  obtain ⟨_, member⟩ := (history.mapInventory.anchors _ _).mp used.knownParent
  obtain ⟨n, registered⟩ := List.getElem?_of_mem member
  obtain ⟨cut, facts⟩ := history.recordedTree initial registered
  exact ⟨n, cut, registered, facts⟩

/-- No creator is claimed for a zero-value path exception. An ordinary path
uses the chosen registered anchor cut in this exact branch. -/
theorem SpendLifecycle.originOrCollision {spend : Spend} {i x}
    (used : SpendLifecycle before blocks accepted.result raw ordinal index tx site spend c a i x)
    (history : LocalHistory sha hash tree keys blocks before)
    (initial : InitialRootAgreement tree before.profile) {n : Nat}
    (registered : (anchorValues before.profile blocks)[n]? = some spend.anchor)
    (positive : (c.spendWitness x.get).value ≠ 0) :
    SaplingByteOrigin sha hash (blocks.take n) (c.spendWitness x.get).path.position.toNat
        (c.spendWitness x.get).oldCommitment.u ∨ SaplingPathCollision (blocks.take n) (c.spendWitness x.get) := by
  obtain ⟨cut, h, _, _, root, _, atTree⟩ := history.recordedTree initial registered
  exact saplingOriginOrCollision atTree (root.symm ▸ used.anchor) (fun atBlock => h.originalAt atBlock)
    used.meaning positive

/-- Original Output opening at its installed leaf position. This result can
also be used on output-only bundles; no Spend witness is required. -/
theorem OpenedBundle.output (opening : OpenedBundle accepted raw ordinal tx site c r a)
    {p} (history : LocalHistory sha hash p keys blocks before) (step : LocalStep sha hash p before raw time accepted)
    (initial : InitialRootAgreement p before.profile) {cmu : Hash32}
    (atOutput : tx.saplingCommitments[index]? = some cmu) :
    ∃ (i : OutputInputs) (x : R1CS.Assignment) (leaves : List Node),
      OutputSite raw accepted.result.commitments.projection.view ordinal index cmu ∧
      site.plan.outputs[index]? = some i ∧ a.outputs[index]? = some x ∧ SatisfiesInput (artifact .output) i x ∧
      (c.project a).outputs[index]? = some (c.outputWitness x.get) ∧
      OutputMeaning Coordinates.group Concrete.primitives i (c.outputWitness x.get) ∧
      (∃ bytes, site.proofBytes.outputs index = some bytes ∧ Groth16.SaplingProofEquation (keys.get .output) i bytes) ∧
      decodeBase cmu = some i.cmu ∧
      leaves.map encodeBase = commitments (blocks ++ [saplingRecord before raw accepted.result]) ∧
      TreeRepresents p leaves accepted.result.after.sapling.current ∧
      leaves[saplingPosition blocks accepted.result.commitments.projection.block ordinal index]? = some i.cmu := by
  have atTx := opening.selected.atTx
  obtain ⟨i, atInput, canonical, _⟩ := opening.selected.outputAt step atOutput
  obtain ⟨x, atX, sx⟩ := opening.satisfied.outputs.atLeft atInput
  have atWitness : (c.project a).outputs[index]? = some (c.outputWitness x.get) := by
    simp [Correspondence.project, List.getElem?_map, atX]
  obtain ⟨_, found, meaning⟩ := opening.ordered.outputs.atLeft atInput
  rw [Option.some.inj (found.symm.trans atWitness)] at meaning
  have next := history.step step
  obtain ⟨leaves, encoded, represented⟩ := next.treeAt (step.coordinates.1 ▸ initial)
  have pos := commitment_at_next (blocks := blocks) (next := saplingRecord before raw accepted.result) atTx atOutput
  change _[saplingPosition blocks accepted.result.commitments.projection.block ordinal index]? = some cmu at pos
  rw [← encoded, List.getElem?_map] at pos
  cases foundNode : leaves[saplingPosition blocks accepted.result.commitments.projection.block ordinal index]? with
  | none => simp [foundNode] at pos
  | some node =>
    have enc : encodeBase node = cmu := by simpa [foundNode] using pos
    have same := Option.some.inj ((enc ▸ decodeBase_encodeBase node).symm.trans canonical)
    exact ⟨i, x, leaves, outputReadback step.source.preparation.commitments.projection atTx atOutput,
      atInput, atX, sx, atWitness, meaning, site.outputEquation atInput, canonical, encoded, represented,
      congrArg some same ▸ foundNode⟩

/-- Compare the original creator opening and the spender at an already
resolved path origin. The Output witness is from the creator's one ordered
return; the caller cannot supply a different opening having the same `cmu`. -/
theorem OpenedBundle.creatorOpeningOrFailure {p} {creator : SaplingOutputCoordinate}
    {inputs : SpendInputs} {spender : SpendWitness}
    (opening : OpenedBundle accepted raw creator.ordinal creator.tx site c r a)
    (history : LocalHistory sha hash p keys blocks before) (step : LocalStep sha hash p before raw time accepted)
    (initial : InitialRootAgreement p before.profile)
    {cut : List AcceptedOccurrence}
    (origin : SaplingOutputAt sha hash cut spender.path.position.toNat spender.oldCommitment.u creator)
    (owner : saplingRecord before raw accepted.result = creator.block)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs spender) :
    accepted.result.commitments.projection.block = creator.block.block ∧
    ∃ (o : OutputInputs) (x : R1CS.Assignment),
      site.plan.outputs[creator.index]? = some o ∧ a.outputs[creator.index]? = some x ∧
      (c.project a).outputs[creator.index]? = some (c.outputWitness x.get) ∧
      (SaplingOpening.Agrees (c.outputWitness x.get) spender ∨
        SaplingOpening.ExtractionAmbiguity (c.outputWitness x.get) spender ∨
        SaplingOpening.BindingFailure (c.outputWitness x.get) spender) := by
  obtain ⟨o, x, _, _, atInput, atX, _, witness, outputMeaning, _, decoded, _⟩ :=
    opening.output history step initial origin.atOutput
  exact ⟨congrArg AcceptedOccurrence.block owner, o, x, atInput, atX, witness,
    SaplingOpening.openingOrFailure outputMeaning meaning decoded origin.encoded⟩

end Zcash.Validation.Historical.SaplingGroth16
