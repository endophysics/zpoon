module

public import Zcash.Chain.Historical.Monetary.History
public import Zcash.Chain.Historical.Monetary.SproutInventory
public import Zcash.Chain.Historical.Monetary.SproutOpened
import all Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Zcash.Validation.Historical

open Zcash.Primitives.Historical Zcash.Validation.Historical.MixedBlockValidation in
/-- Read back a locally constructed Sprout trace from an installed native
tree result whose compared and retained forms agree exactly. The other
completion phases and their original receipts do not change. -/
theorem finishWithMatchingSprout {mode blake sinsemilla pedersen scope rows result}
    (finished : finishFor mode blake sinsemilla pedersen scope rows none = .ok result)
    {ready : SproutReady scope}
    (trees : selectSprout (some ready) result.completion = .ok result.completion) :
    finishFor mode blake sinsemilla pedersen scope rows (some ready) = .ok result := by
  obtain ⟨notes, parent, next, native, head, scopeEq, receiptEq, planned, built, selected, history,
    first, last, sapling, modern, scripts, v4, _, joinSplit⟩ :=
    finishFor_success_checks mode blake scope rows result finished
  have eq : native = result.completion := Except.ok.inj (by simpa only [selectSprout_none] using selected)
  subst native
  have compared : compareSapling result.completion result.completion.sapling = .ok result.completion := by
    cases result.completion
    simp [compareSapling]
  have owned : (⟨⟨scope, result.checked.combined⟩, rows, result.completion, result.after⟩ : Accepted) = result := by
    cases result with
    | mk checked receipts completion after =>
      cases checked
      cases scopeEq
      cases receiptEq
      rfl
  simp only [finishFor, finishBound, bind, Except.bind, head, sapling, Except.mapError, planned, modern,
    scripts, v4, joinSplit, built, compared, trees, history, first, last, pure, Except.pure, Except.map, owned]

open Zcash.Validation.Historical.MixedBlockValidation in
/-- Under the admitted mixed NU6.3/NU7 formats, an original Sprout site can
only be a V4 site. In particular a locally replaced proof cannot fall back
to a PHGR receipt based on an untrusted revision tag. -/
theorem actionEraSproutGroth16 {p : Branch.Interpreters} {edge : Branch.Edge} {tx row}
    (source : SproutAcceptedSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
      edge.source.receivedAt edge.result)
    (era : ActionEra edge.result.prepared) (checked : CheckedJoinSplit p.blake edge.result tx row) :
    row.input.revision = .groth16 := by
  obtain ⟨view, atView, atRow⟩ := SproutSource.mem_fromOriginal_iff.mp checked.source.1
  have original := source.prepared.commitments.projection
  obtain ⟨_, projectedTx, viewEq, atTx, role⟩ := original.transaction_at_role atView
  have block : edge.result.prepared.block = edge.result.commitments.projection.block := source.prepared.binding.2.1
  have format := (prepareBlock_success_transactions _ _ _ _ source.preparation projectedTx
    (by rw [block]; exact List.mem_of_getElem? atTx)).2.1
  have group : projectedTx.versionGroupId = 0x892f2085 ∨
      projectedTx.versionGroupId = 0x26a7270a ∨ projectedTx.versionGroupId = 0xd884b698 := by
    rcases era with h | h <;> simp only [h, SourceTransactionFormat] at format
    · rcases format.2 with a | b | c
      · exact .inl a.2
      · exact .inr (.inl b.2)
      · exact .inr (.inr c.2)
    · rcases format.2 with b | c
      · exact .inr (.inl b.2)
      · exact .inr (.inr c.2)
  have joined := List.mem_of_getElem? atRow
  have selected : JoinSplitPlan.Description.revision row.site.description = .groth16 := by
    cases view with
    | legacy body =>
      cases role <;> simp [MixedBlockProjection.PlannedTransaction.view] at viewEq
      case preV5 identity fields _ =>
        cases viewEq
        have zero : projectedTx.versionGroupId = 0 := by rw [fields]; rfl
        omega
    | v3 body =>
      obtain ⟨plan, _, wire, _, _, assembled⟩ := original
      have same := congrArg MixedBlockProjection.Projection.view assembled
      change edge.result.commitments.projection.view = plan.view at same
      rw [same] at atView
      have v3Wire : Zcash.Transaction.V3.ViewWireSpec body.cursor body body.next :=
        (wire.transaction_at atView).1
      obtain ⟨_, _, _, _, _, _, _, _, _, groupId, _⟩ := v3Wire.2.2.2
      cases role <;> simp [MixedBlockProjection.PlannedTransaction.view] at viewEq
      case preV5 identity fields _ =>
        cases viewEq
        have v3Group : projectedTx.versionGroupId = 0x03c48270 := by
          rw [fields]
          change body.groupId.toNat = _
          rw [groupId.2.2]
          rfl
        omega
    | v4 body =>
      obtain ⟨item, _, eq⟩ := List.mem_map.mp joined
      rw [← eq]
      rfl
    | v5 | v6 => simp [SproutSource.descriptions] at joined
  obtain ⟨_, ok, txMem⟩ := checked.inventory
  obtain ⟨_, _, _, _, _, _, revision, _⟩ := JoinSplitPlan.proof_bytes_source source.prepared.commitments.projection
    (JoinSplitPlan.check_success ok).1 txMem checked.row
  exact revision.trans selected

/-- The selected holdings replace the public Sprout coordinate. The old
coordinate is not an additional asset or a credit for new issuance. -/
def openedAssetValue (state : State) (inventory : Inventory) (sprout : SproutInventory) : Int :=
  utxoValue state + sprout.value + (inventory.value .sapling : Int) +
    (inventory.value .orchard : Int) + (inventory.value .ironwood : Int) +
    state.deferredValueBalance + state.nsmValueBalance

/-- Transport the exact live holdings, with the signed difference kept
outside the opened assets. NU8 may project the pair to its existing frozen
public balance without creating, spending, or reopening a note. -/
def FrozenSproutBoundary (state : State) (sprout : SproutInventory) (discrepancy : Int) : Prop :=
  state.sprout.valueBalance = sprout.value + discrepancy

theorem FrozenSproutBoundary.ofInventory (state : State) (sprout : SproutInventory) :
    FrozenSproutBoundary state sprout (SproutInventory.discrepancy state sprout) := by
  unfold FrozenSproutBoundary SproutInventory.discrepancy
  omega

theorem FrozenSproutBoundary.assetProjection {state sprout discrepancy}
    (boundary : FrozenSproutBoundary state sprout discrepancy) (inventory : Inventory) :
    openedAssetValue state inventory sprout + discrepancy = assetValue state inventory := by
  unfold FrozenSproutBoundary at boundary
  unfold openedAssetValue assetValue
  omega

theorem FrozenSproutBoundary.transport {before after sprout discrepancy}
    (boundary : FrozenSproutBoundary before sprout discrepancy)
    (stable : after.sprout.valueBalance = before.sprout.valueBalance) :
    FrozenSproutBoundary after sprout discrepancy :=
  stable.trans boundary

/-- A signed discrepancy in any inherited pool is not silently cancelled. -/
def openedLedgerDeficit (state : State) (inventory : Inventory) (sprout : SproutInventory) : Int :=
  trackedLedgerValue state + state.nsmValueBalance - openedAssetValue state inventory sprout

theorem FrozenSproutBoundary.deficitProjection {state sprout discrepancy}
    (boundary : FrozenSproutBoundary state sprout discrepancy) (inventory : Inventory) :
    openedLedgerDeficit state inventory sprout = ledgerDeficit state inventory + discrepancy := by
  have eq := boundary.assetProjection inventory
  unfold openedLedgerDeficit ledgerDeficit
  omega

structure OpenedAgreement (cut : State) (initial : Inventory) (initialSprout : SproutInventory)
    (tip : State) (live : Inventory) (liveSprout : SproutInventory) (skipped : Int) : Prop
    extends PoolAgreement cut initial tip live skipped where
  sprout : liveSprout.value - initialSprout.value = tip.sprout.valueBalance - cut.sprout.valueBalance

theorem OpenedAgreement.boundary {cut initial initialSprout tip live liveSprout skipped discrepancy}
    (agree : OpenedAgreement cut initial initialSprout tip live liveSprout skipped)
    (start : FrozenSproutBoundary cut initialSprout discrepancy) :
    FrozenSproutBoundary tip liveSprout discrepancy := by
  have delta := agree.sprout
  unfold FrozenSproutBoundary at start ⊢
  omega

theorem OpenedAgreement.deficit {cut initial initialSprout tip live liveSprout skipped}
    (agree : OpenedAgreement cut initial initialSprout tip live liveSprout skipped) :
    openedLedgerDeficit tip live liveSprout = openedLedgerDeficit cut initial initialSprout + skipped := by
  have start := FrozenSproutBoundary.ofInventory cut initialSprout
  rw [(agree.boundary start).deficitProjection, start.deficitProjection, agree.toPoolAgreement.deficit]
  omega

/-- The existing frozen-reservoir agreement is the projection when no
Sprout holding was consumed or created throughout the suffix. -/
theorem OpenedAgreement.frozenProjection {cut initial initialSprout tip live liveSprout skipped}
    (agree : OpenedAgreement cut initial initialSprout tip live liveSprout skipped)
    (same : liveSprout = initialSprout) : CutAgreement cut initial tip live skipped := by
  refine ⟨agree.toPoolAgreement, ?_⟩
  have delta := agree.sprout
  rw [same, Int.sub_self] at delta
  omega

/-- The very same installed edge yields the original JoinSplit delta, the
opened delta, and the checked intermediate public accounting stages. -/
theorem Step.openedAgreement {p script native circuit sha512 path}
    {ctx : SproutInventoryContext p script native circuit sha512 path}
    {edge inventory batch before after} (step : Step edge inventory batch)
    (sprout : SproutInventory.EdgeStep ctx edge before after) (valid : inventory.Valid) :
    OpenedAgreement edge.before inventory before edge.after (inventory.advance batch) after
      (skippedOutputValue edge.result.commitments.projection.block) :=
  ⟨step.agreement valid, sprout.value_change⟩

theorem Step.openedConservation {p script native circuit sha512 path}
    {ctx : SproutInventoryContext p script native circuit sha512 path}
    {edge inventory batch before after} (step : Step edge inventory batch)
    (sprout : SproutInventory.EdgeStep ctx edge before after) (valid : inventory.Valid) :
    openedAssetValue edge.after (inventory.advance batch) after +
      skippedOutputValue edge.result.commitments.projection.block + claimLoss edge =
      openedAssetValue edge.before inventory before +
        scheduledIssuance edge.before edge.after + seedCredit edge.before edge.after := by
  have inherited := FrozenSproutBoundary.ofInventory edge.before before
  have agree := step.openedAgreement sprout valid
  have start := inherited.assetProjection inventory
  have finish := (agree.boundary inherited).assetProjection (inventory.advance batch)
  have projected := step.conservation valid
  omega

/-- Actual NU7 admission proves physical row absence. The row inventory
stays *identical*, including zero-value commitments and spent provenance. -/
theorem SproutInventory.EdgeStep.freeze_ofNu7 {p script native circuit sha512 path}
    {ctx : SproutInventoryContext p script native circuit sha512 path} {edge before after}
    (sprout : SproutInventory.EdgeStep ctx edge before after) (installed : Installation edge)
    (member : edge ∈ path.records) (era : edge.result.prepared.era = .nu7)
    {discrepancy} (boundary : FrozenSproutBoundary edge.before before discrepancy) :
    after = before ∧ FrozenSproutBoundary edge.after before discrepancy := by
  have frozen := installed.frozen_ofNu7 era
  exact ⟨sprout.frozen (frozen.noSites ctx.history member),
    boundary.transport (installed.frozenBalance frozen)⟩

/-- Product of two occurrence histories on the very same branch path. The
secure Action domain is still enforced by `History`, not by the standalone
Sprout history, which is independently useful at earlier Groth16 edges. -/
structure OpenedHistory {p script native circuit sha512 tip}
    (ctx : SproutInventoryContext p script native circuit sha512 tip) (base : Path)
    (initial : Inventory) (initialSprout : SproutInventory)
    (cutOpenings : SproutInventory.CutOpenings) (edges : List Edge)
    (live : Inventory) (liveSprout : SproutInventory) : Prop where
  pools : History base initial tip edges live
  sprout : SproutInventory.History ctx base initialSprout cutOpenings tip liveSprout

/-- Even if the path contains active Sprout, the signed difference at the
last live inventory persists unchanged through the reached freeze. -/
theorem OpenedHistory.agreement {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip} {base initial initialSprout cutOpenings edges live liveSprout}
    (history : OpenedHistory ctx base initial initialSprout cutOpenings edges live liveSprout) (valid : initial.Valid) :
    OpenedAgreement base.state initial initialSprout tip.state live liveSprout (skippedValue edges) :=
  ⟨history.pools.agreement valid, history.sprout.value_change⟩

/-- Read the signed boundary for the exact inventory reached by this
witness family. It can be transported at NU8 activation without imposing
other-pool security conditions on the earlier Sprout suffix. -/
theorem SproutInventory.History.frozenBoundary {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip} {base initial cutOpenings live}
    (history : SproutInventory.History ctx base initial cutOpenings tip live) :
    FrozenSproutBoundary tip.state live (SproutInventory.discrepancy base.state initial) := by
  have delta := history.value_change
  unfold FrozenSproutBoundary SproutInventory.discrepancy
  omega

/-- A reached NU7 tail has exactly the inventory at its initial boundary;
this preserves its other metadata as well as value and discrepancy. -/
theorem SproutInventory.History.frozenAtLength {p script native circuit sha512 full}
    {ctx : SproutInventoryContext p script native circuit sha512 full} {base initial cutOpenings tip live}
    (history : SproutInventory.History ctx base initial cutOpenings tip live) {n : Nat}
    (lower : base.records.reverse.length ≤ n) (upper : n ≤ tip.records.reverse.length)
    (frozen : ∀ e ∈ tip.records.reverse.drop n, e.result.prepared.era = .nu7) :
    ∃ common recent, Suffix common recent tip ∧ common.records.reverse.length = n ∧
      SproutInventory.History ctx base initial cutOpenings common live := by
  induction history with
  | cut opening kept scope => exact ⟨_, [], .here, Nat.le_antisymm lower upper, .cut opening kept scope⟩
  | @next parent before after issued source result rest prior kept scope step ih =>
    let e : Edge := ⟨issued, source, parent.state, result⟩
    by_cases earlier : n ≤ parent.records.reverse.length
    · have dropEq : (e :: parent.records).reverse.drop n =
          parent.records.reverse.drop n ++ [e] := by
        rw [List.reverse_cons, List.drop_append_of_le_length earlier]
      have last := frozen e (by rw [dropEq]; simp)
      have same := step.step.frozenNu7 last
      obtain ⟨common, recent, suffix, length, retained⟩ := ih earlier (fun edge mem =>
        frozen edge (by rw [dropEq]; exact List.mem_append_left _ mem))
      exact ⟨common, recent ++ [e], .next suffix, length, same.1.symm ▸ retained⟩
    · have length : (e :: parent.records).reverse.length = n := by
        change n ≤ (e :: parent.records).reverse.length at upper
        simp at upper ⊢
        simp at earlier
        omega
      exact ⟨_, [], .here, length, .next prior kept scope step⟩

/-- Exact whole-pool conservation. The cut may carry a signed Sprout
shortfall or surplus; it cancels in the relative law, not in the assets. -/
theorem OpenedHistory.conservation {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip} {base initial initialSprout cutOpenings edges live liveSprout}
    (history : OpenedHistory ctx base initial initialSprout cutOpenings edges live liveSprout) (valid : initial.Valid) :
    openedAssetValue tip.state live liveSprout + skippedValue edges + permittedLoss edges =
      openedAssetValue base.state initial initialSprout + scheduledIssuance base.state tip.state +
        seedCredit base.state tip.state := by
  have baseValue := (FrozenSproutBoundary.ofInventory base.state initialSprout).assetProjection initial
  have tipValue := history.sprout.frozenBoundary.assetProjection live
  have value := history.pools.conservation valid
  omega

/-- Recover exactly the previous frozen-reservoir law by projecting this
one model. The inherited signed difference is carried, not set to zero. -/
theorem OpenedHistory.frozenProjection {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip}
    {base initial initialSprout cutOpenings edges live liveSprout}
    (history : OpenedHistory ctx base initial initialSprout cutOpenings edges live liveSprout) (valid : initial.Valid)
    (stable : liveSprout = initialSprout) :
    CutAgreement base.state initial tip.state live (skippedValue edges) ∧
      assetValue tip.state live + skippedValue edges + permittedLoss edges =
        assetValue base.state initial + scheduledIssuance base.state tip.state + seedCredit base.state tip.state := by
  have opened := history.conservation valid
  have baseValue := (FrozenSproutBoundary.ofInventory base.state initialSprout).assetProjection initial
  have tipValue := history.sprout.frozenBoundary.assetProjection live
  exact ⟨(history.agreement valid).frozenProjection stable, by omega⟩

theorem openedAssetValue_nonneg {tip : State} (valid : StateInvariant tip)
    (live : Inventory) (sprout : SproutInventory) : 0 ≤ openedAssetValue tip live sprout := by
  have coins := utxoValue_nonneg valid
  have notes := sprout.value_nonneg
  have deferred := valid.deferredMoney.1
  have reserve := valid.nsmMoney.1
  unfold openedAssetValue
  omega

/-- Relative upper bound for the selected holdings, with no claim that the
cut includes every inherited asset. -/
theorem OpenedHistory.noAdditionalInflation {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip}
    {base initial initialSprout cutOpenings edges live liveSprout bound}
    (history : OpenedHistory ctx base initial initialSprout cutOpenings edges live liveSprout) (valid : initial.Valid)
    (initialBound : openedAssetValue base.state initial initialSprout ≤ bound) :
    openedAssetValue tip.state live liveSprout ≤
      bound + scheduledIssuance base.state tip.state + seedCredit base.state tip.state := by
  have h := history.conservation valid
  rw [history.pools.loss_zero, Int.add_zero] at h
  have nonnegative := history.pools.skipped_nonneg
  omega

/-- An absolute upper bound on the selected holdings only. Aggregate backing
does not say that the cut opening families cover the inherited assets. -/
theorem OpenedHistory.selectedAbsoluteBound {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip}
    {primitives base notes witnesses initialSprout cutOpenings edges live liveSprout}
    (cut : CertifiedCut p primitives base notes witnesses)
    (history : OpenedHistory ctx base (Inventory.initial notes) initialSprout cutOpenings edges live liveSprout)
    (backed : 0 ≤ openedLedgerDeficit base.state (Inventory.initial notes) initialSprout) :
    openedAssetValue tip.state live liveSprout ≤
      scheduledTotal (sourceBlockSubsidy base.state.profile.consensus) tip.state.height +
        storedNsmSeedCredit base.state.profile.consensus tip.state.height := by
  have publicBound := cut.publicLedgerBound
  have value := history.noAdditionalInflation cut.openings.valid (Int.le_refl _)
  unfold openedLedgerDeficit at backed
  unfold scheduledIssuance seedCredit at value
  omega

/-- The fixed opening family must account for each original output of the
other shielded pools; every positive, unspent opening from it is present in
the certified cut list. This is a separate trusted historical boundary, not
extraction for the old circuits. -/
def OtherPoolCutCoverage (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (base : Path) (notes : List Note) (witnesses : Occurrence → InitialWitness) : Prop :=
  ∀ (pool : ShieldedPool) position cm, (pool.commitments (occurrences base))[position]? = some cm →
    ∃ n : Note, n.occurrence.pool = pool ∧ n.occurrence.position = position ∧ n.commitment = cm ∧
      CreationAt (occurrences base) n ∧ InitialOpening primitives n (witnesses n.occurrence) ∧
      (0 < n.value → (pool.nullifiers base.state)[(witnesses n.occurrence).key primitives]? = none → n ∈ notes)

/-- Coverage plus exact initial Sprout inventory classification for the
same opening family used by the retained history. -/
structure CompleteOpenedCut (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (base : Path) (notes : List Note) (witnesses : Occurrence → InitialWitness)
    (initialSprout : SproutInventory) (cutOpenings : SproutInventory.CutOpenings) : Prop where
  otherBoundary : CutBoundary primitives base notes witnesses
  otherPools : OtherPoolCutCoverage primitives base notes witnesses
  sprout : SproutInventory.CutBoundary base initialSprout cutOpenings
  sproutComplete : SproutInventory.CutBoundary.Complete base cutOpenings

/-- At each original non-Sprout occurrence the fixed opening family
classifies positive live holdings exactly; tree-only zeroes need not be
present in the monetary list. -/
theorem CompleteOpenedCut.otherLive {primitives base notes witnesses initialSprout cutOpenings}
    (complete : CompleteOpenedCut primitives base notes witnesses initialSprout cutOpenings)
    {pool : ShieldedPool} {position cm} (original : (pool.commitments (occurrences base))[position]? = some cm) :
    ∃ n : Note, n.occurrence.pool = pool ∧ n.occurrence.position = position ∧ n.commitment = cm ∧
      CreationAt (occurrences base) n ∧ InitialOpening primitives n (witnesses n.occurrence) ∧
      (0 < n.value → (n ∈ notes ↔ (pool.nullifiers base.state)[(witnesses n.occurrence).key primitives]? = none)) := by
  obtain ⟨n, samePool, atPosition, sameCommitment, creator, opened, covered⟩ :=
    complete.otherPools pool position cm original
  refine ⟨n, samePool, atPosition, sameCommitment, creator, opened, fun positive => ⟨?_, covered positive⟩⟩
  intro member
  simpa only [samePool] using (complete.otherBoundary.opened n member).2

/-- An accepted Sprout output uses its fixed witness and is in the actual
cut inventory exactly when that opening's nullifier is absent. -/
theorem CompleteOpenedCut.sproutLive {primitives base notes witnesses initialSprout cutOpenings}
    (complete : CompleteOpenedCut primitives base notes witnesses initialSprout cutOpenings)
    {tag : TaggedLeaf} (created : tag.Created base) :
    ∃ opening, cutOpenings tag = some opening ∧
      (⟨tag, opening.note⟩ ∈ initialSprout ↔ base.state.sprout.nullifiers[opening.nullifier]? = none) := by
  obtain ⟨opening, fixed⟩ := complete.sproutComplete tag created
  refine ⟨opening, fixed, ?_⟩
  rw [complete.sprout.live]
  constructor
  · rintro ⟨other, same, _, unspent⟩
    exact Option.some.inj (same.symm.trans fixed) ▸ unspent
  · exact fun unspent => ⟨opening, fixed, rfl, unspent⟩

/-- A coverage-qualified absolute bound: the complete cut certificate is
derived for exactly the family indexed by the history. Coverage reports what
is counted; backing separately bounds the inherited assets. -/
theorem OpenedHistory.absoluteBound {p script native circuit sha512 tip}
    {ctx : SproutInventoryContext p script native circuit sha512 tip}
    {primitives base notes witnesses initialSprout cutOpenings edges live liveSprout}
    (cut : CertifiedCut p primitives base notes witnesses)
    (history : OpenedHistory ctx base (Inventory.initial notes) initialSprout cutOpenings edges live liveSprout)
    (sproutCoverage : SproutInventory.CutBoundary.Complete base cutOpenings)
    (otherCoverage : OtherPoolCutCoverage primitives base notes witnesses)
    (backed : 0 ≤ openedLedgerDeficit base.state (Inventory.initial notes) initialSprout) :
    CompleteOpenedCut primitives base notes witnesses initialSprout cutOpenings ∧
    openedAssetValue tip.state live liveSprout ≤
      scheduledTotal (sourceBlockSubsidy base.state.profile.consensus) tip.state.height +
        storedNsmSeedCredit base.state.profile.consensus tip.state.height :=
  ⟨⟨cut.boundary, otherCoverage, history.sprout.opening.boundary, sproutCoverage⟩,
    history.selectedAbsoluteBound cut backed⟩

end Zcash.Chain.Historical.Monetary
