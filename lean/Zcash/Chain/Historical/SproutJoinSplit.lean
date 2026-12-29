module

public import Zcash.Chain.Historical.SproutProofs
public import Zcash.Validation.Historical.JoinSplitMeaning
public import Zcash.Validation.Historical.JoinSplitPlan.ReceiptProofs
public import Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout
open Zcash.Pools.Sprout.Statement
open SproutConstruction (InputEligible PlanSource Result TraceRow TreeExtension TreeInterprets)

/-- The selected original row uses these monetary and state effects, before
any cryptographic interpretation, and identifies its particular trace row
rather than merely naming an equal anchor hash. -/
structure JoinSplitEffects (before : State) (accepted : Accepted)
    (site : SproutSource.Occurrence) : Prop where
  transaction : ∃ tx, accepted.prepared.block.transactions[site.txIndex]? = some tx ∧
    tx.joinSplits[site.joinSplitIndex]? = some site.description.fields ∧
    SourceJoinSplitMoney before.profile.consensus site.description.fields ∧
    ((accepted.prepared.era = .canopy ∨ accepted.prepared.era.hasOrchard) →
      site.description.fields.vpubOld = 0)
  fold : SproutFoldEffects before accepted
  trace : ∃ (built : Result) (row : TraceRow) (index : Nat),
    PlanSource accepted.checked.scope built ∧ accepted.after.sprout.current = built.current ∧
    accepted.completion.trace = built.trace ∧ built.rows[index]? = some row ∧ row.source = site ∧
    InputEligible before.sprout (built.rows.take index) row ∧
    TreeExtension row.input site.leaves row.output

private theorem forTransaction_order (tx index : Nat) (splits : List JoinSplit) :
    semanticAllJoinSplits.forTransaction tx index splits =
      (splits.zipIdx index).map (fun (item, i) => (tx, i, item)) := by
  induction splits generalizing index with
  | nil => rfl
  | cons first rest ih => simp [semanticAllJoinSplits.forTransaction, List.zipIdx_cons, ih]

private theorem allJoinSplits_order (start : Nat) (txs : List Transaction) :
    semanticAllJoinSplits.go start txs = (txs.zipIdx start).flatMap (fun (tx, i) =>
      (tx.joinSplits.zipIdx).map (fun (item, j) => (i, j, item))) := by
  induction txs generalizing start with
  | nil => rfl
  | cons tx rest ih => simp [semanticAllJoinSplits.go, List.zipIdx_cons, forTransaction_order, ih]

private theorem semantic_site {txs : List Transaction} {site : SproutSource.Occurrence}
    (atSite : site.triple ∈ semanticAllJoinSplits txs) :
    ∃ tx, txs[site.txIndex]? = some tx ∧ tx.joinSplits[site.joinSplitIndex]? = some site.description.fields := by
  simp only [semanticAllJoinSplits, allJoinSplits_order, List.mem_flatMap, List.mem_map,
    List.mem_zipIdx_iff_getElem?, SproutSource.Occurrence.triple] at atSite
  obtain ⟨⟨tx, _⟩, txAt, ⟨⟨_, _⟩, jsAt, eq⟩⟩ := atSite
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨tx, txAt, jsAt⟩

/-- Installed consequences independent of all proof key, signature and
extraction assumptions. The membership premise selects an original view,
not an arbitrary provider transcript. -/
theorem SproutAcceptedSource.joinSplitEffects {sha blake before cursor time accepted site}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before)
    (original : site ∈ SproutSource.fromOriginal accepted.commitments.projection) :
    JoinSplitEffects before accepted site := by
  obtain ⟨built, model, current, trace, _⟩ := source.trace
  have atTriple : site.triple ∈ semanticAllJoinSplits accepted.prepared.block.transactions :=
    model.triples ▸ List.mem_map_of_mem original
  obtain ⟨tx, txAt, jsAt⟩ := semantic_site atTriple
  have transaction := prepareBlock_success_transactions before accepted.commitments.projection.block time
    accepted.prepared source.preparation tx (List.mem_of_getElem? txAt)
  unfold SourceTransaction at transaction
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, money, _, _, _, _, _, deposits, _, _⟩ := transaction
  have joinSplit := List.mem_of_getElem? jsAt
  have atRow : site ∈ built.rows.map TraceRow.source := by
    rw [model.rows_sources]
    exact original
  obtain ⟨row, member, same⟩ := List.mem_map.mp atRow
  obtain ⟨index, indexed⟩ := List.getElem?_of_mem member
  have eligible := model.eligible_at indexed
  rw [source.prepared.binding.1] at eligible
  exact ⟨⟨tx, txAt, jsAt, money _ joinSplit, fun era => deposits era _ joinSplit⟩,
    source.installed_fold invariant, built, row, index, model, current, trace, indexed, same,
    eligible, same ▸ model.trace.each_extension member⟩

private theorem sourceAmount_eq_of_nonnegative (word : UInt64) (nonnegative : 0 ≤ Fields.nativeCAmount word) :
    Fields.sourceAmount word = Fields.nativeCAmount word := by
  have bound : word.toNat < 2 ^ 64 := UInt64.toNat_lt_size word
  unfold Fields.nativeCAmount Zcash.Encoding.Fields.signedI64FromWord at nonnegative ⊢
  split
  · rfl
  · rename_i high
    simp only [ite_eq_right high, Int.ofNat_eq_natCast] at nonnegative
    omega

theorem JoinSplitEffects.publicDelta {before accepted site} (effects : JoinSplitEffects before accepted site)
    (hSig : JoinSplitPlan.HDigest) :
    publicDelta (JoinSplitPlan.logicalInputs site.description hSig) =
      site.description.fields.vpubOld - site.description.fields.vpubNew := by
  obtain ⟨_, _, _, money, _⟩ := effects.transaction
  obtain ⟨⟨old, _⟩, ⟨new, _⟩, _⟩ := money
  change 0 ≤ Fields.nativeCAmount site.description.scalars.vpubOld at old
  change 0 ≤ Fields.nativeCAmount site.description.scalars.vpubNew at new
  change Fields.sourceAmount site.description.scalars.vpubOld -
    Fields.sourceAmount site.description.scalars.vpubNew =
      Fields.nativeCAmount site.description.scalars.vpubOld -
      Fields.nativeCAmount site.description.scalars.vpubNew
  rw [sourceAmount_eq_of_nonnegative _ old, sourceAmount_eq_of_nonnegative _ new]

open JoinSplitPlan (AuthorizationCall ProofCall TransactionCalls Inventory)

/-- Indexed by the exact installed result; caller selection cannot supply a
different authorization, receipt vector, key, fork, or set of source bytes. -/
structure CheckedJoinSplit (blake : Blake2b256.Interpretation) (accepted : Accepted)
    (tx : TransactionCalls) (row : ProofCall) : Prop where
  inventory : ∃ inventory : Inventory, JoinSplitPlan.check Sha256.hash blake accepted.prepared
    accepted.commitments.projection accepted.receipts = .ok inventory ∧ tx ∈ inventory
  row : row ∈ tx.proofs

theorem CheckedJoinSplit.source {blake accepted tx row}
    (checked : CheckedJoinSplit blake accepted tx row) :
    row.site ∈ SproutSource.fromOriginal accepted.commitments.projection ∧
      row.input.inputs = JoinSplitPlan.logicalInputs row.site.description row.hSig ∧
      row.job.kind = JoinSplitPlan.proofKind row.input.revision ∧
      row.job.txIndex = row.site.txIndex ∧ row.job.joinSplitIndex = row.site.joinSplitIndex ∧
      row.job.txIndex = tx.authorization.job.txIndex := by
  obtain ⟨inventory, ok, selected⟩ := checked.inventory
  exact JoinSplitPlan.proof_source (JoinSplitPlan.check_success ok).1 selected checked.row

private theorem completion_pair {prepared : Zcash.Validation.Historical.Prepared} {jobs receipts sigops completed}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completed)
    {r : Receipt} (member : r ∈ receipts) : (r.job, r) ∈ jobs.zip receipts := by
  induction jobs generalizing receipts sigops completed with
  | nil =>
    cases receipts with
    | nil => simp at member
    | cons => exact False.elim fold
  | cons job jobs ih =>
    cases receipts with
    | nil => simp at member
    | cons first receipts =>
      rcases List.mem_cons.mp member with rfl | rest
      · exact List.mem_cons.mpr (Or.inl (congrArg (·, _) fold.1.1.1))
      · exact List.mem_cons_of_mem _ (ih fold.2.choose_spec.1 rest)

/-- Only meanings for aligned proof and signature jobs of this invocation.
Neither an aggregate old JoinSplit-valid predicate, unobserved verifier call,
nor tree-provider correctness appears as a premise. -/
def JoinSplitProvider (native : HistoricalPrimitives) (before : State) (raw : ByteArray)
    (accepted : Accepted) : Prop :=
  ∀ job receipt, (job, receipt) ∈ accepted.prepared.jobs.zip accepted.receipts →
    (job.kind = .joinSplitSignature ∨ job.kind = .phgr ∨ job.kind = .sproutGroth16) →
    SourceNativeJob native
      (nextNativeContext raw before accepted.prepared.block accepted.prepared.era) job receipt

theorem SproutAcceptedSource.checkedJoinSplit {sha blake before cursor time accepted site}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (original : site ∈ SproutSource.fromOriginal accepted.commitments.projection) :
    ∃ tx row, row.site = site ∧ CheckedJoinSplit blake accepted tx row := by
  obtain ⟨inventory, check⟩ := source.joinSplitInputs
  obtain ⟨tx, inInventory, row, inTx, same⟩ :=
    JoinSplitPlan.select_source source.prepared.commitments.projection (JoinSplitPlan.check_success check).1 original
  exact ⟨tx, row, same, ⟨⟨inventory, check, inInventory⟩, inTx⟩⟩

/-- Installs no extraction assumption. The exact finisher guard aligns the
two independent receipts with the actual scheduled calls. -/
theorem CheckedJoinSplit.native {sha blake before cursor time accepted tx row native}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (provider : JoinSplitProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted) :
    native.joinSplitAuthorization tx.authorization.observation ∧ row.Accepted native := by
  obtain ⟨inventory, ok, selected⟩ := checked.inventory
  obtain ⟨planned, matched⟩ := JoinSplitPlan.check_success ok
  obtain ⟨sig, sigMem, sigMatched⟩ := JoinSplitPlan.signature_receipt matched selected
  obtain ⟨proof, proofMem, proofMatched⟩ := JoinSplitPlan.proof_receipt matched selected checked.row
  obtain ⟨_, _, _, _, auth, _⟩ := JoinSplitPlan.transaction_source planned selected
  have authKind : tx.authorization.job.kind = .joinSplitSignature := by rw [auth]; rfl
  have proofKind := (checked.source).2.2.1
  obtain ⟨_, _, installed⟩ := source.construction
  obtain ⟨_, folded, _, _, _⟩ := installed.compared
  let context := nextNativeContext (cursor.bytes.extract cursor.position cursor.limit) before
    accepted.prepared.block accepted.prepared.era
  refine ⟨AuthorizationCall.accepted_of_receipt (context := context) authKind sigMatched ?_,
    ProofCall.accepted_of_receipt (context := context) proofKind proofMatched ?_⟩
  · apply provider _ _ (completion_pair folded sigMem)
    rw [sigMatched.2.2.1, authKind]
    exact Or.inl rfl
  · apply provider _ _ (completion_pair folded proofMem)
    rw [proofMatched.2.2.1, proofKind]
    cases row.input.revision <;> simp [JoinSplitPlan.proofKind]

/-- The meaning of the selected proof is independent of the signature
operation, even if both belong to the same original transaction. -/
def JoinSplitProofProvider (native : HistoricalPrimitives) (before : State) (raw : ByteArray)
    (accepted : Accepted) : Prop :=
  ∀ job receipt, (job, receipt) ∈ accepted.prepared.jobs.zip accepted.receipts →
    (job.kind = .phgr ∨ job.kind = .sproutGroth16) →
    SourceNativeJob native
      (nextNativeContext raw before accepted.prepared.block accepted.prepared.era) job receipt

theorem CheckedJoinSplit.nativeProof {sha blake before cursor time accepted tx row native}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (provider : JoinSplitProofProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted) :
    row.Accepted native := by
  obtain ⟨inventory, ok, selected⟩ := checked.inventory
  obtain ⟨proof, proofMem, proofMatched⟩ :=
    JoinSplitPlan.proof_receipt (JoinSplitPlan.check_success ok).2 selected checked.row
  have proofKind := checked.source.2.2.1
  obtain ⟨_, _, installed⟩ := source.construction
  obtain ⟨_, folded, _, _, _⟩ := installed.compared
  apply ProofCall.accepted_of_receipt proofKind proofMatched
  apply provider _ _ (completion_pair folded proofMem)
  rw [proofMatched.2.2.1, proofKind]
  cases row.input.revision <;> simp [JoinSplitPlan.proofKind]

theorem CheckedJoinSplit.proofStatement {sha blake before cursor time accepted tx row native circuit}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before) (proof : row.Accepted native)
    (extract : row.Extracts native circuit) (correct : row.CircuitCorrespondence circuit) :
    JoinSplitEffects before accepted row.site ∧
      ∃ assignment w, circuit.Satisfies row.input assignment ∧ circuit.witness assignment = some w ∧
        Holds row.input.inputs w ∧
        w.hiddenDelta = row.site.description.fields.vpubOld - row.site.description.fields.vpubNew ∧
        row.site.leaves = [(w.new 0).commitment, (w.new 1).commitment] := by
  have exactInputs := checked.source
  have state := source.joinSplitEffects invariant exactInputs.1
  obtain ⟨assignment, w, satisfies, opened, holds, delta⟩ := row.statement proof extract correct
  rw [exactInputs.2.1, state.publicDelta] at delta
  have first := holds.newCommitment 0
  have second := holds.newCommitment 1
  rw [exactInputs.2.1] at first second
  exact ⟨state, assignment, w, satisfies, opened, holds, delta, by
    change [row.site.description.scalars.commitments.1, row.site.description.scalars.commitments.2] = _
    rw [show row.site.description.scalars.commitments.1 = (w.new 0).commitment from first,
      show row.site.description.scalars.commitments.2 = (w.new 1).commitment from second]⟩

/-- The selected hidden-note consequence is conditional and uses the same
original signed monetary contribution and the same ordered state fold.
Before Canopy the provider equation is the selected compatibility equation;
its relation to the independently stated protocol equation is not assumed. -/
theorem CheckedJoinSplit.statement {sha blake before cursor time accepted tx row native circuit adapter sha512}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before)
    (provider : JoinSplitProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted)
    (signature : tx.authorization.AdapterMeaning native adapter sha512)
    (extract : row.Extracts native circuit) (correct : row.CircuitCorrespondence circuit) :
    adapter.Valid sha512 tx.authorization.input ∧ JoinSplitEffects before accepted row.site ∧
      ∃ assignment w, circuit.Satisfies row.input assignment ∧ circuit.witness assignment = some w ∧
        Holds row.input.inputs w ∧
        w.hiddenDelta = row.site.description.fields.vpubOld - row.site.description.fields.vpubNew ∧
        row.site.leaves = [(w.new 0).commitment, (w.new 1).commitment] := by
  obtain ⟨sig, proof⟩ := checked.native source provider
  exact ⟨signature sig, checked.proofStatement source invariant proof extract correct⟩

end Zcash.Validation.Historical.MixedBlockValidation

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation

/-- This is the invariant of the occurrence's own parent, not of the current
tip or one passed to the proof by a caller. -/
theorem SproutHistory.edgeBeforeInvariant {p script path} (prior : SproutHistory p script path)
    {edge : Edge} (retained : edge ∈ path.records) : StateInvariant edge.before := by
  induction prior with
  | genesis => simp at retained
  | step earlier _ _ ih =>
    rcases List.mem_cons.mp retained with rfl | old
    · exact earlier.stateInvariant
    · exact ih old

theorem SproutHistory.checkedJoinSplit {p script path} (prior : SproutHistory p script path)
    {edge : Edge} (retained : edge ∈ path.records) {site : SproutSource.Occurrence}
    (original : site ∈ SproutSource.fromOriginal edge.result.commitments.projection) :
    ∃ tx row, row.site = site ∧ CheckedJoinSplit p.blake edge.result tx row ∧
      JoinSplitEffects edge.before edge.result site := by
  have source := (prior.edgeSource retained).1
  obtain ⟨tx, row, same, checked⟩ := source.checkedJoinSplit original
  exact ⟨tx, row, same, checked, source.joinSplitEffects (prior.edgeBeforeInvariant retained) original⟩

/-- Failure preserves the active path; recovery uses handles for the new
generation and verifies its own replacement. Every selected JoinSplit of
the result retains its exact original operation checks and state effects. -/
theorem SproutCheckerRefines.joinSplits_after_recovery {p script check}
    (sound : SproutCheckerRefines p script check)
    {c keys blocks nextKeys nextBlocks}
    (prior : SproutHistory p script c.active)
    (failed : (switchM check c keys blocks).failure ≠ none)
    (healthy : (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).failure = none) :
    let recover := (switchM check c keys blocks).published
    let final := (switchM check recover nextKeys nextBlocks).published.active
    recover.active = c.active ∧ SproutHistory p script final ∧
      ∀ edge ∈ final.records, ∀ site ∈ SproutSource.fromOriginal edge.result.commitments.projection,
        ∃ tx row, row.site = site ∧ CheckedJoinSplit p.blake edge.result tx row ∧
          JoinSplitEffects edge.before edge.result site := by
  have unchanged := atomic_failure failed
  have still : SproutHistory p script (switchM check c keys blocks).published.active :=
    unchanged.symm ▸ prior
  have installed := (sound.publish still healthy).1
  exact ⟨unchanged, installed, fun _ kept _ original => installed.checkedJoinSplit kept original⟩

end Zcash.Chain.Historical.Branch
