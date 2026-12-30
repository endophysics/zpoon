module

public import Zcash.Chain.Historical.Monetary.Ledger
public import Zcash.Chain.Historical.Ironwood.LocalOrigin
import all Zcash.Chain.Historical.Ironwood.LocalTrees
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood UtxoProvenance
open CheckedHistory (AcceptedOccurrence HistoryOf)
open ActionAuthorization (Pool)

/-- The selected original completion at an installed edge. Native observations
are not required at edges whose selected schedule checked authorization locally. -/
inductive CutObservation (p : Interpreters) (edge : Edge) : Prop where
  | native : Observed p.sha p.blake p.sinsemilla p.pedersen edge → CutObservation p edge
  | localProofs : LocalProofObserved p check mode keys edge → CutObservation p edge

private theorem transportNone {α : Type} {F : α → Type} {a b : α} (eq : a = b) :
    (eq ▸ (none : Option (F a))) = (none : Option (F b)) := by
  cases eq
  rfl

private theorem CutObservation.completed {p edge} (seen : CutObservation p edge) :
    ∃ check mode keys, LocalProofObserved p check mode keys edge := by
  cases seen with
  | localProofs observed => exact ⟨_, _, _, observed⟩
  | native observed =>
    let check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict := fun _ => .unsupported
    have original := observed.note.observation.source
    obtain ⟨scope, receipts, finished⟩ : ∃ scope receipts,
        MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope receipts = .ok edge.result := by
      cases observed with
      | pure _ finished => exact ⟨_, _, finished⟩
      | staged _ be _ bt he ht ne nt pe pt j n _ _ _ _ finished =>
        exact ⟨_, _, MixedBlockValidation.finishM_success_truthful _ be bt he ht ne nt pe pt j n _ _ _ finished⟩
    have binding := (MixedBlockValidation.finish_success_steps p.blake scope receipts edge.result finished).2.1
    have source := binding ▸ original.1.1
    have prepared : prepareBlock edge.before scope.commitments.projection.block edge.source.receivedAt =
        .ok scope.prepared := by
      simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared, binding]
        using original.2.1
    -- With no local jobs selected, the wrapper runs precisely the same native
    -- finisher and returns empty local evidence. It never calls `check`.
    change (MixedBlockValidation.finishBound .native p.blake p.sinsemilla p.pedersen scope receipts none).map
      Subtype.val = .ok edge.result at finished
    cases ran : MixedBlockValidation.finishBound .native p.blake p.sinsemilla p.pedersen scope receipts none with
    | error err => simp only [ran, Except.map, reduceCtorEq] at finished
    | ok accepted =>
      have same : accepted.val = edge.result := by simpa only [ran, Except.map, Except.ok.injEq] using finished
      let out : Finished check := ⟨accepted.val, none, none⟩
      have done : finishLocalProofs check .native none p.blake p.sinsemilla p.pedersen scope receipts = .ok out := by
        simp [finishLocalProofs, checkSapling, checkAction, sproutGuard, complete, ProofMode.receiptMode,
          ran, out, bind, Except.bind, Except.mapError, pure, Except.pure, transportNone]
      exact ⟨check, .native, none, out, same, finishLocalProofs_completed source prepared done⟩

/-- A genesis-derived ancestry of actual immutable records. Each transition
keeps the original source and the actual installed state with its own
authorization route. No schedule choice changes an earlier record. -/
inductive CutAncestry (p : Interpreters) : Path → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state → CutAncestry p ⟨state, []⟩
  | step {parent issued source result} : CutAncestry p parent →
      CutObservation p ⟨issued, source, parent.state, result⟩ →
      CutAncestry p ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

namespace CutAncestry

variable {p : Interpreters} {path parent : Path} {issued : Nat} {source : Branch.Input}
  {result : MixedBlockValidation.Accepted}

theorem nativeStep (prior : CutAncestry p parent)
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, source, parent.state, result⟩) :
    CutAncestry p ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ :=
  .step prior (.native seen)

theorem localStep {check mode keys} (prior : CutAncestry p parent)
    (seen : LocalProofObserved p check mode keys ⟨issued, source, parent.state, result⟩) :
    CutAncestry p ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ :=
  .step prior (.localProofs seen)

theorem ofNative (history : Certified p path) : CutAncestry p path := by
  induction history with
  | genesis initialized => exact .genesis initialized
  | step _ seen ih => exact ih.nativeStep seen

theorem ofRetained {check mode keys} (history : RetainedProofs p check mode keys path) : CutAncestry p path := by
  induction history with
  | common native => exact ofNative native
  | step _ seen ih => exact ih.localStep seen

theorem stateInvariant (history : CutAncestry p path) : StateInvariant path.state := by
  induction history with
  | genesis initialized => exact initializeGenesis_stateInvariant _ _ _ _ initialized
  | step _ seen ih =>
    obtain ⟨_, _, _, out, same, done⟩ := seen.completed
    simpa only [same] using done.source.invariant ih

/-- For each retained edge recover the actual owning path and the original
completion evidence, without selecting a record by hash equality. -/
theorem owner (history : CutAncestry p path) {edge : Edge} (member : edge ∈ path.records) :
    ∃ prior suffix, prior.state = edge.before ∧ Suffix ⟨edge.after, edge :: prior.records⟩ suffix path ∧
      CutAncestry p prior ∧ CutObservation p edge := by
  induction history with
  | genesis _ => contradiction
  | step prior seen ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨_, [], rfl, .here, prior, seen⟩
    · obtain ⟨base, _, before, later, origin⟩ := ih earlier
      exact ⟨base, _, before, later.next, origin⟩

theorem originalAt (history : CutAncestry p path) {index : Nat} {block : AcceptedOccurrence}
    (found : (occurrences path)[index]? = some block) :
    ∃ projection, projection.block = block.block ∧
      MixedBlockProjection.Source p.sha p.blake ⟨block.raw, 0, block.raw.size⟩ projection := by
  rw [occurrences, List.getElem?_map] at found
  cases selected : path.records.reverse[index]? with
  | none => simp [selected] at found
  | some edge =>
    have same : occurrence edge = block := by simpa only [selected, Option.map_some, Option.some.injEq] using found
    subst block
    have member := List.mem_reverse.mp (List.mem_of_getElem? selected)
    obtain ⟨_, _, _, _, _, seen⟩ := history.owner member
    obtain ⟨_, _, _, out, eq, done⟩ := seen.completed
    exact ⟨edge.result.commitments.projection, rfl,
      by simpa only [occurrence, eq, MixedBlockValidation.Accepted.commitments]
        using done.source.preparation.commitments.projection⟩

theorem «prefix» (history : CutAncestry p path) {k : Nat} (within : k ≤ path.records.length) :
    ∃ base edges, Suffix base edges path ∧ CutAncestry p base ∧ base.records.length = k ∧
      base.state.profile = path.state.profile := by
  induction history with
  | genesis initialized =>
    exact ⟨_, [], .here, .genesis initialized, (Nat.eq_zero_of_le_zero within).symm, rfl⟩
  | @step parent issued src result prior seen ih =>
    by_cases same : k = (⟨issued, src, parent.state, result⟩ :: parent.records).length
    · exact ⟨_, [], .here, .step prior seen, same.symm, rfl⟩
    · have lt : k ≤ parent.records.length := by simp only [List.length_cons] at within same; omega
      obtain ⟨base, edges, suffix, accepted, count, profile⟩ := ih lt
      obtain ⟨_, _, _, out, eq, done⟩ := seen.completed
      cases eq
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := done.source.transition
      have next := effects.1.trans (congrArg State.profile done.source.preparation.binding.1)
      exact ⟨base, _, suffix.next, accepted, count, profile.trans next.symm⟩

theorem rewind (history : CutAncestry p path) {generation handles base}
    (success : Branch.rewind generation path handles = .ok base) : CutAncestry p base := by
  induction handles generalizing path with
  | nil => exact (Except.ok.inj success) ▸ history
  | cons handle rest ih =>
    cases history with
    | genesis _ => simp [Branch.rewind, Zcash.Chain.Retained.rewind, undo] at success
    | @step parent issued src result prior _ =>
      by_cases good : applicable generation result.after ⟨issued, src, parent.state, result⟩ handle = true
      · simp only [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good, ↓reduceIte] at success
        exact ih prior success
      · simp [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good] at success

end CutAncestry

/-- Each original chronological occurrence has its exact installed prefix
entry at the cut, including height, block hash and original-byte fingerprint. -/
def CutRecordedPrefix (path : Path) : Prop :=
  ∀ (i : Nat) (block : AcceptedOccurrence), (occurrences path)[i]? = some block →
    path.state.prefix[block.height]? = some
      { height := block.height, blockHash := block.block.hash, rawSha256 := block.block.rawSha256 }

namespace CutAncestry

variable {p : Interpreters} {path : Path}

/-- Exact genesis-to-cut public ledger, MMR epoch and block prefix. The loss
list is measured from these very records in chronological order. -/
theorem ledgerEpoch (history : CutAncestry p path) :
    StateInvariant path.state ∧ HistoryOf p.blake (occurrences path) path.state ∧
    SourceMonetaryHistory path.state ∧ CutRecordedPrefix path := by
  induction history with
  | genesis initialized =>
    exact ⟨initializeGenesis_stateInvariant _ _ _ _ initialized, CheckedHistory.initialize_history initialized,
      GenesisOrigin.monetary (initializeGenesis_success_origin _ _ _ _ initialized), by simp [CutRecordedPrefix, occurrences]⟩
  | @step parent issued input result _ seen ih =>
    obtain ⟨valid, epoch, ⟨losses, length, lossesOk, ledger⟩, oldPrefix⟩ := ih
    let edge : Edge := ⟨issued, input, parent.state, result⟩
    obtain ⟨_, _, _, out, same, done⟩ := seen.completed
    have installed : Installation edge := Installation.ofCompletion
      (by simpa only [edge, same] using done.source.preparation)
      (by simpa only [edge, same] using done.source.prepareBlock)
      (by simpa only [edge, Edge.after, same] using done.source.transition)
      (by simpa only [edge, Edge.after, same] using done.source.installation) valid
    have step := installed.ledger
    have ⟨profile, height⟩ := installed.profile_height
    change result.after.profile = parent.state.profile at profile
    change result.after.height = parent.state.height + 1 at height
    refine ⟨installed.invariant, ?_, ⟨losses ++ [claimLoss edge], ?_, ?_, ?_⟩, ?_⟩
    · simpa [same, occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append,
        ByteArray.extract_zero_size] using done.source.extendHistory epoch
    · simp [height, length]
    · intro loss member
      rcases List.mem_append.mp member with earlier | current
      · exact lossesOk loss earlier
      · cases List.mem_singleton.mp current
        exact installed.issued.1
    · simp only [edge, Edge.after, scheduledIssuance, seedCredit, scheduledTotal_succ, height] at step
      simp only [edge, profile, height, scheduledTotal_succ, List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero]
      omega
    · obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := installed.completed
      have inserted := effects.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [installed.binding.1, installed.binding.2.1] at inserted
      intro i block found
      simp only [occurrences, List.reverse_cons, List.map_append, List.map_singleton] at found
      change ((occurrences parent) ++ [occurrence edge])[i]? = some block at found
      by_cases earlier : i < (occurrences parent).length
      · rw [List.getElem?_append_left earlier] at found
        have ordered := epoch.2.1 i block found
        have different : parent.state.height + 1 ≠ block.height := by rw [← epoch.1, ordered]; omega
        change result.after.prefix[block.height]? = _
        rw [show result.after.prefix = _ from inserted, Std.TreeMap.getElem?_insert]
        split
        · rename_i eq
          exact (different (Std.LawfulEqCmp.eq_of_compare eq)).elim
        · exact oldPrefix i block found
      · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at found
        split at found
        · cases found
          change result.after.prefix[(occurrence edge).height]? = _
          rw [show result.after.prefix = _ from inserted]
          simp [occurrence]
        · contradiction

theorem recorded (history : CutAncestry p path) : CutRecordedPrefix path := history.ledgerEpoch.2.2.2

/-- At a positive-height cut the root is the one installed by its last
occurrence. An empty cut uses the prescribed genesis root. -/
theorem saplingRoot (history : CutAncestry p path) :
    path.state.sapling.current.root =
      ((occurrences path).getLast?.map (·.roots.sapling)).getD path.state.profile.consensus.genesis.emptySaplingRoot := by
  cases history with
  | genesis initialized =>
    have origin := initializeGenesis_success_origin _ _ _ _ initialized
    obtain ⟨_, _, _, _, _, _, _, _, _, _, current, _⟩ := origin.2.2.2.2.2.2.2
    simpa [occurrences, origin.1, SaplingTreeValidation.initialTree] using congrArg (·.root) current
  | step _ _ => simp [occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append,
      CheckedHistory.PoolRoots.ofState]

theorem modernRoot (history : CutAncestry p path) (pool : Pool) :
    (ShieldedHistory.poolState pool path.state).current.root =
      ((occurrences path).getLast?.map (fun b => ShieldedHistory.poolRoot pool b.roots)).getD
        emptyOrchardState.current.root := by
  cases history with
  | genesis initialized =>
    have origin := initializeGenesis_success_origin _ _ _ _ initialized
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := origin.2.2.2.2.2.2.2
    cases pool
    · simp [occurrences, ShieldedHistory.poolState, orchard]
    · simp [occurrences, ShieldedHistory.poolState, ironwood]
  | step _ _ =>
    cases pool <;> simp [occurrences, occurrence, Edge.after, ShieldedHistory.poolState,
      ShieldedHistory.poolRoot, CheckedHistory.PoolRoots.ofState]

/-- Exact Sapling note tree of the selected prefix under its fixed Pedersen
interpretation. The only root premise concerns the prescribed initial tree. -/
theorem saplingTree (history : CutAncestry p path)
    (initial : SaplingTreeValidation.InitialRootAgreement p.pedersen path.state.profile) :
    SaplingTreeAt p.pedersen (occurrences path) path.state := by
  induction history with
  | genesis initialized =>
    exact (FixedSaplingHistory.genesis (sha := p.sha) (hash := p.blake) initialized).tree initial
  | @step parent issued input result _ seen ih =>
    obtain ⟨_, _, _, out, same, step⟩ := seen.completed
    cases same
    obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := step.source.transition
    have profile := effects.1.trans (congrArg State.profile step.source.preparation.binding.1)
    change SaplingTreeValidation.InitialRootAgreement p.pedersen out.result.after.profile at initial
    rw [profile] at initial
    obtain ⟨earlier, encoded, represented⟩ := ih initial
    obtain ⟨appended, values, computed, _⟩ := MixedBlockValidation.computedSapling_extendsTree
      step.source.preparation.binding.1 step.checks.sapling represented
    rw [← SaplingTreeOccurrences.fromOriginal_ordered,
      SaplingTreeOccurrences.fromOriginal_commitments (projection := out.result.commitments.projection)
        _ step.source.preparation.commitments.projection] at values
    refine ⟨earlier ++ appended, ?_, computed⟩
    simp [occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append,
      SaplingHistory.commitments, List.flatMap_append, encoded, values]

private theorem saplingMaps (history : CutAncestry p path) : SaplingHistory.MapInventory (occurrences path) path.state := by
  induction history with
  | genesis initialized =>
    exact SaplingHistory.MapInventory.genesis (initializeGenesis_success_origin _ _ _ _ initialized)
  | @step parent issued input result prior seen ih =>
    obtain ⟨_, _, _, out, same, done⟩ := seen.completed
    cases same
    simpa only [occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append, List.map_singleton,
      MixedBlockValidation.Accepted.commitments] using ih.extend done.source.preparation.binding
      done.source.preparation.admission (done.source.fold prior.stateInvariant) done.source.transition

theorem saplingAnchors (history : CutAncestry p path) :
    ShieldedInventory.Exact path.state.sapling.anchors (SaplingHistory.anchorValues path.state.profile (occurrences path)) :=
  (saplingMaps history).anchors

theorem saplingInventory (history : CutAncestry p path)
    (initial : SaplingTreeValidation.InitialRootAgreement p.pedersen path.state.profile) :
    SaplingHistory.Inventory (occurrences path) path.state := by
  obtain ⟨encoded, hn, _, _, count, _⟩ := history.saplingTree initial
  have maps := saplingMaps history
  exact ⟨maps.nullifiers, maps.unique, count.trans (by simpa using congrArg List.length hn), maps.anchors⟩

/-- Orchard and Ironwood trees and inventories of the same installed path.
Each extension uses the exact selected finisher, including native mode. -/
theorem modernTrees (history : CutAncestry p path)
    (initial : NoteTreeValidation.InitialRootAgreement p.sinsemilla) :
    ∀ pool, CheckedTree p.sinsemilla pool (occurrences path) path.state ∧
      ShieldedHistory.Inventory pool (occurrences path) path.state := by
  induction history with
  | genesis initialized =>
    have native : Certified p _ := .genesis initialized
    exact fun pool => ⟨native.note.checkedTrees initial pool, native.inventories.2 pool⟩
  | @step parent issued input result prior seen ih =>
    obtain ⟨_, _, _, out, same, done⟩ := seen.completed
    cases same
    intro pool
    simpa only [occurrences, occurrence, saplingRecord, Edge.after, List.reverse_cons, List.map_append,
      List.map_singleton] using Branch.extendModernHistory done prior.stateInvariant pool (ih pool).1 (ih pool).2

end CutAncestry
end Zcash.Chain.Historical.Monetary
