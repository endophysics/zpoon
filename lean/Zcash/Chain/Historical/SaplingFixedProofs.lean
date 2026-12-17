module

public import Zcash.Chain.Historical.SaplingHistoryProofs
public import Zcash.Chain.Historical.SaplingTreeProofs
public import Zcash.Chain.Historical.ShieldedMixedProofs
public import Zcash.Validation.Historical.ConcreteBlakeProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling.NoteTree (Pedersen Node)
open Zcash.Pools.Sapling.Statement (encodeBase decodeBase decodeBase_encodeBase)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open Zcash.Chain.Historical SaplingHistory
open CheckedHistory (AcceptedOccurrence PoolRoots)
open MixedBlockValidation (Accepted SaplingInstallation)
open SaplingTreeValidation (TreeRepresents InitialRootAgreement initialTree)

/-- The parameter belongs to the whole trace, not to an existential inside a
step. Only the unrelated modern-tree interpretation may change between steps. -/
inductive FixedSaplingStep (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (pedersen : Pedersen) (before : State) (raw : ByteArray) (receivedAt : Nat) (result : Accepted) : Prop where
  | pure {sinsemilla : Sinsemilla} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} :
      MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result →
      FixedSaplingStep sha hash pedersen before raw receivedAt result
  | staged {sinsemilla : Sinsemilla} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
      {plan : MixedBlockProjection.Plan}
      (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (be : List Request → List Reply)
      (st : ∀ req, Sha256.Batch.Truthful sha req (se req)) (bt : ∀ req, Truthful hash req (be req))
      (he : HashCall → Request → Except HistoryStaged.Error (List Reply))
      (ht : ∀ call req replies, he call req = .ok replies → Truthful hash [req] replies)
      (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
      (nt : NoteTreeStaged.Truthful sinsemilla ne)
      (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
      (pt : SaplingTreeStaged.Truthful pedersen pe) (job noteJob : Nat) :
      MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan →
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () →
      MixedBlockCommitments.Staged.ResourceBound plan →
      MixedBlockValidation.prepareExactM (m := Id) se be job before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finishM (m := Id) be he ne pe job noteJob scope receipts = .ok result →
      FixedSaplingStep sha hash pedersen before raw receivedAt result

theorem FixedSaplingStep.exact {sha hash s p before time result} {raw : ByteArray}
    {receipts : Prepared → List Receipt}
    (success : MixedBlockValidation.validateExact sha hash s p before ⟨raw, 0, raw.size⟩ time receipts = .ok result) :
    FixedSaplingStep sha hash p before raw time result := by
  cases prepared : MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ time with
  | error e => simp [MixedBlockValidation.validateExact, prepared, bind, Except.bind] at success
  | ok scope =>
    exact .pure (sinsemilla := s) (receipts := receipts scope.prepared) prepared
      (by simpa [MixedBlockValidation.validateExact, prepared, bind, Except.bind] using success)

/-- No reinterpretation of a supplied `MixedStepObservation` as fixed. The
forgetful direction preserves even the operational bounds and exchanges. -/
theorem FixedSaplingStep.observation {sha hash p before raw time result}
    (step : FixedSaplingStep sha hash p before raw time result) :
    MixedStepObservation sha hash before raw time result := by
  cases step with
  | pure ready done => exact .pure ready done
  | staged se be st bt he ht ne nt pe pt j n plan count bound ready done =>
    exact .staged se be st bt he ht ne nt pe pt j n plan count bound ready done

/-- The live actor's local BLAKE exchanges discharge both BLAKE truth
obligations. The primitive Sapling contract still mentions the trace's `p`. -/
theorem FixedSaplingStep.concrete {sha : Sha256.Interpretation} {p : Pedersen} {s : Sinsemilla}
    {before : State} {raw : ByteArray} {time job noteJob : Nat} {result : Accepted}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
    (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (st : ∀ req, Sha256.Batch.Truthful sha req (se req))
    (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful s ne)
    (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful p pe)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : ConcreteBlake.prepareExactM (m := Id) se job before ⟨raw, 0, raw.size⟩ time = .ok scope)
    (done : ConcreteBlake.finishM (m := Id) ne pe job noteJob scope receipts = .ok result) :
    FixedSaplingStep sha Blake2b256.Model.hash p before raw time result :=
  .staged se ConcreteBlake.exchange st ConcreteBlake.exchange_truth ConcreteBlake.historyExchange
    ConcreteBlake.history_truth ne nt pe pt job noteJob planned count bound ready done

/-- The staged result itself is the pure finishing result, with the actual
scope, supplied receipts and fixed interpreter. No append oracle is used. -/
theorem FixedSaplingStep.installation {sha hash p before raw time result}
    (step : FixedSaplingStep sha hash p before raw time result) :
    SaplingInstallation sha hash p before ⟨raw, 0, raw.size⟩ time result := by
  have src := step.observation.source.1.1
  obtain ⟨s, scope, receipts, finished⟩ : ∃ (s : Sinsemilla) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt),
      MixedBlockValidation.finish hash s p scope receipts = .ok result := by
    cases step with
    | pure _ done => exact ⟨_, _, _, done⟩
    | staged _ be _ bt he ht ne nt pe pt j n _ _ _ _ done =>
      exact ⟨_, _, _, MixedBlockValidation.finishM_success_truthful hash be bt he ht ne nt pe pt j n _ _ result done⟩
  rw [(MixedBlockValidation.finish_success_steps hash scope receipts result finished).2.1] at src
  exact MixedBlockValidation.finish_saplingInstallation src finished

theorem FixedSaplingStep.frame {sha hash p before raw time result}
    (step : FixedSaplingStep sha hash p before raw time result) :
    result.after.profile = before.profile ∧ result.after.sapling.active = result.prepared.effective.sapling.active := by
  have src := step.installation.source
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := src.2.2.2.2
  obtain ⟨profile, _, _, _, _, _, _, _, _, _, active, _⟩ := effects
  exact ⟨profile.trans (congrArg State.profile src.1.binding.1), active⟩

def saplingRecord (before : State) (raw : ByteArray) (result : Accepted) : AcceptedOccurrence :=
  ⟨raw, result.commitments.projection.block, before.height + 1, PoolRoots.ofState result.after⟩

inductive FixedSaplingHistory (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (pedersen : Pedersen) : List AcceptedOccurrence → State → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state → FixedSaplingHistory sha hash pedersen [] state
  | step : FixedSaplingHistory sha hash pedersen blocks before →
      FixedSaplingStep sha hash pedersen before raw time result →
      FixedSaplingHistory sha hash pedersen (blocks ++ [saplingRecord before raw result]) result.after

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {p : Pedersen}
  {blocks : List AcceptedOccurrence} {state before : State} {raw : ByteArray} {time : Nat} {result : Accepted}

theorem FixedSaplingHistory.mixed (history : FixedSaplingHistory sha hash p blocks state) :
    MixedExecutionHistory sha hash blocks state := by
  induction history with
  | genesis initialized => exact .genesis initialized
  | step _ observed ih => exact .step ih observed.observation

private theorem genesis_current {profile block receipt state}
    (initialized : initializeGenesis profile block receipt = .ok state) :
    state.sapling.current = initialTree state.profile := by
  have origin := initializeGenesis_success_origin profile block receipt state initialized
  obtain ⟨_, _, _, _, _, _, _, _, _, _, current, _⟩ := origin.2.2.2.2.2.2.2
  rw [origin.1]
  exact current

/-- The induction hypothesis supplies precisely the representation required
by the single-block theorem; neither an epoch boundary nor a branch-id change
can truncate this ordered prefix. -/
theorem FixedSaplingHistory.tree (history : FixedSaplingHistory sha hash p blocks state)
    (initial : InitialRootAgreement p state.profile) : SaplingTreeAt p blocks state := by
  induction history with
  | genesis initialized =>
    exact ⟨[], rfl, by rw [genesis_current initialized]; exact SaplingTreeValidation.initialTree_represents _ _ initial⟩
  | @step blocks before raw time result _ observed ih =>
    rw [observed.frame.1] at initial
    obtain ⟨earlier, encoded, parent⟩ := ih initial
    have installation := observed.installation
    obtain ⟨appended, values, represented, _⟩ := installation.extendsTree parent
    rw [← SaplingTreeOccurrences.fromOriginal_ordered _ result.commitments.projection,
      SaplingTreeOccurrences.fromOriginal_commitments (projection := result.commitments.projection)
        _ installation.source.1.commitments.projection] at values
    refine ⟨earlier ++ appended, ?_, represented⟩
    simp only [List.map_append, encoded, values, commitments, List.flatMap_append, List.flatMap_singleton,
      saplingRecord, MixedBlockValidation.Accepted.commitments]

/-- No-output blocks preserve the entire tree, not just its root. They still
register the completed root and may change other Sapling coordinates. -/
theorem FixedSaplingStep.emptyAppend (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result)
    (initial : InitialRootAgreement p before.profile)
    (noneAdded : result.commitments.projection.block.transactions.flatMap Transaction.saplingCommitments = []) :
    result.after.sapling.current = before.sapling.current := by
  obtain ⟨_, _, parent⟩ := history.tree initial
  have installed := observed.installation
  obtain ⟨_, encoded, _, _, preserved⟩ := installed.extendsTree parent
  rw [← SaplingTreeOccurrences.fromOriginal_ordered,
    SaplingTreeOccurrences.fromOriginal_commitments (projection := result.commitments.projection)
      _ installed.source.1.commitments.projection] at encoded
  exact preserved (List.map_eq_nil_iff.mp (encoded.trans noneAdded))

/-- An inactive checked transition can only start and end on the prescribed
empty serialization. The preceding state need not be imported as a premise. -/
theorem FixedSaplingStep.inactive (observed : FixedSaplingStep sha hash p before raw time result)
    (dormant : result.after.sapling.active = false) :
    before.sapling.active = false ∧ before.sapling.current = initialTree before.profile ∧
    result.after.sapling.current = before.sapling.current := by
  obtain ⟨input, source, parent, _, _, _, built⟩ := observed.installation.cache
  rw [observed.frame.2] at dormant
  obtain ⟨prior, empty⟩ := source.inactive dormant
  have bound : result.prepared.before = before := observed.installation.source.1.binding.1
  exact ⟨by simpa only [bound] using prior,
    by simpa only [bound, parent] using source.activation prior,
    (SaplingTreeValidation.build_empty empty built).trans parent⟩

/-- The first active transition cannot start from a foreign cache. The
entire inactive prefix has the prescribed empty serialization. -/
theorem FixedSaplingHistory.dormant (history : FixedSaplingHistory sha hash p blocks state)
    (inactive : state.sapling.active = false) : state.sapling.current = initialTree state.profile ∧
    ∀ root ∈ anchorValues state.profile blocks, root = state.profile.consensus.genesis.emptySaplingRoot := by
  induction history with
  | genesis initialized => exact ⟨genesis_current initialized, by simp [anchorValues]⟩
  | step prior step ih =>
    obtain ⟨was, current, same⟩ := step.inactive inactive
    have previous := (ih was).2
    rw [step.frame.1, same, current]
    refine ⟨rfl, ?_⟩
    simp [anchorValues, saplingRecord, PoolRoots.ofState, same, current, initialTree] at previous ⊢
    rintro root (⟨b, found, rfl⟩ | equal)
    · exact previous b found
    · exact equal

/-- Same accepted sequence, including any earlier MMR epochs. -/
theorem FixedSaplingHistory.acceptedCut (history : FixedSaplingHistory sha hash p blocks state)
    (initial : InitialRootAgreement p state.profile) :
    MixedExecutionHistory sha hash blocks state ∧ CheckedHistory.Chronological blocks ∧
      SaplingHistory.Inventory blocks state ∧ SaplingTreeAt p blocks state :=
  ⟨history.mixed, history.mixed.sourceShieldedHistory.chronological.2,
    inventory history.mixed.sourceShieldedHistory, history.tree initial⟩

/-- The registration at index zero is genesis. Each positive index is the
height of an actual installed prefix. The index is retained even when two
prefixes have identical serialized roots. -/
theorem FixedSaplingHistory.recordedTree (history : FixedSaplingHistory sha hash p blocks state)
    (initial : InitialRootAgreement p state.profile) {n : Nat} {root : Hash32}
    (registered : (anchorValues state.profile blocks)[n]? = some root) :
    ∃ cut, FixedSaplingHistory sha hash p (blocks.take n) cut ∧ cut.profile = state.profile ∧
      cut.height = n ∧ cut.sapling.current.root = root ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
      SaplingTreeAt p (blocks.take n) cut := by
  induction history with
  | @genesis profile block receipt state initialized =>
    have base := FixedSaplingHistory.genesis (sha := sha) (hash := hash) (pedersen := p) initialized
    cases n with
    | zero =>
      have origin := initializeGenesis_success_origin profile block receipt state initialized
      refine ⟨state, base, rfl, origin.2.1, ?_, (base.acceptedCut initial).2.2⟩
      rw [genesis_current initialized]
      exact Option.some.inj registered
    | succ => simp [anchorValues] at registered
  | @step blocks before raw time result prior observed ih =>
    let next := saplingRecord before raw result
    have regs : anchorValues result.after.profile (blocks ++ [next]) =
        anchorValues before.profile blocks ++ [result.after.sapling.current.root] := by
      simp [anchorValues, observed.frame.1, next, saplingRecord, PoolRoots.ofState]
    rw [regs] at registered
    have size : (anchorValues before.profile blocks).length = blocks.length + 1 := by simp [anchorValues]
    by_cases earlier : n ≤ blocks.length
    · rw [List.getElem?_append_left (by omega)] at registered
      obtain ⟨cut, h, prof, height, rt, inv, tree⟩ := ih (observed.frame.1 ▸ initial) registered
      rw [List.take_append_of_le_length earlier]
      exact ⟨cut, h, prof.trans observed.frame.1.symm, height, rt, inv, tree⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at registered
      split at registered
      · have last : n = (blocks ++ [next]).length := by simp; omega
        rw [List.take_of_length_le (Nat.le_of_eq last.symm)]
        have full := prior.step observed
        refine ⟨result.after, full, rfl, ?_, Option.some.inj registered, (full.acceptedCut initial).2.2⟩
        exact full.mixed.sourceShieldedHistory.chronological.1.symm.trans last.symm
      · contradiction

/-- Resolve against *all* eligible cuts, not an alleged unique origin. -/
theorem FixedSaplingHistory.anchorTree (history : FixedSaplingHistory sha hash p blocks state)
    (initial : InitialRootAgreement p state.profile) {key value : Hash32}
    (lookup : state.sapling.anchors[key]? = some value) :
    value = key ∧ ∃ n cut, (anchorValues state.profile blocks)[n]? = some key ∧
      FixedSaplingHistory sha hash p (blocks.take n) cut ∧ cut.profile = state.profile ∧
      cut.height = n ∧ cut.sapling.current.root = key ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
      SaplingTreeAt p (blocks.take n) cut := by
  obtain ⟨same, member⟩ := ((inventory history.mixed.sourceShieldedHistory).anchors key value).mp lookup
  obtain ⟨n, found⟩ := List.getElem?_of_mem member
  obtain ⟨cut, verified⟩ := history.recordedTree initial found
  exact ⟨same, n, cut, found, verified⟩

/-- A failed publication keeps this exact cut available to the next request. -/
theorem FixedSaplingHistory.refused (history : FixedSaplingHistory sha hash p blocks state) {ε : Type} (e : ε) :
    FixedSaplingHistory sha hash p blocks (MixedBlockValidation.publishState state (.error e)) := history

end Zcash.Validation.Historical.UtxoProvenance
