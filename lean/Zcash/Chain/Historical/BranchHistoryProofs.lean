module

public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Chain.Historical.SaplingProvenanceProofs
public import Zcash.Chain.Historical.ShieldedCheckedTreeProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- An observation fixes both tree interpretations simultaneously.  The staged
constructor retains all of the checked route's resource and truth premises. -/
inductive Observed (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (e : Edge) : Prop where
  | pure {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} :
      MixedBlockValidation.prepare sha hash e.before ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt = .ok scope →
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok e.result →
      Observed sha hash sinsemilla pedersen e
  | staged {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
      (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (be : List Request → List Reply)
      (st : ∀ req, Sha256.Batch.Truthful sha req (se req)) (bt : ∀ req, Truthful hash req (be req))
      (he : HashCall → Request → Except HistoryStaged.Error (List Reply))
      (ht : ∀ call req replies, he call req = .ok replies → Truthful hash [req] replies)
      (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
      (nt : NoteTreeStaged.Truthful sinsemilla ne)
      (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
      (pt : SaplingTreeStaged.Truthful pedersen pe) (job noteJob : Nat) :
      MixedBlockProjection.planExact ⟨e.source.raw, 0, e.source.raw.size⟩ = .ok plan →
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () →
      MixedBlockCommitments.Staged.ResourceBound plan →
      MixedBlockValidation.prepareExactM (m := Id) se be job e.before ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt = .ok scope →
      MixedBlockValidation.finishM (m := Id) be he ne pe job noteJob scope receipts = .ok e.result →
      Observed sha hash sinsemilla pedersen e

theorem Observed.note {sha hash sinsemilla pedersen e}
    (h : Observed sha hash sinsemilla pedersen e) :
    FixedNoteStep sha hash sinsemilla e.before e.source.raw e.source.receivedAt e.result := by
  cases h with
  | pure ready done => exact .pure ready done
  | staged se be st bt he ht ne nt pe pt j n plan count bound ready done =>
    exact .staged se be st bt he ht ne nt pe pt j n plan count bound ready done

theorem Observed.sapling {sha hash sinsemilla pedersen e}
    (h : Observed sha hash sinsemilla pedersen e) :
    FixedSaplingStep sha hash pedersen e.before e.source.raw e.source.receivedAt e.result := by
  cases h with
  | pure ready done => exact .pure ready done
  | staged se be st bt he ht ne nt pe pt j n plan count bound ready done =>
    exact .staged se be st bt he ht ne nt pe pt j n plan count bound ready done

theorem Observed.source {sha hash sinsemilla pedersen e}
    (h : Observed sha hash sinsemilla pedersen e) : SourceEdge sha hash e :=
  h.note.observation.source.1

/-- The locally computed BLAKE exchanges need no external BLAKE truth premise. -/
theorem Observed.concrete {sha : Sha256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    {e : Edge} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
    (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (st : ∀ req, Sha256.Batch.Truthful sha req (se req))
    (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful sinsemilla ne)
    (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful pedersen pe) (job noteJob : Nat)
    (planned : MixedBlockProjection.planExact ⟨e.source.raw, 0, e.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : ConcreteBlake.prepareExactM (m := Id) se job e.before ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt = .ok scope)
    (done : ConcreteBlake.finishM (m := Id) ne pe job noteJob scope receipts = .ok e.result) :
    Observed sha Blake2b256.Model.hash sinsemilla pedersen e :=
  .staged se ConcreteBlake.exchange st ConcreteBlake.exchange_truth ConcreteBlake.historyExchange
    ConcreteBlake.history_truth ne nt pe pt job noteJob planned count bound ready done

def occurrence (e : Edge) : AcceptedOccurrence :=
  ⟨e.source.raw, e.result.commitments.projection.block, e.before.height + 1, PoolRoots.ofState e.after⟩

def occurrences (path : Path) : List AcceptedOccurrence := path.records.reverse.map occurrence

/-- A path is certified only by genesis and actual checked, fixed-interpretation
steps. Records are operationally newest first; occurrences are chronological. -/
inductive BranchHistory (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) : Path → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state →
      BranchHistory sha hash sinsemilla pedersen ⟨state, []⟩
  | step : BranchHistory sha hash sinsemilla pedersen parent →
      Observed sha hash sinsemilla pedersen ⟨issued, source, parent.state, result⟩ →
      BranchHistory sha hash sinsemilla pedersen
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem BranchHistory.note {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    FixedNoteHistory sha hash sinsemilla (occurrences path) path.state := by
  induction history with
  | genesis initialized => simpa [occurrences] using FixedNoteHistory.genesis initialized
  | step _ observed ih =>
    simpa [occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append] using FixedNoteHistory.step ih observed.note

theorem BranchHistory.sapling {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    FixedSaplingHistory sha hash pedersen (occurrences path) path.state := by
  induction history with
  | genesis initialized => simpa [occurrences] using FixedSaplingHistory.genesis initialized
  | step _ observed ih =>
    simpa [occurrences, occurrence, saplingRecord, Edge.after, List.reverse_cons, List.map_append] using FixedSaplingHistory.step ih observed.sapling

theorem BranchHistory.mixed {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    MixedExecutionHistory sha hash (occurrences path) path.state := history.note.mixed

/-- Exact current branch inventories; repeated roots are represented by their
membership in the ordered registration list, not by a unique root origin. -/
theorem BranchHistory.inventories {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    Zcash.Chain.Historical.SaplingHistory.Inventory (occurrences path) path.state ∧
    ∀ pool, Zcash.Chain.Historical.ShieldedHistory.Inventory pool (occurrences path) path.state :=
  ⟨Zcash.Chain.Historical.SaplingHistory.inventory history.mixed.sourceShieldedHistory,
    history.mixed.shieldedInventories⟩

/-- Each original block and its transparent creators are certified against
the active chronological path, not against a detached branch. -/
theorem BranchHistory.certifiedParent {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    CertifiedParent sha hash ((occurrences path).map recordedBlock) path.state :=
  mixed_history_certified_parent history.mixed

theorem BranchHistory.transparentInventory {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    ∃ events, HistoryTrace path.state.profile.consensus ((occurrences path).map recordedBlock) events ∧
      Inventory events path.state.utxos ∧ ∀ (key : Zcash.Types.OutPoint) (coin : Utxo),
        path.state.utxos[key]? = some coin ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          origin.coin = coin ∧ OriginalRecordedCreator sha hash ((occurrences path).map recordedBlock) path.state origin :=
  mixed_original_inventory history.mixed

/-- Absence is established from the active stream, not merely from being
present in a discarded suffix. A repeated or initial root remains present
whenever the active registrations still contain it. -/
theorem BranchHistory.saplingNullifierAbsent {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) (key : Zcash.Types.Hash32)
    (absent : key ∉ Zcash.Chain.Historical.SaplingHistory.nullifiers (occurrences path)) :
    path.state.sapling.nullifiers[key]? = none :=
  (history.inventories.1.nullifiers.absent_iff key).2 absent

theorem BranchHistory.saplingAnchorLookup {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) (key : Zcash.Types.Hash32) :
    path.state.sapling.anchors[key]? = some key ↔
      key ∈ Zcash.Chain.Historical.SaplingHistory.anchorValues path.state.profile (occurrences path) :=
  history.inventories.1.anchors.contains_iff key

theorem BranchHistory.saplingAnchorAbsent {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) (key : Zcash.Types.Hash32)
    (absent : key ∉ Zcash.Chain.Historical.SaplingHistory.anchorValues path.state.profile (occurrences path)) :
    path.state.sapling.anchors[key]? = none :=
  (history.inventories.1.anchors.absent_iff key).2 absent

theorem BranchHistory.modernNullifierAbsent {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path)
    (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) (key : Zcash.Types.Hash32)
    (absent : key ∉ ((Zcash.Chain.Historical.ShieldedHistory.events pool (occurrences path)).map
      (fun event => event.action.nullifier))) :
    (Zcash.Chain.Historical.ShieldedHistory.poolState pool path.state).nullifiers[key]? = none :=
  ((history.inventories.2 pool).nullifiers.absent_iff key).2 absent

theorem BranchHistory.modernAnchorLookup {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path)
    (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) (key : Zcash.Types.Hash32) :
    (Zcash.Chain.Historical.ShieldedHistory.poolState pool path.state).anchors[key]? = some key ↔
      key ∈ Zcash.Chain.Historical.ShieldedHistory.anchorValues pool path.state.profile.consensus (occurrences path) :=
  (history.inventories.2 pool).anchors.contains_iff key

theorem BranchHistory.modernAnchorAbsent {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path)
    (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) (key : Zcash.Types.Hash32)
    (absent : key ∉ Zcash.Chain.Historical.ShieldedHistory.anchorValues pool path.state.profile.consensus (occurrences path)) :
    (Zcash.Chain.Historical.ShieldedHistory.poolState pool path.state).anchors[key]? = none :=
  ((history.inventories.2 pool).anchors.absent_iff key).2 absent

/-- Fixed tree meanings remain conditional on the corresponding genesis root
agreements. Neither result asserts native authorization or circuit soundness. -/
theorem BranchHistory.checkedTrees {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path)
    (saplingInitial : SaplingTreeValidation.InitialRootAgreement pedersen path.state.profile)
    (modernInitial : NoteTreeValidation.InitialRootAgreement sinsemilla) :
    SaplingTreeAt pedersen (occurrences path) path.state ∧
      ∀ pool, CheckedTree sinsemilla pool (occurrences path) path.state :=
  ⟨history.sapling.tree saplingInitial, history.note.checkedTrees modernInitial⟩

end Zcash.Chain.Historical.Branch
