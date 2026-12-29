module

public import Zcash.Validation.Historical.SaplingGroth16.Composition
public import Zcash.Chain.Historical.BranchHistoryProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open SaplingAuthorization (Occurrence)
open ActionAuthorization (TxView)

/-- A path's retained edges each carry the local gate for their own checked
result. Branch history still owns ancestry, source and tree installation. -/
inductive Retained (keys : Keys) (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) :
    Branch.Path → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state →
      Retained keys sha hash sinsemilla pedersen ⟨state, []⟩
  | step {parent issued source result} :
      Retained keys sha hash sinsemilla pedersen parent →
      Branch.Observed sha hash sinsemilla pedersen ⟨issued, source, parent.state, result⟩ →
      Finished keys result.checked.scope result →
      Retained keys sha hash sinsemilla pedersen ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

variable {keys sha hash sinsemilla pedersen parent}

theorem Retained.history {path} (retained : Retained keys sha hash sinsemilla pedersen path) :
    Branch.BranchHistory sha hash sinsemilla pedersen path := by
  induction retained with
  | genesis initialized => exact .genesis initialized
  | step _ observed _ ih => exact .step ih observed

theorem Retained.pure {issued scope receipts result} {source : Branch.Input}
    (prior : Retained keys sha hash sinsemilla pedersen parent)
    (prepared : MixedBlockValidation.prepare sha hash parent.state ⟨source.raw, 0, source.raw.size⟩
      source.receivedAt = .ok scope)
    (ok : finish keys hash sinsemilla pedersen scope receipts = .ok result) :
    Retained keys sha hash sinsemilla pedersen
      ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ := by
  obtain ⟨gate, done⟩ := finish_sound ok
  exact .step prior (.pure prepared done) (gate.scope_eq.symm ▸ gate)

theorem Retained.staged {issued scope receipts result plan} {source : Branch.Input}
    (prior : Retained keys sha hash sinsemilla pedersen parent)
    (se : List Sha256.Batch.Request → List Sha256.Batch.Reply) (st : ∀ req, Sha256.Batch.Truthful sha req (se req))
    (be : List Request → List Reply) (bt : ∀ req, Truthful hash req (be req))
    (he : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (ht : ∀ call req replies, he call req = .ok replies → Truthful hash [req] replies)
    (ne : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful sinsemilla ne)
    (pe : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful pedersen pe) (job noteJob : Nat)
    (planned : MixedBlockProjection.planExact ⟨source.raw, 0, source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : MixedBlockValidation.prepareExactM (m := Id) se be job parent.state ⟨source.raw, 0, source.raw.size⟩
      source.receivedAt = .ok scope)
    (ok : finishM (m := Id) keys be he ne pe job noteJob scope receipts = .ok result) :
    Retained keys sha hash sinsemilla pedersen
      ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ := by
  obtain ⟨gate, done⟩ := finishM_sound be he ne pe ok
  exact .step prior (.staged se be st bt he ht ne nt pe pt job noteJob planned count bound prepared done)
    (gate.scope_eq.symm ▸ gate)

/-- Resolve an indexed retained edge to its own prefix history, original
checked step and local gate. Neither a hash nor an equal value balance
can select a different source or occurrence. -/
theorem Retained.edgeAt {path : Branch.Path} {index : Nat} {edge : Branch.Edge}
    (retained : Retained keys sha hash sinsemilla pedersen path)
    (owned : path.records.reverse[index]? = some edge) :
    FixedSaplingHistory sha hash pedersen ((Branch.occurrences path).take index) edge.before ∧
      Branch.Observed sha hash sinsemilla pedersen edge ∧ Finished keys edge.result.checked.scope edge.result := by
  induction retained with
  | genesis _ => simp at owned
  | @step parent issued source result prior observed done ih =>
    simp only [List.reverse_cons] at owned
    by_cases earlier : index < parent.records.reverse.length
    · rw [List.getElem?_append_left earlier] at owned
      have fits : index ≤ (parent.records.reverse.map Branch.occurrence).length := by simpa using earlier.le
      simp only [Branch.occurrences, List.reverse_cons, List.map_append, List.take_append_of_le_length fits]
      exact ih owned
    · have last : index = parent.records.reverse.length := by
        have lt := (List.getElem?_eq_some_iff.mp owned).1
        simp only [List.length_append, List.length_singleton] at lt
        omega
      subst index
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at owned
      subst edge
      have size : parent.records.reverse.length = (parent.records.reverse.map Branch.occurrence).length := by simp
      simp only [Branch.occurrences, List.reverse_cons, List.map_append]
      rw [List.take_append_of_le_length size.le, List.take_of_length_le size.ge]
      exact ⟨prior.history.sapling, observed, done⟩

/-- Principal public retained consumer. The actual chronological edge and
the transaction ordinal recover locally checked source proofs, signatures,
and the installed accounting. Circuit witnesses are not a conclusion. -/
theorem Retained.saplingUse {path : Branch.Path} {index ordinal : Nat} {edge : Branch.Edge}
    {tx : Transaction} {transaction : TxView}
    (retained : Retained keys sha hash sinsemilla pedersen path)
    (owned : path.records.reverse[index]? = some edge)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (viewAt : edge.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt) (checked : Checked keys source),
      Use edge.result edge.source.raw source receipt checked ∧
      source.transaction = transaction ∧ source.job.txIndex = ordinal ∧ tx.saplingBalance = source.balance ∧
      SourceMixedPoolComposition sha hash edge.before edge.source.raw edge.source.receivedAt edge.result ∧
      SourceLedgerDelta edge.before edge.result.commitments.projection.block edge.result.prepared.feeTotal edge.after ∧
      edge.after.sapling.valueBalance = edge.before.sapling.valueBalance + edge.result.prepared.saplingDelta := by
  obtain ⟨prior, observed, done⟩ := retained.edgeAt owned
  have step := observed.sapling.observation
  have reached := prior.mixed.poolHistory.1
  obtain ⟨source, receipt, original, same, index, balance, _, paired, shape⟩ :=
    step.saplingAuthorizationOwner reached atTx viewAt present
  obtain ⟨checked, use⟩ := done.useAt original paired shape
  obtain ⟨composition, ledger⟩ := step.poolComposition reached
  exact ⟨source, receipt, checked, use, same, index, balance, composition, ledger,
    composition.composition.installed.sapling⟩

end Zcash.Validation.Historical.SaplingGroth16
