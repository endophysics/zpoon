module

public import Zcash.Chain.Historical.Pedersen
public import Zcash.Chain.Historical.SaplingRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.ConcretePedersen

open Zcash.Types Zcash.Pools.Sapling Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

/-- The SDK's accepted note is the exact readback at this original ordinal,
    and its projected recipient and amount are the records used by funding. -/
def LocalEntries (p : Recovery.Primitives) (v : TxView) (digest : Hash32) (start : Nat)
    (views : List WireV5.Output.View) (traces : List Recovery.Trace) (outputs : List RecoveredOutput) : Prop :=
  ∀ {i a}, views[i]? = some a → ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧
    SaplingRecovery.Entry (Recovery.pedersenPrimitives p) v digest (start+i) a t o n ∧
    Recovery.checkPedersen (a.materialize v.bytes) t.calls = .ok n

set_option maxHeartbeats 400000 in
private theorem checkRowsM_cons {v : TxView} {digest : Hash32} {i : Nat} {a : WireV5.Output.View}
    {t : Recovery.Trace} {o : RecoveredOutput} {as ts os}
    (ok : checkRowsM (m := Id) (fun _ _ _ _ => ()) v digest i (a::as) (t::ts) (o::os) = .ok ()) :
    ∃ n, SaplingRecovery.RowAssociated v digest i a t ∧
      Recovery.checkPedersen (a.materialize v.bytes) t.calls = .ok n ∧
      t.sdkPlaintext = n.plaintext ∧ o = n.project i ∧
      checkRowsM (m := Id) (fun _ _ _ _ => ()) v digest (i+1) as ts os = .ok () := by
  rw [checkRowsM] at ok
  split at ok
  · next associated =>
    cases ran : Recovery.checkPedersenM (m := Id) (fun _ _ _ => ()) (a.materialize v.bytes) t.calls with
    | error e =>
      simp only [ran, bind, pure] at ok
      cases ok
    | ok n =>
      simp only [ran, bind, pure] at ok
      split at ok
      · next sdk =>
        split at ok
        · next summary => exact ⟨n, associated, ran, sdk, summary, ok⟩
        · cases ok
      · cases ok
  · cases ok

theorem checkedRows {p v digest i as ts os}
    (residual : ∀ t ∈ ts, Recovery.Residual p t.calls)
    (ok : checkRowsM (m := Id) (fun _ _ _ _ => ()) v digest i as ts os = .ok ()) :
    ts.length = as.length ∧ os.length = as.length ∧ LocalEntries p v digest i as ts os := by
  induction as generalizing i ts os with
  | nil =>
    cases ts <;> cases os <;> simp [checkRowsM, LocalEntries, pure] at ok ⊢
  | cons a as ih =>
    match ts, os with
    | [], _ => simp [checkRowsM, pure] at ok
    | _ :: _, [] => simp [checkRowsM, pure] at ok
    | t :: ts, o :: os =>
      obtain ⟨n, ⟨block, branch, version, ordinal, offset, bytes⟩, replayed, sdk, summary, tail⟩ := checkRowsM_cons ok
      have related := Recovery.checkPedersen_sound (residual t (by simp)) replayed
      obtain ⟨lt, lo, entries⟩ := ih (fun other found => residual other (List.mem_cons_of_mem _ found)) tail
      refine ⟨by simp [lt], by simp [lo], ?_⟩
      intro k output found
      cases k with
      | zero =>
        have same : a = output := Option.some.inj found
        subst output
        exact ⟨t, o, n, rfl, rfl, ⟨block, branch, version, ordinal, offset, bytes, related, sdk, summary⟩, replayed⟩
      | succ k =>
        obtain ⟨t', o', n', readTrace, readOutput, entry, ran⟩ := entries (i := k) found
        exact ⟨t', o', n', readTrace, readOutput, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using entry, ran⟩

private theorem checkedSelected {scope receipts v r}
    (selected : SaplingRecovery.selected scope.commitments.projection = some v)
    (response : SaplingRecovery.responses receipts = [r]) (success : r.ok = true)
    (ok : checkRecovery scope receipts = .ok ()) :
    checkRowsM (m := Id) (fun _ _ _ _ => ()) v scope.prepared.block.rawSha256 0
      (componentOf v).outputs r.saplingRecovery r.recoveredOutputs = .ok () := by
  unfold checkRecovery checkRecoveryM at ok
  simp only [selected, response, success, bind, pure, ite_true] at ok
  split at ok
  · contradiction
  · split at ok
    · cases ran : checkRowsM (m := Id) (fun _ _ _ _ => ()) v scope.prepared.block.rawSha256 0
          (componentOf v).outputs r.saplingRecovery r.recoveredOutputs with
      | error e => simp [ran, Except.mapError] at ok
      | ok u => cases u; rfl
    · contradiction

/-- The installed output inventory and actual historical funding predicate
    refer to the same projections. No interpreted `Gd` or `Commit` premise
    remains, and no private note opening is requested from the verifier. -/
theorem funding {sha hash sinsemilla before raw receivedAt result scope receipts v r p}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (finished : finish hash sinsemilla scope receipts = .ok result)
    (selected : SaplingRecovery.selected scope.commitments.projection = some v)
    (response : SaplingRecovery.responses receipts = [r])
    (nonempty : (componentOf v).outputs ≠ [])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.Residual p t.calls) :
    LocalEntries p v result.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery result.completion.recovered ∧
      r.recoveredOutputs = result.completion.recovered ∧
      ∃ tx, result.prepared.block.transactions.head? = some tx ∧
        SourceFundingSatisfied result.prepared.before.profile.consensus
          (result.prepared.before.height+1) result.prepared.totalSubsidy tx result.completion.recovered := by
  obtain ⟨checked, pureFinish⟩ := finish_checked finished
  obtain ⟨_, _, _, _, binding, returned, _⟩ :=
    MixedBlockValidation.finish_success_plans hash scope receipts result pureFinish
  have selected' : SaplingRecovery.selected result.commitments.projection = some v := by
    simpa only [MixedBlockValidation.Accepted.commitments, binding] using selected
  have response' : SaplingRecovery.responses result.receipts = [r] := by simpa only [returned] using response
  have gate := MixedBlockValidation.finish_sapling_recovery pureFinish
  have summary : r.ok = true ∧ r.recoveredOutputs = result.completion.recovered := by
    simp only [SaplingRecovery.check, selected', ite_eq_right nonempty] at gate
    split at gate
    · contradiction
    · rw [response'] at gate
      simp only at gate
      split at gate
      · next bound => exact ⟨bound.2.2.2.2.2.1, bound.2.2.2.2.2.2⟩
      · contradiction
  have localRows : LocalEntries p v scope.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery r.recoveredOutputs :=
    (checkedRows residual (checkedSelected selected response summary.1 checked)).2.2
  obtain ⟨composition, _⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, _, _, ⟨cb, cbHead, sourceFunding⟩, _⟩ := composition.original.2.2.2.2
  refine ⟨?_, summary.2, cb, cbHead, sourceFunding⟩
  intro i a found
  simpa only [MixedBlockValidation.Accepted.prepared, binding, summary.2] using localRows found

end Zcash.Validation.Historical.ConcretePedersen

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- A terminal recovery veto on the actual finished receipts (the branch
    actor's `inspect` step) is enough to recover the same pure checked
    transition as the mixed actor's preflight. The transport must itself
    enforce this veto; `validateM` with an arbitrary inspector does not. -/
theorem validateM_localPedersen {p : Interpreters} {backend : Backend Id} {c x} {ok : Checked c x}
    (success : validateM backend c x = .ok ok) (concrete : p.pedersen = tree)
    {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bounded : MixedBlockCommitments.Staged.ResourceBound plan)
    (st : ∀ req, Sha256.Batch.Truthful p.sha req (backend.sha req))
    (bt : ∀ req, Blake2b256.Batch.Truthful p.blake req (backend.blake req))
    (routes : ∀ scope, prepareM backend c x.source = .ok scope →
      let calls : Exchanges Id := backend.authorize scope x.receipts
      calls.blake = backend.blake ∧
      (∀ call req replies, calls.history call req = .ok replies → Blake2b256.Batch.Truthful p.blake [req] replies) ∧
      NoteTreeStaged.Truthful p.sinsemilla calls.note ∧ calls.sapling = ConcretePedersen.exchange)
    (postflight : ∀ scope, prepareM backend c x.source = .ok scope →
      ConcretePedersen.checkRecovery scope ok.result.receipts = .ok ()) :
    Observed p.sha p.blake p.sinsemilla tree (recorded ok) ∧
      ∃ scope, prepareM backend c x.source = .ok scope ∧
        ConcretePedersen.finish p.blake p.sinsemilla scope (backend.authorize scope x.receipts).receipts =
          .ok ok.result := by
  obtain ⟨scope, ready, done⟩ := validateM_steps success
  obtain ⟨blake, history, note, sapling⟩ := routes scope ready
  have observed := staged_observed (p := p) success planned count bounded st bt (fun s prepared => by
    obtain ⟨same, ht, nt, pe⟩ := routes s prepared
    refine ⟨same, ht, nt, ?_⟩
    rw [pe, concrete]
    exact ConcretePedersen.truthful)
  rw [concrete] at observed
  dsimp only at done
  rw [sapling, blake] at done
  have finished := MixedBlockValidation.finishM_success_truthful p.blake backend.blake bt
    _ history _ note _ ConcretePedersen.truthful _ _ _ _ _ done
  obtain ⟨_, _, _, _, _, returned, _⟩ := MixedBlockValidation.finish_success_plans p.blake scope _ ok.result finished
  have checked := postflight scope ready
  rw [returned] at checked
  exact ⟨observed, scope, ready, by simpa [ConcretePedersen.finish, checked, bind, Except.bind] using finished⟩

end Zcash.Chain.Historical.Branch
