module

public import Zcash.Validation.Historical.LocalIronwoodRecovery
public import Zcash.Validation.Historical.IronwoodRecoveryProofs
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Pools.Orchard.Recovery.LocalExecProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalIronwoodRecovery

open Zcash.Encoding.Fields Zcash.Pools.Orchard Zcash.Primitives.Historical
open Recovery.LocalExec (primitives outsideProfile)

/-- The ordered local results are certified against the original ciphertexts,
not against the agreement of a second recovery implementation. -/
inductive Rows (v : Zcash.Transaction.V6.View) : Nat → List WireV5.Action.View → List Row → Prop
  | nil : Rows v i [] []
  | cons {i a as note calls rows} :
      InCoinbase v a → (Recovery.plan (a.materialize v.bytes)).ExactTrace primitives note calls →
      Recovery.Related primitives (a.materialize v.bytes) note → Rows v (i + 1) as rows →
      Rows v i (a :: as) (⟨i, a, note, calls⟩ :: rows)

theorem Rows.length {v start as rows} (h : Rows v start as rows) : rows.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Rows.atAction {v start as rows} (h : Rows v start as rows)
    {i : Nat} {a : WireV5.Action.View} (hit : as[i]? = some a) :
    ∃ r, rows[i]? = some r ∧ r.index = start + i ∧ r.action = a ∧ InCoinbase v a ∧
      (Recovery.plan (a.materialize v.bytes)).ExactTrace primitives r.note r.calls ∧
      Recovery.Related primitives (a.materialize v.bytes) r.note := by
  induction h generalizing i a with
  | nil => simp at hit
  | @cons start first as note calls rows within trace recovered _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_, rfl, by simp, rfl, within, trace, recovered⟩
    | succ i =>
      obtain ⟨r, hr, ordinal, same, bounds, exactTrace, rel⟩ := ih (by simpa using hit)
      exact ⟨r, by simpa using hr, by omega, same, bounds, exactTrace, rel⟩

theorem runRows_sound {v start as rows} (h : runRows v start as = .ok rows) : Rows v start as rows := by
  induction as generalizing start rows with
  | nil => cases h; exact .nil
  | cons a as ih =>
    by_cases domain : InCoinbase v a
    · cases recovered : Recovery.LocalExec.recover (a.materialize v.bytes) with
      | error stop => simp [runRows, domain, recovered] at h
      | ok pair =>
        obtain ⟨note, calls⟩ := pair
        cases later : runRows v (start + 1) as with
        | error e => simp [runRows, domain, recovered, later, Except.map] at h
        | ok tail =>
          simp only [runRows, domain, not_true_eq_false, ↓reduceIte, recovered, later,
            Except.map, Except.ok.injEq] at h
          subst rows
          exact .cons domain (Recovery.LocalExec.recover_trace outsideProfile recovered)
            ((Recovery.LocalExec.recover_iff outsideProfile _ _).mp ⟨calls, recovered⟩) (ih later)
    · simp [runRows, domain] at h

structure Source (scope : MixedBlockValidation.Prepared) (job : Job) (w : Witness) : Prop where
  selected : IronwoodRecovery.selected scope.commitments.projection = some w.view
  association : Bound scope job w.view
  receipt_job : w.receipt.job = job
  receipt_ok : w.receipt.ok = true
  ordered : Rows w.view 0 w.view.ironwood.actions w.rows

theorem produce_sound {scope job w} (h : produce scope job = .ok w) : Source scope job w := by
  cases head : IronwoodRecovery.selected scope.commitments.projection with
  | none => simp [produce, head] at h
  | some v =>
    by_cases bound : Bound scope job v
    · cases ran : runRows v 0 v.ironwood.actions with
      | error e => simp [produce, head, bound, ran, Except.map] at h
      | ok rows =>
        simp only [produce, head, bound, ↓reduceIte, ran, Except.map, Except.ok.injEq] at h
        subst w
        exact ⟨head, bound, rfl, rfl, runRows_sound ran⟩
    · simp [produce, head, bound] at h

theorem Source.inventory {scope job w} (h : Source scope job w) :
    IronwoodRecovery.Inventory primitives w.view scope.prepared.block.rawSha256
      w.receipt.ironwoodRecovery w.recoveredOutputs := by
  have sameJob : w.job = job := h.receipt_job
  have digest : w.job.rawSha256 = scope.prepared.block.rawSha256 := by
    rw [sameJob, h.association.1]
    rfl
  refine ⟨by simpa [Witness.receipt] using h.ordered.length,
    by simpa [Witness.recoveredOutputs] using h.ordered.length, ?_⟩
  intro i a hit
  obtain ⟨r, indexed, ordinal, action, _, _, related⟩ := h.ordered.atAction hit
  rw [Nat.zero_add] at ordinal
  refine ⟨⟨w.job.rawSha256, w.view.branchId.toNat, r.index, r.action.span.extract w.view.bytes, r.calls,
      r.note.plaintext⟩, r.note.project r.index, r.note, ?_, ?_, digest, rfl, ordinal, ?_, related, rfl, ?_⟩
  · simp [Witness.receipt, List.getElem?_map, indexed]
  · simp [Witness.recoveredOutputs, List.getElem?_map, indexed]
  · rw [action]
  · rw [ordinal]

/-- From a prepared original block to the exact Action in the first
transaction. Both authenticated ciphertexts and all 512 memo bytes are
retained in the same occurrence certificate. -/
theorem Source.occurrence_at {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) {i : Nat} {a : WireV5.Action.View} (hit : w.view.ironwood.actions[i]? = some a) :
    ∃ (first last : Cursor) (t : Recovery.Trace) (o : RecoveredOutput) (n : Recovery.Note),
      WireV5.Action.ViewWireSpec first a last ∧ first.bytes = cursor.bytes ∧
      w.receipt.ironwoodRecovery[i]? = some t ∧ w.recoveredOutputs[i]? = some o ∧
      IronwoodRecovery.Entry primitives cursor.bytes scope.prepared.block.rawSha256 w.view.branchId.toNat i a t o n ∧
      n.plaintext.size = 564 ∧ n.memo.size = 512 ∧
      o.recipient = n.diversifier ++ n.pkd ∧ o.value = Int.ofNat n.value ∧ o.plaintextVersion = 3 := by
  have head := (IronwoodRecovery.selected_some.mp h.selected).1
  have atHead : scope.commitments.projection.view.transactions[0]? = some (.v6 w.view) := by
    simpa only [show ∀ xs : List Zcash.Transaction.Supported.View, xs[0]? = xs.head? from
      fun xs => by cases xs <;> rfl] using head
  obtain ⟨plan, txs, frame, _, _, assembled⟩ := prepared.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := by
    rw [assembled]
    exact frame
  obtain ⟨wire, bytes, _, _⟩ := framed.v6_transaction_at atHead
  obtain ⟨middle, front, _, component, _⟩ := wire.2.2
  obtain ⟨_, counted, _⟩ := component.2.2
  obtain ⟨first, last, actionWire, rawBytes, _, _, _⟩ := counted.at_index WireV5.Action.elementMinimum hit
  obtain ⟨t, o, n, traceAt, outputAt, entry⟩ := h.inventory.atAction hit
  have enc := Recovery.related_encoding entry.recovered i
  exact ⟨first, last, t, o, n, actionWire, rawBytes.trans (front.advances.2.1.trans bytes), traceAt, outputAt,
    bytes ▸ entry, enc.1, enc.2.2.2.2.2.2.1, congrArg RecoveredOutput.recipient entry.projected,
    entry.projected ▸ enc.2.2.2.2.2.2.2.2.2.1, entry.projected ▸ enc.2.2.2.2.2.2.2.2.2.2⟩

private theorem rows_refused {v start as i stop} (h : runRows v start as = .error (.note i stop)) :
    ∃ k a rows, as[k]? = some a ∧ i = start + k ∧ Rows v start (as.take k) rows ∧ InCoinbase v a ∧
      Recovery.LocalExec.recover (a.materialize v.bytes) = .error stop := by
  induction as generalizing start with
  | nil => cases h
  | cons a as ih =>
    by_cases domain : InCoinbase v a
    · cases recovered : Recovery.LocalExec.recover (a.materialize v.bytes) with
      | error e =>
        simp only [runRows, domain, not_true_eq_false, ↓reduceIte, recovered, Except.error.injEq,
          Error.note.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, a, [], rfl, by simp, .nil, domain, recovered⟩
      | ok pair =>
        obtain ⟨note, calls⟩ := pair
        cases rest : runRows v (start + 1) as with
        | ok rows => simp [runRows, domain, recovered, rest, Except.map] at h
        | error error =>
          simp only [runRows, domain, not_true_eq_false, ↓reduceIte, recovered, rest,
            Except.map, Except.error.injEq] at h
          subst error
          obtain ⟨k, bad, rows, atBad, ordinal, prefixRows, within, failed⟩ := ih rest
          exact ⟨k + 1, bad, _, by simpa using atBad, by omega,
            .cons domain (Recovery.LocalExec.recover_trace outsideProfile recovered)
              ((Recovery.LocalExec.recover_iff outsideProfile _ _).mp ⟨calls, recovered⟩) prefixRows,
            within, failed⟩
    · simp [runRows, domain] at h

/-- A note refusal is exactly the first failing original occurrence. Every
earlier row recovered, and the stopped request has only its independently
computed prefix, with no fabricated output for the failing operation. -/
theorem produce_refused {scope job i stop} (h : produce scope job = .error (.note i stop)) :
    ∃ v a rows, IronwoodRecovery.selected scope.commitments.projection = some v ∧ Bound scope job v ∧
      v.ironwood.actions[i]? = some a ∧ Rows v 0 (v.ironwood.actions.take i) rows ∧ InCoinbase v a ∧
      Recovery.LocalExec.Stops primitives (Recovery.plan (a.materialize v.bytes)) stop ∧
      (∀ n, ¬ Recovery.Related primitives (a.materialize v.bytes) n) := by
  cases head : IronwoodRecovery.selected scope.commitments.projection with
  | none => simp [produce, head] at h
  | some v =>
    by_cases bound : Bound scope job v
    · cases ran : runRows v 0 v.ironwood.actions with
      | ok rows => simp [produce, head, bound, ran, Except.map] at h
      | error error =>
        simp only [produce, head, bound, ↓reduceIte, ran, Except.map, Except.error.injEq] at h
        subst error
        obtain ⟨k, a, rows, atBad, ordinal, prefixRows, within, failed⟩ := rows_refused ran
        have eq : i = k := by simpa using ordinal
        rw [eq]
        exact ⟨v, a, rows, rfl, bound, atBad, prefixRows, within,
          Recovery.LocalExec.recover_prefix outsideProfile failed, (Recovery.LocalExec.failed failed).2 outsideProfile⟩
    · simp [produce, head, bound] at h

/-- The actual completion, not the recovery codec, checks the deployment's
amount range and required funding. Ironwood outputs are not treated as an
extra funding destination: historic main checks the existing Sapling and
transparent payouts. -/
theorem checked_payouts {scope : MixedBlockValidation.Prepared} {w : Witness} {completion after}
    (installed : acceptPrepared scope.prepared completion = .ok after)
    (paid : completion.ironwoodRecovered = w.recoveredOutputs) :
    (∀ o ∈ w.recoveredOutputs, SourceMoney scope.prepared.before.profile.consensus o.value ∧ o.plaintextVersion = 3) ∧
    (∃ coinbase, scope.prepared.block.transactions.head? = some coinbase ∧
      SourceFundingSatisfied scope.prepared.before.profile.consensus
        (scope.prepared.before.height + 1) scope.prepared.totalSubsidy coinbase completion.recovered) := by
  obtain ⟨_, _, _, _, _, _, _, funding, _, _, _, _, _, _, _, _, _, _, amounts, _⟩ :=
    acceptPrepared_success_completion_rules _ _ _ installed
  exact ⟨paid ▸ amounts, funding⟩

/-- The receipt fold reads the first associated Ironwood recovery row even
when unrelated receipts and locally produced results surround it. -/
theorem folded_projection {prepared jobs receipts sigops completion}
    (folded : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    completion.ironwoodRecovered =
      ((receipts.find? (fun r => r.job.kind == .ironwoodCoinbaseRecovery)).map (·.recoveredOutputs)).getD [] := by
  induction jobs generalizing receipts sigops completion with
  | nil =>
    cases receipts with
    | nil =>
      change completion = _ at folded
      subst completion
      rfl
    | cons _ _ => contradiction
  | cons j jobs ih =>
    cases receipts with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨shape, tail, later, update⟩ := folded
      have assoc := shape.1.1
      by_cases selected : j.kind = .ironwoodCoinbaseRecovery
      · simp only [selected] at update
        rw [update]
        simp only [List.find?, assoc, selected]
        rfl
      · have retained : completion.ironwoodRecovered = tail.ironwoodRecovered := by
          cases kind : j.kind <;> simp only [kind] at update selected
          all_goals first
          | exact False.elim (selected trivial)
          | rw [update]
          | obtain ⟨_, _, _, _, eq⟩ := update; rw [eq]
          | obtain ⟨_, _, eq⟩ := update; rw [eq]
        rw [retained, ih later]
        have other : (r.job.kind == .ironwoodCoinbaseRecovery) = false := by
          rw [assoc]
          cases kind : j.kind <;> first | exact False.elim (selected kind) | rfl
        simp [List.find?, other]

/-- The projected outputs installed and checked by the existing completion
came from this local witness; all unrelated completion checks remain in force. -/
theorem checked_local_payouts {scope : MixedBlockValidation.Prepared} {w : Witness}
    {jobs receipts completion after}
    (folded : SourceReceiptCompletion scope.prepared jobs receipts 0 completion)
    (localRow : receipts.find? (fun r => r.job.kind == .ironwoodCoinbaseRecovery) = some w.receipt)
    (installed : acceptPrepared scope.prepared completion = .ok after) :
    (∀ o ∈ w.recoveredOutputs, SourceMoney scope.prepared.before.profile.consensus o.value ∧ o.plaintextVersion = 3) ∧
    (∃ coinbase, scope.prepared.block.transactions.head? = some coinbase ∧
      SourceFundingSatisfied scope.prepared.before.profile.consensus
        (scope.prepared.before.height + 1) scope.prepared.totalSubsidy coinbase completion.recovered) := by
  have same := folded_projection folded
  rw [localRow] at same
  exact checked_payouts installed same

end Zcash.Validation.Historical.LocalIronwoodRecovery
