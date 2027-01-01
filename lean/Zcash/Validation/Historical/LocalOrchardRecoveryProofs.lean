module

public import Zcash.Validation.Historical.LocalOrchardRecovery
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Pools.Orchard.Recovery.V2Proofs
public import Zcash.Block.Supported.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalOrchardRecovery

open Zcash.Encoding.Fields Zcash.Pools.Orchard Zcash.Primitives.Historical
open Zcash.Upgrades.Historical
open Zcash.Network.Historical (activeAt)

private theorem selected_head {projection v} (h : selected projection = some v) :
    projection.view.transactions[0]? = some (.v5 v) ∧ v.orchard.actions ≠ [] ∧ v.orchard.tail.isSome = true := by
  cases hs : projection.view.transactions with
  | nil => simp [selected, hs] at h
  | cons first rest =>
    cases first <;> simp [selected, hs] at h
    case v5 view =>
      cases empty : view.orchard.actions <;> cases absent : view.orchard.tail <;>
        simp [empty, absent] at h
      subst v
      simp [empty, absent]

/-- Ordered, total coverage of the original physical Action list, with no
condition on the value (a dummy remains an occurrence to recover). -/
inductive Rows (v : Zcash.Transaction.V5.View) : Nat → List WireV5.Action.View → List Row → Prop
  | nil : Rows v i [] []
  | cons {i a as note calls rows} :
      InCoinbase v a → Recovery.V2.ExactTrace Recovery.V2.primitives (a.materialize v.bytes) note calls →
      Recovery.V2.Related Recovery.V2.primitives (a.materialize v.bytes) note → Rows v (i + 1) as rows →
      Rows v i (a :: as) (⟨i, a, note, calls⟩ :: rows)

theorem Rows.length {v start as rows} (h : Rows v start as rows) : rows.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Rows.atAction {v start as rows} (h : Rows v start as rows)
    {i : Nat} {a : WireV5.Action.View} (hit : as[i]? = some a) :
    ∃ r, rows[i]? = some r ∧ r.index = start + i ∧ r.action = a ∧ InCoinbase v a ∧
      Recovery.V2.ExactTrace Recovery.V2.primitives (a.materialize v.bytes) r.note r.calls ∧
      Recovery.V2.Related Recovery.V2.primitives (a.materialize v.bytes) r.note := by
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
    · cases recovered : Recovery.V2.recover (a.materialize v.bytes) with
      | error stop => simp [runRows, domain, recovered] at h
      | ok pair =>
        obtain ⟨note, calls⟩ := pair
        cases later : runRows v (start + 1) as with
        | error e => simp [runRows, domain, recovered, later, Except.map] at h
        | ok tail =>
          simp only [runRows, domain, not_true_eq_false, ↓reduceIte, recovered, later,
            Except.map, Except.ok.injEq] at h
          subst rows
          exact .cons domain (Recovery.V2.recover_trace recovered) (Recovery.V2.recover_sound recovered) (ih later)
    · simp [runRows, domain] at h

/-- A successful producer binds the exact job (including raw digest), the
original transaction view and all independently authenticated notes. -/
structure Source (scope : MixedBlockValidation.Prepared) (job : Job) (w : Witness) : Prop where
  selected : selected scope.commitments.projection = some w.view
  association : Bound scope job w.view
  receipt_job : w.receipt.job = job
  receipt_ok : w.receipt.ok = true
  ordered : Rows w.view 0 w.view.orchard.actions w.rows

theorem produce_sound {scope job w} (h : produce scope job = .ok w) : Source scope job w := by
  cases head : selected scope.commitments.projection with
  | none => simp [produce, head] at h
  | some v =>
    by_cases bound : Bound scope job v
    · cases ran : runRows v 0 v.orchard.actions with
      | error e => simp [produce, head, bound, ran, Except.map] at h
      | ok rows =>
        simp only [produce, head, bound, ↓reduceIte, ran, Except.map, Except.ok.injEq] at h
        subst w
        exact ⟨head, bound, rfl, rfl, runRows_sound ran⟩
    · simp [produce, head, bound] at h

/-- Source-to-success assumes the association and existence of a V2 recovery
under the fixed primitive interpretation for every original Action. It does
not assume that the historical producer or any receipt checker succeeds. -/
def InputSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ v, selected scope.commitments.projection = some v ∧ Bound scope job v ∧
    ∀ a ∈ v.orchard.actions, InCoinbase v a ∧
      ∃ n, Recovery.V2.Related Recovery.V2.primitives (a.materialize v.bytes) n

private theorem runRows_complete {v start as}
    (valid : ∀ a ∈ as, InCoinbase v a ∧ ∃ n, Recovery.V2.Related Recovery.V2.primitives (a.materialize v.bytes) n) :
    ∃ rows, runRows v start as = .ok rows := by
  induction as generalizing start with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨within, n, related⟩ := valid a (List.mem_cons_self ..)
    obtain ⟨calls, recovered⟩ := (Recovery.V2.recover_iff _ _).mpr related
    obtain ⟨rows, rest⟩ := ih (start := start + 1) (fun a h => valid a (List.mem_cons_of_mem _ h))
    exact ⟨⟨start, a, n, calls⟩ :: rows, by simp [runRows, within, recovered, rest, Except.map]⟩

theorem produce_complete {scope job} (input : InputSource scope job) :
    ∃ w, produce scope job = .ok w := by
  obtain ⟨v, head, bound, valid⟩ := input
  obtain ⟨rows, ran⟩ := runRows_complete (start := 0) valid
  exact ⟨⟨job, v, rows⟩, by simp [produce, head, bound, ran, Except.map]⟩

private theorem Rows.receipt_data {v start as rows} (h : Rows v start as rows) :
    consecutiveRecoveredIndices start (rows.map fun r => r.note.project r.index) = true ∧
    (rows.map fun r => r.note.project r.index).all (fun output => output.recipient.size = 43 &&
      0 ≤ output.value && output.value < 2 ^ 64 && output.plaintextVersion < 256) = true := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons start a as note calls rows within trace related _ ih =>
    obtain ⟨_, div, pkd, value, _, _, version⟩ := Recovery.V2.related_encoding related
    have shape : (decide ((note.project start).recipient.size = 43) &&
        decide (0 ≤ (note.project start).value) && decide ((note.project start).value < 2 ^ 64) &&
        decide ((note.project start).plaintextVersion < 256)) = true := by
      have value' : note.value < 18446744073709551616 := value
      simp [Recovery.Note.project, div, pkd, version, value']
    exact ⟨by
      change (decide (start = start) && _) = true
      simp only [decide_true, Bool.true_and, ih.1],
      by simp only [List.map_cons, List.all_cons, shape, ih.2, Bool.and_self]⟩

theorem Source.receipt_shape {scope job w} (source : Source scope job w) :
    successfulReceiptFor scope.prepared job w.receipt = true := by
  have atZero : job.txIndex = 0 := by rw [source.association.expected]; rfl
  have kind : job.kind = .orchardCoinbaseRecovery := by rw [source.association.expected]; rfl
  obtain ⟨indices, all⟩ := source.ordered.receipt_data
  have count := source.ordered.length
  have association : w.job = job := source.receipt_job
  have agreement := source.association.coinbase
  cases txs : scope.prepared.block.transactions with
  | nil => simp [txs] at agreement
  | cons tx rest =>
    simp [txs] at agreement
    simp [successfulReceiptFor, Witness.receipt, Witness.recoveredOutputs, noModernTrees, zeroCryptoCounts,
      association, atZero, kind, txs, count, agreement.2, indices]
    simpa using all

theorem Source.receipt_cardinality {scope job w} (source : Source scope job w) :
    w.receipt.recoveredOutputs.length = w.view.orchard.actions.length ∧
      w.receipt.orchardPlaintexts.length = w.view.orchard.actions.length := by
  simpa [Witness.receipt, Witness.recoveredOutputs] using And.intro source.ordered.length source.ordered.length

/-- Orchard proof revision is read from the same era that allowed recovery.
Recovering V2 does not certify proofs or choose an Action verifier revision. -/
theorem Source.eligible_revision {scope job w} (source : Source scope job w) :
    (scope.prepared.era = .nu5 ∨ scope.prepared.era = .nu6 ∨ scope.prepared.era = .nu6_1) ∧
      scope.prepared.era.orchardCircuit = some .insecurePreNu62 ∨
    scope.prepared.era = .nu6_2 ∧ scope.prepared.era.orchardCircuit = some .fixedPostNu62 := by
  have active := source.association.active
  have cutoff := source.association.beforeCutoff
  cases era : scope.prepared.era <;> simp [era, Era.hasOrchard, Era.hasIronwood, Era.orchardCircuit] at active cutoff ⊢

/-- Read the actual original transaction ordinal and full V5 wire grammar
from checked preparation, not from an encoded copy of the witness. -/
theorem Source.original {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) :
    scope.commitments.projection.view.transactions[0]? = some (.v5 w.view) ∧
      Zcash.Transaction.V5.ViewWireSpec w.view.cursor w.view w.view.next ∧ w.view.bytes = cursor.bytes ∧
      w.view.span.Within scope.commitments.projection.view.span ∧
      job.rawSha256 = scope.commitments.projection.block.rawSha256 ∧
      w.view.branchId.toNat = branchId scope.prepared.era := by
  have atHead := (selected_head h.selected).1
  obtain ⟨plan, txs, frame, _, _, assembled⟩ := prepared.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := by
    rw [assembled]
    exact frame
  obtain ⟨wire, bytes, _, within⟩ := framed.v5_transaction_at atHead
  exact ⟨atHead, wire, bytes, within, by rw [h.association.expected]; exact congrArg Block.rawSha256 prepared.binding.2.1,
    h.association.branch⟩

private theorem v5_head {sha blake i plans txs v}
    (source : MixedBlockProjection.TransactionSource sha blake i plans txs)
    (head : (plans.map MixedBlockProjection.PlannedTransaction.view)[0]? = some (.v5 v)) :
    ∃ tx, txs.head? = some tx ∧ tx.orchard = (V5Projection.fields v).orchardBundle ∧
      V5Projection.DTOAdmission (V5Projection.fields v) := by
  cases source with
  | nil => simp at head
  | @preV5 _ view domain _ _ _ _ _ _ _ =>
    cases view <;> first | contradiction | simp [MixedBlockProjection.PlannedTransaction.view] at head
  | @v5 _ view admission _ _ tx _ _ _ _ fields _ =>
    have same : view = v := by simpa [MixedBlockProjection.PlannedTransaction.view] using head
    subst view
    exact ⟨tx, rfl, by rw [fields]; rfl, admission⟩
  | v6 => simp [MixedBlockProjection.PlannedTransaction.view] at head

/-- The original V5 tail supplies exactly the admitted DTO's Orchard fields;
in particular its reserved bits are absent and its spend flag is clear. The
fixed proof-byte check still belongs to admission, not note recovery. -/
theorem Source.original_coinbase {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) :
    ∃ tx tail, scope.prepared.block.transactions.head? = some tx ∧
      SourceCoinbaseShape tx ∧ SourceCoinbaseBundles scope.prepared.era tx ∧
      SourceTransactionContext state.profile.consensus (state.height + 1) tx ∧
      tx.orchard = (V5Projection.fields w.view).orchardBundle ∧ w.view.orchard.tail = some tail ∧
      tail.flags.toNat < 4 ∧ V5Projection.OrchardFlags.enableSpends tail.flags = false := by
  obtain ⟨atHead, nonempty, present⟩ := selected_head h.selected
  obtain ⟨plan, txs, frame, framed, txSource, assembled⟩ := prepared.commitments.projection
  have headPlan : (plan.transactions.map MixedBlockProjection.PlannedTransaction.view)[0]? = some (.v5 w.view) := by
    rw [framed]
    rwa [assembled] at atHead
  obtain ⟨tx, original, pool, admission⟩ := v5_head txSource headPlan
  obtain ⟨cb, rest, first, shape, _, rules, _⟩ := prepared.admission.coinbase
  have dto : scope.commitments.projection.block.transactions.head? = some tx := by
    rw [assembled]
    exact original
  have same : tx = cb := by
    apply Option.some.inj
    rw [← dto, first]
    rfl
  subst cb
  have context := prepared.admission.transactionContexts tx (by rw [first]; simp)
  have noSpends := rules.2.2.2.1
  cases turn : w.view.orchard.tail with
  | none => simp [turn] at present
  | some tail =>
    refine ⟨tx, tail, by rw [prepared.binding.2.1]; exact dto, shape, rules, context, pool, rfl,
      admission.orchardFlags tail turn, ?_⟩
    simpa [pool, V5Projection.Body.orchardBundle, V5Projection.fields, turn, Historical.hasInputs, nonempty]
      using noSpends

/-- At the selected fixed-proof boundary the size check applies to this
exact serialized V5 Orchard proof; recovery itself remains V2. -/
theorem Source.fixed_proof_length {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) (fixed : activeAt state.profile.consensus.activations.nu6_2 (state.height + 1) = true) :
    w.view.orchard.proofLength = Historical.canonicalProofLength w.view.orchard.actions.length := by
  obtain ⟨tx, tail, _, _, _, context, pool, tailAt, _, _⟩ := h.original_coinbase prepared
  have length := context.1 fixed
  simpa [pool, V5Projection.Body.orchardBundle, V5Projection.fields, tailAt, WireV5.View.proofLength,
    Historical.SourceCanonicalProofLength, Historical.SourceProofLength, Historical.canonicalProofLength] using length

/-- The recovery job commits to the checked fingerprint of the original
source interval, not to the transaction ID or a plaintext-derived digest. -/
theorem Source.raw_digest {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) :
    job.rawSha256.displayHex = MixedBlockProjection.rawDigestHex
      (sha (cursor.bytes.extract cursor.position cursor.limit)) := by
  obtain ⟨_, _, _, _, digest, _⟩ := h.original prepared
  have fingerprint := prepared.commitments.projection.fingerprint_representation
  obtain ⟨plan, txs, frame, _, _, assembled⟩ := prepared.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := by rw [assembled]; exact frame
  rw [digest, fingerprint.2, BlockProjection.originalBlockBytes_eq framed]

/-- The selected slot's full plaintext, complete memo, recipient and value
are bound to the exact original V5 Action and to the same output ordinal. -/
theorem Source.occurrence_at {sha blake state cursor receivedAt scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (h : Source scope job w) {i : Nat} {a : WireV5.Action.View} (hit : w.view.orchard.actions[i]? = some a) :
    ∃ first last r, WireV5.Action.ViewWireSpec first a last ∧ first.bytes = cursor.bytes ∧
      w.rows[i]? = some r ∧ r.index = i ∧ r.action = a ∧ InCoinbase w.view a ∧
      Recovery.V2.ExactTrace Recovery.V2.primitives (a.materialize cursor.bytes) r.note r.calls ∧
      Recovery.V2.Related Recovery.V2.primitives (a.materialize cursor.bytes) r.note ∧
      w.recoveredOutputs[i]? = some (r.note.project i) ∧
      w.receipt.orchardPlaintexts[i]? = some r.note.plaintext ∧
      r.note.plaintext.size = 564 ∧ r.note.memo.size = 512 ∧ (r.note.project i).plaintextVersion = 2 := by
  obtain ⟨_, wire, bytes, _, _, _⟩ := h.original prepared
  obtain ⟨_, _, _, envelopeEnd, envelope, version, body⟩ := wire
  obtain ⟨branchEnd, lockEnd, expiryEnd, inputsEnd, outputsEnd, orchardStart,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  obtain ⟨_, _, _, counted, _⟩ := orchard
  obtain ⟨first, last, actionWire, rawBytes, _, _, _⟩ := counted.at_index WireV5.Action.elementMinimum hit
  have frontBytes : orchardStart.bytes = w.view.bytes := by
    have branchBytes := (Zcash.Transaction.V5.wordConsumes branch).bytes_eq.trans envelope.advances.2.1
    have lockBytes := (Zcash.Transaction.V5.wordConsumes lock).bytes_eq.trans branchBytes
    have expiryBytes := (Zcash.Transaction.V5.wordConsumes expiry).bytes_eq.trans lockBytes
    have inputBytes := (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans expiryBytes
    have outputBytes := (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans inputBytes
    exact sapling.advances.2.1.trans outputBytes
  obtain ⟨r, indexed, ordinal, action, within, trace, related⟩ := h.ordered.atAction hit
  rw [Nat.zero_add] at ordinal
  obtain ⟨full, _, _, _, _, memo, _⟩ := Recovery.V2.related_encoding related
  refine ⟨first, last, r, actionWire, rawBytes.trans (frontBytes.trans bytes), indexed, ordinal, action, within,
    bytes ▸ trace, bytes ▸ related, ?_, ?_, full, memo, Recovery.V2.related_project_version related i⟩
  · simp [Witness.recoveredOutputs, List.getElem?_map, indexed, ordinal]
  · simp [Witness.receipt, List.getElem?_map, indexed]

private theorem rows_refused {v start as i stop} (h : runRows v start as = .error (.note i stop)) :
    ∃ k a rows, as[k]? = some a ∧ i = start + k ∧ Rows v start (as.take k) rows ∧ InCoinbase v a ∧
      Recovery.V2.recover (a.materialize v.bytes) = .error stop := by
  induction as generalizing start with
  | nil => cases h
  | cons a as ih =>
    by_cases domain : InCoinbase v a
    · cases recovered : Recovery.V2.recover (a.materialize v.bytes) with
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
            .cons domain (Recovery.V2.recover_trace recovered) (Recovery.V2.recover_sound recovered) prefixRows,
            within, failed⟩
    · simp [runRows, domain] at h

/-- A bad ciphertext after valid earlier recoveries is still a full refusal,
with the first failing original ordinal and no accepted prefix. -/
theorem produce_refused {scope job i stop} (h : produce scope job = .error (.note i stop)) :
    ∃ v a rows, selected scope.commitments.projection = some v ∧ Bound scope job v ∧
      v.orchard.actions[i]? = some a ∧ Rows v 0 (v.orchard.actions.take i) rows ∧ InCoinbase v a ∧
      Recovery.V2.recover (a.materialize v.bytes) = .error stop ∧
      (∀ n, ¬ Recovery.V2.Related Recovery.V2.primitives (a.materialize v.bytes) n) := by
  cases head : selected scope.commitments.projection with
  | none => simp [produce, head] at h
  | some v =>
    by_cases bound : Bound scope job v
    · cases ran : runRows v 0 v.orchard.actions with
      | ok rows => simp [produce, head, bound, ran, Except.map] at h
      | error error =>
        simp only [produce, head, bound, ↓reduceIte, ran, Except.map, Except.error.injEq] at h
        subst error
        obtain ⟨k, a, rows, atBad, ordinal, prefixRows, within, failed⟩ := rows_refused ran
        have eq : i = k := by simpa using ordinal
        rw [eq]
        refine ⟨v, a, rows, rfl, bound, atBad, prefixRows, within, failed, ?_⟩
        intro n related
        obtain ⟨calls, good⟩ := (Recovery.V2.recover_iff _ _).mpr related
        rw [failed] at good
        cases good
    · simp [produce, head, bound] at h

/-- No recovery success can cross the same era boundary that disables
coinbase Orchard actions, irrespective of how ciphertexts are constructed. -/
theorem refuse_from_nu63 {scope job} (cutoff : scope.prepared.era.hasIronwood = true) :
    produce scope job = .error .source := by
  cases sel : selected scope.commitments.projection with
  | none => simp [produce, sel]
  | some v =>
    have no : ¬ Bound scope job v := fun h => by
      have impossible := h.beforeCutoff
      simp [cutoff] at impossible
    simp [produce, sel, no]

end Zcash.Validation.Historical.LocalOrchardRecovery
