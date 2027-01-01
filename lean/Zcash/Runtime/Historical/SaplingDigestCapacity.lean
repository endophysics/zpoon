module

import all Init.System.ST
public import Zcash.Runtime.Historical.ScriptSigningCapacity
public import Zcash.Validation.Historical.SaplingOwnership
public import Zcash.Validation.Historical.SaplingCheckProofs
public import Zcash.Validation.Historical.SaplingV4CheckProofs
public import Zcash.Transaction.SignatureDigest.V4.Capacity

@[expose] public section

namespace Zcash.Runtime.Historical.SaplingDigestCapacity

open Zcash.Encoding.Fields Zcash.Primitives.Blake2b256 Zcash.Validation.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Transaction.Digest.V5.Staged (Scope required)
open ScriptBlakeSchedule ScriptSigningTreeSizes

private theorem extent {sha hash raw projection i tx}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (hit : projection.view.transactions[i]? = some tx) :
    tx.cursor.bytes.size ≤ 2000000 ∧ tx.span.length ≤ Zcash.Types.maxBlockBytes ∧ i < 2 ^ 64 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  have original : (BlockProjection.originalBlockBytes plan.view) = raw := by
    simpa [ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq frame
  have size := shape.1
  change (BlockProjection.originalBlockBytes plan.view).size ≤ 2000000 at size
  rw [original] at size
  obtain ⟨_, backing, _, inside⟩ := frame.transaction_at hit
  have count := CompactSize64Spec_value_range frame.count
  have index : i < plan.view.transactions.length := (List.getElem?_eq_some_iff.mp hit).1
  have stop : plan.view.span.stop = raw.size := frame.2.2.1
  refine ⟨backing ▸ size, ?_, ?_⟩
  · have endBound := inside.2
    change tx.span.stop ≤ plan.view.span.stop at endBound
    rw [stop] at endBound
    change tx.span.stop - tx.span.start ≤ 2000000
    omega
  · unfold maxCompactSize64 at count
    omega

private theorem scripts {previous : List Zcash.Validation.Historical.Output}
    (prior : ∀ o ∈ previous, o.scriptPubKey.size ≤ 10000) :
    ∀ o ∈ (V5SignatureDigest.shieldedContext previous).previousOutputs, o.scriptPubKey.size ≤ 10000 := by
  intro o member
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp member
  exact prior p mem

private theorem count5 {v : Zcash.Transaction.V5.View}
    {previous : List Zcash.Validation.Historical.Output} {node}
    (bound : v.inputs.length ≤ 2000000)
    (built : V5.tree v (V5SignatureDigest.shieldedContext previous) = .ok node) :
    (V5SignatureDigest.shieldedContext previous).previousOutputs.length ≤ 2000000 := by
  have checked : V5.checkContext v (V5SignatureDigest.shieldedContext previous) = .ok () := by
    cases check : V5.checkContext v (V5SignatureDigest.shieldedContext previous) with
    | error e => simp [V5.tree, check, bind, Except.bind] at built
    | ok u => cases u; rfl
  have valid := (V5.checkContext_valid_iff v _).mp checked
  change (if V5.isCoinbase v then _ = [] else _ = v.inputs.length ∧ _) at valid
  split at valid
  · rw [valid]; decide
  · rw [valid.1]; exact bound

private theorem count6 {v : Zcash.Transaction.V6.View}
    {previous : List Zcash.Validation.Historical.Output} {node}
    (bound : v.inputs.length ≤ 2000000)
    (built : V6.tree v (V6SignatureDigest.shieldedContext previous) = .ok node) :
    (V6SignatureDigest.shieldedContext previous).previousOutputs.length ≤ 2000000 := by
  have checked : V6.checkContext v (V6SignatureDigest.shieldedContext previous) = .ok () := by
    cases check : V6.checkContext v (V6SignatureDigest.shieldedContext previous) with
    | error e => simp [V6.tree, check, bind, Except.bind] at built
    | ok u => cases u; rfl
  have valid := (V6.checkContext_valid_iff v _).mp checked
  change (if V6.isCoinbase v then _ = [] else _ = v.inputs.length ∧ _) at valid
  split at valid
  · rw [valid]; decide
  · rw [valid.1]; exact bound

/-- The selected ZIP 244/229 frontier has a finite physical extent. The
current block bounds the original fields and counts, while the actual
retained parent bounds the separately framed script carried by each input.
No fixed per-message bound is made on the resulting parent aggregation. -/
theorem modern_extent {sha raw projection prepared job node} {site : SaplingAuthorization.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    (jobBound : job < 2 ^ 64) (built : SaplingAuthorization.signingTree site = .ok node) :
    ScopeFits (SaplingAuthorization.signingScope job site) ∧ required node < 2 ^ 64 := by
  obtain ⟨bytes, _, occurrence⟩ := extent block shape original.original
  have prior := ScriptSigningCapacity.selected_previous_scripts resolved original.context parent
  refine ⟨⟨jobBound, occurrence, show 0 < 2 ^ 64 by decide,
    show (some 3 : Option Nat).all (· < 2 ^ 64) = true by decide, ?_⟩, ?_⟩
  · unfold SaplingAuthorization.signingScope
    cases site.transaction <;> rfl
  · let previous := site.job.previousOutputs
    cases transaction : site.transaction with
    | v5 v =>
      have wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next := by
        simpa [transaction, ActionAuthorization.TxView.Wire] using original.wire
      have raw : v.bytes.size ≤ 2000000 := by
        change v.cursor.bytes.size ≤ 2000000
        simpa only [transaction, ActionAuthorization.TxView.supported, Zcash.Transaction.Supported.View.cursor] using bytes
      cases h : V5.tree v (V5SignatureDigest.shieldedContext previous) with
      | error e => simp [SaplingAuthorization.signingTree, transaction, previous, h, Except.mapError] at built
      | ok root =>
        simp only [SaplingAuthorization.signingTree, transaction, ← show previous = site.job.previousOutputs from rfl,
          h, Except.mapError, Except.ok.injEq] at built
        subst node
        exact v5_required wire raw (count5 (v5_counts wire raw).1 h) (scripts prior) h
    | v6 v =>
      have wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next := by
        simpa [transaction, ActionAuthorization.TxView.Wire] using original.wire
      have raw : v.bytes.size ≤ 2000000 := by
        change v.cursor.bytes.size ≤ 2000000
        simpa only [transaction, ActionAuthorization.TxView.supported, Zcash.Transaction.Supported.View.cursor] using bytes
      cases h : V6.tree v (V6SignatureDigest.shieldedContext previous) with
      | error e => simp [SaplingAuthorization.signingTree, transaction, previous, h, Except.mapError] at built
      | ok root =>
        simp only [SaplingAuthorization.signingTree, transaction, ← show previous = site.job.previousOutputs from rfl,
          h, Except.mapError, Except.ok.injEq] at built
        subst node
        exact v6_required wire raw (count6 (v6_counts wire raw).1 h) (scripts prior) h

/-- The ordinary V4 Sapling digest has no previous-output serialization.
The ZIP 243 proof covers every repeated component word and the final slots. -/
theorem v4_within {sha raw projection prepared plan} {site : SaplingV4.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    (built : V4.plan site.transaction site.context = .ok plan) :
    Staged.WithinLimit Model.hash plan :=
  V4.plan_noInputAll_within Model.hash original.wire
    (extent block shape original.indexed).2.1 built

/-- The V4 component batch also has a total source footprint, before
the two hex digits per byte and the per-row framing/echo overhead. -/
theorem v4_components {sha raw projection prepared plan} {site : SaplingV4.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    (built : V4.plan site.transaction site.context = .ok plan) :
    plan.componentMessages.length ≤ 6 ∧
      (plan.componentMessages.map (fun entry => entry.2.2.size)).sum ≤ Zcash.Types.maxBlockBytes := by
  obtain ⟨count, payload⟩ := V4.plan_noInputAll_components original.wire built
  exact ⟨count, Nat.le_trans payload (extent block shape original.indexed).2.1⟩

/-- One complete native realization of the same selected modern schedule.
The transport contract is only for the existing physical frame or piece,
not for a supplied digest, receipt result, or preimage limit. -/
theorem native_tree {backend : ScriptBackend.Backend} (provider : ScriptBackend.BlakeProvider backend)
    {sha raw projection prepared job node} {site : SaplingAuthorization.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    (jobBound : job < 2 ^ 64) (built : SaplingAuthorization.signingTree site = .ok node)
    {w} (ready : provider.idle w) :
    ∃ t, Zcash.Transaction.Digest.V5.Staged.runSelectedM backend.blake
        (SaplingAuthorization.signingScope job site) node w = .ok (.ok (node.eval Model.hash)) t ∧
      provider.idle t := by
  obtain ⟨coords, storage⟩ := modern_extent block shape original resolved parent jobBound built
  exact run_selected Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth backend.blake
    (fun _ fits _ ready => ScriptBackend.blake_complete provider fits ready) coords storage ready

end Zcash.Runtime.Historical.SaplingDigestCapacity
