module

import all Init.System.ST
import all Init.Control.Except
import all Zcash.Transaction.Digest.V5.StagedProofs
import all Zcash.Transaction.SignatureDigest.V4.Proofs
import all Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.Historical.BranchIO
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
    {previous : List Zcash.Validation.Historical.Output} {node limit}
    (bound : v.inputs.length ≤ limit)
    (built : V5.tree v (V5SignatureDigest.shieldedContext previous) = .ok node) :
    (V5SignatureDigest.shieldedContext previous).previousOutputs.length ≤ limit := by
  have checked : V5.checkContext v (V5SignatureDigest.shieldedContext previous) = .ok () := by
    cases check : V5.checkContext v (V5SignatureDigest.shieldedContext previous) with
    | error e => simp [V5.tree, check, bind, Except.bind] at built
    | ok u => cases u; rfl
  have valid := (V5.checkContext_valid_iff v _).mp checked
  change (if V5.isCoinbase v then _ = [] else _ = v.inputs.length ∧ _) at valid
  split at valid
  · simp [valid]
  · rw [valid.1]; exact bound

private theorem count6 {v : Zcash.Transaction.V6.View}
    {previous : List Zcash.Validation.Historical.Output} {node limit}
    (bound : v.inputs.length ≤ limit)
    (built : V6.tree v (V6SignatureDigest.shieldedContext previous) = .ok node) :
    (V6SignatureDigest.shieldedContext previous).previousOutputs.length ≤ limit := by
  have checked : V6.checkContext v (V6SignatureDigest.shieldedContext previous) = .ok () := by
    cases check : V6.checkContext v (V6SignatureDigest.shieldedContext previous) with
    | error e => simp [V6.tree, check, bind, Except.bind] at built
    | ok u => cases u; rfl
  have valid := (V6.checkContext_valid_iff v _).mp checked
  change (if V6.isCoinbase v then _ = [] else _ = v.inputs.length ∧ _) at valid
  split at valid
  · simp [valid]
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

/-- Budget the widest relevant leaf without constructing a maximal block or
an enormous preimage. A transparent input needs at least 41 wire bytes.
Its resolved spendable script contributes at most 10,003 bytes, including
its own CompactSize prefix. This gives a 487,946,340 byte ceiling before
subtracting the unavoidable header, coinbase and Sapling framing. -/
theorem modern_script_preimage {sha raw projection prepared node}
    {site : SaplingAuthorization.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    (built : SaplingAuthorization.signingTree site = .ok node) :
    (V5.scriptPubKeysMessage (V5SignatureDigest.shieldedContext site.job.previousOutputs).previousOutputs).size
      ≤ 10003 * (2000000 / 41) := by
  obtain ⟨bytes, _, _⟩ := extent block shape original.original
  let ctx := V5SignatureDigest.shieldedContext site.job.previousOutputs
  have prior := scripts (ScriptSigningCapacity.selected_previous_scripts resolved original.context parent)
  have count : ctx.previousOutputs.length ≤ 2000000 / 41 := by
    cases transaction : site.transaction with
    | v5 v =>
      have wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next := by
        simpa [transaction, ActionAuthorization.TxView.Wire] using original.wire
      have raw : v.cursor.bytes.size ≤ 2000000 := by
        simpa only [transaction, ActionAuthorization.TxView.supported, Zcash.Transaction.Supported.View.cursor] using bytes
      have after := wire.advances.1.2
      have remaining : v.cursor.remaining ≤ 2000000 := by unfold Cursor.remaining; omega
      have success : (V5.tree v ctx).mapError (fun _ => SaplingAuthorization.Error.message) = .ok node := by
        simpa only [SaplingAuthorization.signingTree, transaction] using built
      cases tree : V5.tree v ctx with
      | error e => simp [tree, Except.mapError] at success
      | ok root =>
        exact count5 (Nat.le_trans wire.defaultBudgetAdequate.1 (Nat.div_le_div_right remaining)) tree
    | v6 v =>
      have wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next := by
        simpa [transaction, ActionAuthorization.TxView.Wire] using original.wire
      have raw : v.cursor.bytes.size ≤ 2000000 := by
        simpa only [transaction, ActionAuthorization.TxView.supported, Zcash.Transaction.Supported.View.cursor] using bytes
      have after := wire.advances.1.2
      have remaining : v.cursor.remaining ≤ 2000000 := by unfold Cursor.remaining; omega
      let v6ctx := V6SignatureDigest.shieldedContext site.job.previousOutputs
      have success : (V6.tree v v6ctx).mapError (fun _ => SaplingAuthorization.Error.message) = .ok node := by
        simpa only [SaplingAuthorization.signingTree, transaction] using built
      change v6ctx.previousOutputs.length ≤ _
      cases tree : V6.tree v v6ctx with
      | error e => simp [tree, Except.mapError] at success
      | ok root =>
        exact count6 (Nat.le_trans wire.defaultBudgetAdequate.1.1 (Nat.div_le_div_right remaining)) tree
  have step (out : ByteArray) (o : V5.SpentOutput) (member : o ∈ ctx.previousOutputs) :
      (appendVarBytes out o.scriptPubKey).size ≤ out.size + 10003 := by
    have script := prior o member
    have framing : compactSizeWidth o.scriptPubKey.size ≤ 3 := by
      simp only [compactSizeWidth, ite_eq_left (show o.scriptPubKey.size ≤ 65535 by omega)]
      split <;> decide
    rw [appendVarBytes_size]
    omega
  unfold V5.scriptPubKeysMessage varBytesVector
  let init := ByteArray.emptyWithCapacity (varBytesVectorWidth ctx.previousOutputs (·.scriptPubKey))
  have width := ScriptSigningSizes.fold_bytes _ 10003 ctx.previousOutputs step init
  exact Nat.le_trans (by simpa only [show init.size = 0 from rfl, Nat.zero_add] using width)
    (Nat.mul_le_mul_left 10003 count)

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

open BranchProbe
open Zcash.Runtime.SignatureDigest (versionInScope OrdinaryFits)

private theorem v4_stages {site : SaplingV4.Occurrence} {plan}
    (built : V4.plan site.transaction site.context = .ok plan) :
    ∀ row ∈ plan.componentMessages, Zcash.Runtime.SignatureDigest.v4Stage row.1 = true := by
  obtain ⟨_, rfl⟩ := (V4.plan_ok_iff _ _ _).mp built
  apply List.all_eq_true.mp
  have acp : V3.anyoneCanPay site.context.rawHashType = false := by
    change V3.anyoneCanPay 1 = false
    decide
  simp only [V4.canonicalPlan, V4.componentMessages, acp,
    show V3.isNone site.context.rawHashType = false from rfl,
    show V3.isSingle site.context.rawHashType = false from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp only [List.all_append, List.all_cons, List.all_nil, Zcash.Runtime.SignatureDigest.v4Stage,
    Bool.and_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases active : V4.outputsActive site.transaction site.context = true
    · rw [if_pos active]
      cases V4.selectedOutputMessage site.transaction site.context <;> rfl
    · rw [if_neg active]
      rfl
  all_goals split <;> rfl

def v4Rows (job : Nat) (site : SaplingV4.Occurrence) (plan : Plan) : List Batch.Request :=
  ScriptZip.componentRequests job site.job.txIndex SaplingV4.signingRequest (.v4 site.transaction) site.context plan

def v4Final (job : Nat) (site : SaplingV4.Occurrence) (plan : Plan) (message : ByteArray) : Batch.Request :=
  ScriptZip.finalRequest job site.job.txIndex SaplingV4.signingRequest (.v4 site.transaction) site.context plan message

private theorem v4_rows_guard {job} {site : SaplingV4.Occurrence} {plan}
    (jobBound : job < 2 ^ 64) (occurrenceBound : site.job.txIndex < 2 ^ 64)
    (built : V4.plan site.transaction site.context = .ok plan)
    (count : plan.componentMessages.length ≤ 6)
    (total : (plan.componentMessages.map (fun entry => entry.2.2.size)).sum ≤ Zcash.Types.maxBlockBytes) :
    saplingPartition (v4Rows job site plan) = false ∧
      (∀ r ∈ v4Rows job site plan, ScriptBackend.BlakeFits r ∧ versionInScope r = true ∧
        r.signingRequest = some 3) := by
  have sizes : ((v4Rows job site plan).map (fun r => r.input.size)).sum ≤ Zcash.Types.maxBlockBytes := by
    simpa [v4Rows, ScriptZip.componentRequests, Staged.componentRequests, Batch.plan,
      Batch.request, ScriptZip.scopeRequest, List.map_map, Function.comp_def] using total
  have count' : (v4Rows job site plan).length ≤ 6 := by
    simpa [v4Rows, ScriptZip.componentRequests, Staged.componentRequests, Batch.plan] using count
  refine ⟨saplingPartition_of_budget sizes count' (by decide) (by decide), ?_⟩
  intro r member
  have bound : r.input.size ≤ ((v4Rows job site plan).map (fun r => r.input.size)).sum :=
    ScriptBackend.mem_le_sum (List.mem_map_of_mem member)
  have small := Nat.le_trans bound sizes
  obtain ⟨base, baseMem, rfl⟩ := List.mem_map.mp member
  obtain ⟨row, found, rfl⟩ := List.mem_map.mp baseMem
  have stage := v4_stages built row found
  refine ⟨⟨Nat.lt_of_le_of_lt small (by decide), jobBound, occurrenceBound, show 0 < 2 ^ 64 by decide,
    rfl, rfl⟩, ?_, rfl⟩
  exact stage

private theorem v4_final_guard {job} {site : SaplingV4.Occurrence} {plan}
    (jobBound : job < 2 ^ 64) (occurrenceBound : site.job.txIndex < 2 ^ 64)
    (within : Staged.WithinLimit Model.hash plan) {message}
    (built : plan.finalMessage (plan.componentMessages.map (fun row => Model.hash row.2.1 row.2.2)) = some message) :
    saplingPartition [v4Final job site plan message] = false ∧
      ScriptBackend.BlakeFits (v4Final job site plan message) ∧
      versionInScope (v4Final job site plan message) = true := by
  have payload := within.2
  rw [built] at payload
  change message.size ≤ Batch.maxInputBytes at payload
  have size : (v4Final job site plan message).input.size = message.size := rfl
  exact ⟨saplingPartition_of_budget (by simpa only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, size] using payload) (Nat.le_refl 1)
      (Nat.le_refl Batch.maxInputBytes) (by decide),
    ⟨by rw [size]; exact Nat.lt_of_le_of_lt payload (by decide),
      jobBound, occurrenceBound, show 0 < 2 ^ 64 by decide, rfl, rfl⟩, rfl⟩

/-- The selected ZIP 243 plan's two physical calls stay on the one-shot
adapter. The component count and payload are charged jointly, and the final
call uses only the slots obtained from truthful component replies. -/
theorem v4_ordinary_frontiers {sha raw projection prepared job plan} {site : SaplingV4.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    (jobBound : job < 2 ^ 64) (built : V4.plan site.transaction site.context = .ok plan) :
    saplingPartition (v4Rows job site plan) = false ∧ OrdinaryFits (v4Rows job site plan) ∧
    ∀ message, plan.finalMessage (plan.componentMessages.map (fun row => Model.hash row.2.1 row.2.2)) = some message →
      saplingPartition [v4Final job site plan message] = false ∧ OrdinaryFits [v4Final job site plan message] := by
  obtain ⟨_, width, occurrence⟩ := extent block shape original.indexed
  obtain ⟨count, total⟩ := V4.plan_noInputAll_components original.wire built
  obtain ⟨oneShot, rows⟩ := v4_rows_guard jobBound occurrence built count (Nat.le_trans total width)
  refine ⟨oneShot, ordinaryFits_of_partition oneShot (fun r mem => (rows r mem).1)
    (fun r mem => (rows r mem).2.1), ?_⟩
  intro message reached
  obtain ⟨oneShot, fits, version⟩ := v4_final_guard jobBound occurrence (v4_within block shape original built) reached
  exact ⟨oneShot, ordinaryFits_of_partition oneShot
    (fun r mem => (List.mem_singleton.mp mem).symm ▸ fits)
    (fun r mem => (List.mem_singleton.mp mem).symm ▸ version)⟩

open Zcash.Transaction.Digest.V5.Staged in
private theorem modern_layer_version {scope : Scope}
    (version : scope.version = none ∨ scope.version = some 6) (work : Work) :
    ∀ r ∈ (work.layer scope).requests, versionInScope r = true := by
  intro r member
  obtain ⟨stage, person, eq⟩ := layer_coordinates scope work r member
  rw [eq]
  rcases version with h | h <;> simp [Scope.request, versionInScope, h]

open Zcash.Transaction.Digest.V5.Staged in
private theorem signingScope_version (job : Nat) (site : SaplingAuthorization.Occurrence) :
    (SaplingAuthorization.signingScope job site).version = none ∨
    (SaplingAuthorization.signingScope job site).version = some 6 := by
  cases h : site.transaction <;> simp [SaplingAuthorization.signingScope, h]

open Zcash.Transaction.Digest.V5.Staged in
/-- Every unpartitioned frontier reached by a selected V5 or V6 signing
scope is admitted by the same one-shot adapter the dispatcher invokes. -/
theorem modern_ordinary_frontier {job site} {work : Work} {limit : Nat}
    (coords : ScopeFits (SaplingAuthorization.signingScope job site))
    (fit : work.Fits limit) (storage : limit < 2 ^ 64)
    (oneShot : saplingPartition (work.layer (SaplingAuthorization.signingScope job site)).requests = false) :
    OrdinaryFits (work.layer (SaplingAuthorization.signingScope job site)).requests :=
  ordinaryFits_of_partition oneShot (layer_fits Model.hash coords fit storage)
    (modern_layer_version (signingScope_version job site) work)

private theorem header_ordinary {r : Batch.Request} (width : r.input.size = 20)
    (legal : ScriptBackend.BlakeFits r) (version : versionInScope r = true) : OrdinaryFits [r] := by
  have budget : saplingPartition [r] = false := saplingPartition_of_budget
    (bytes := 20) (count := 1) (by simp [width]) (Nat.le_refl 1) (by decide) (by decide)
  exact ordinaryFits_of_partition budget
    (fun x mem => (List.mem_singleton.mp mem).symm ▸ legal)
    (fun x mem => (List.mem_singleton.mp mem).symm ▸ version)

-- The real opening header requests share a stage name, but only V6 carries
-- an explicit wire version. Neither is excluded by the one-shot adapter.
open Zcash.Transaction.Digest.V5 Zcash.Transaction.Digest.V5.Staged in
example (v : Zcash.Transaction.V5.View) (transparent : Node)
    (site : SaplingAuthorization.Occurrence) (source : site.transaction = .v5 v)
    (occurrence : site.job.txIndex < 2 ^ 64) :
    let scope := SaplingAuthorization.signingScope 0 site
    let r := scope.request .v5Header (domain "ZTxIdHeadersHash") (message (headerMessage v) [] .empty)
    ((compile (V5.signatureRoot v transparent)).layer scope).requests.head? = some r ∧
      r.version = none ∧ OrdinaryFits [r] := by
  dsimp only
  refine ⟨rfl, by simp [SaplingAuthorization.signingScope, Scope.request, source], ?_⟩
  have width : (message (headerMessage v) [] .empty).size = 20 := by
    simp [message, headerMessage_size]
  refine header_ordinary width ⟨?_, ?_, occurrence, ?_, rfl, ?_⟩ ?_
  · change (message (headerMessage v) [] .empty).size < 2 ^ 64
    rw [width]; decide
  · exact (by decide : 0 < 2 ^ 64)
  · exact (by decide : 0 < 2 ^ 64)
  · simp [SaplingAuthorization.signingScope, Scope.request, source]
  · simp [SaplingAuthorization.signingScope, Scope.request, source, versionInScope]

open Zcash.Transaction.Digest.V5 Zcash.Transaction.Digest.V5.Staged in
example (v : Zcash.Transaction.V6.View) (transparent : Node)
    (site : SaplingAuthorization.Occurrence) (source : site.transaction = .v6 v)
    (occurrence : site.job.txIndex < 2 ^ 64) :
    let scope := SaplingAuthorization.signingScope 0 site
    let r := scope.request .v5Header (domain "ZTxIdHeadersHash")
      (message (Zcash.Transaction.Digest.V6.headerMessage v) [] .empty)
    ((compile (V6.signatureRoot v transparent)).layer scope).requests.head? = some r ∧
      r.version = some 6 ∧ OrdinaryFits [r] := by
  dsimp only
  refine ⟨rfl, by simp [SaplingAuthorization.signingScope, Scope.request, source], ?_⟩
  have width : (message (Zcash.Transaction.Digest.V6.headerMessage v) [] .empty).size = 20 := by
    simp [message, Zcash.Transaction.Digest.V6.headerMessage_size]
  refine header_ordinary width ⟨?_, ?_, occurrence, ?_, rfl, ?_⟩ ?_
  · change (message (Zcash.Transaction.Digest.V6.headerMessage v) [] .empty).size < 2 ^ 64
    rw [width]; decide
  · exact (by decide : 0 < 2 ^ 64)
  · exact (by decide : 0 < 2 ^ 64)
  · simp [SaplingAuthorization.signingScope, Scope.request, source]
  · simp [SaplingAuthorization.signingScope, Scope.request, source, versionInScope]

open Zcash.Transaction.Digest.V5.Staged in
private theorem native_work {p trace live} (provider : SaplingNativeProvider p trace live)
    (mode : p.localHash = false) {scope : Scope} (coordinates : ScopeFits scope)
    (signing : scope.signingRequest = some 3) (version : scope.version = none ∨ scope.version = some 6)
    {limit : Nat} (storage : limit < 2 ^ 64)
    (fuel : Nat) (work : Work) (enough : work.weight ≤ fuel) (fits : work.Fits limit) {w} (ready : live w) :
    ∃ t, (runWorkM (blakeExchange p trace) scope limit fuel work).run w =
      .ok (.ok (.ok (work.eval Model.hash))) t ∧ live t := by
  induction fuel generalizing work w with
  | zero =>
    cases work with
    | done => exact ⟨w, rfl, ready⟩
    | hash => simp [Work.weight] at enough
  | succ fuel ih =>
    cases work with
    | done => exact ⟨w, rfl, ready⟩
    | hash stage person leading children suffix =>
      let work := Work.hash stage person leading children suffix
      obtain ⟨remaining, fill, value, weight, progress, fitted⟩ := layer_correct Model.hash scope limit work
      obtain ⟨messages, nextFits⟩ := fitted fits
      have positive : 0 < (work.layer scope).requests.length := progress (by simp [work, Work.weight])
      have fewer : remaining.weight ≤ fuel := by change work.weight ≤ fuel + 1 at enough; omega
      have planned := Batch.planWithin_ok (work.layer scope).requests messages
      have legal := layer_fits Model.hash coordinates fits storage
      have abi := modern_layer_version version work
      have consumed := fill []
      simp only [List.append_nil] at consumed
      cases req : (work.layer scope).requests with
      | nil => simp [req] at positive
      | cons head tail =>
        obtain ⟨_, _, headBound⟩ := layer_coordinates scope work head (by simp [req])
        have site : saplingDigestBatch (head :: tail) = true := by
          have tag : head.signingRequest = scope.signingRequest :=
            congrArg Batch.Request.signingRequest headBound
          simp [saplingDigestBatch, tag, signing]
        rw [req] at legal consumed abi
        obtain ⟨middle, delivered, nextReady⟩ := provider.exchange mode site legal abi ready
        obtain ⟨t, finished, stillReady⟩ := ih remaining fewer nextFits nextReady
        refine ⟨t, ?_, stillReady⟩
        change (runWorkM (blakeExchange p trace) scope limit (fuel + 1) work).run w = _
        unfold runWorkM
        dsimp only
        rw [planned, req]
        change EST.bind (blakeExchange p trace (head :: tail)).run (ExceptT.bindCont _) w = _
        simp only [EST.bind, delivered, ExceptT.bindCont,
          Batch.check_truthful (ConcreteBlake.exchange_truth (head :: tail))]
        rw [show (work.layer scope).fill ((head :: tail).map (fun r : Batch.Request =>
          Model.hash r.personalization r.input)) = some (remaining, []) from consumed]
        rw [value] at finished
        exact finished

/-- The selected source tree runs through the actual native dispatcher.
Ordinary and streamed frontiers may alternate; only the reached physical
provider services and process availability are assumed. -/
theorem native_tree {p trace live} (provider : SaplingNativeProvider p trace live) (mode : p.localHash = false)
    {sha raw projection prepared job node} {site : SaplingAuthorization.Occurrence}
    (block : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block) (original : site.Original prepared projection raw)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    (jobBound : job < 2 ^ 64) (built : SaplingAuthorization.signingTree site = .ok node)
    {w} (ready : live w) :
    ∃ t, (Zcash.Transaction.Digest.V5.Staged.runSelectedM (blakeExchange p trace)
        (SaplingAuthorization.signingScope job site) node).run w = .ok (.ok (.ok (node.eval Model.hash))) t ∧ live t := by
  open Zcash.Transaction.Digest.V5.Staged in
  obtain ⟨coords, storage⟩ := modern_extent block shape original resolved parent jobBound built
  have signing : (SaplingAuthorization.signingScope job site).signingRequest = some 3 := by
    cases site.transaction <;> rfl
  obtain ⟨t, ran, idle⟩ := native_work provider mode coords signing (signingScope_version job site) storage _ (compile node)
    (Nat.le_refl _) (within_required node) ready
  exact ⟨t, by simpa only [runSelectedM, required, compile_eval] using ran, idle⟩

end Zcash.Runtime.Historical.SaplingDigestCapacity
