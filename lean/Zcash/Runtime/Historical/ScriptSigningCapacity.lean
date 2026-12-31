module

import all Init.System.ST
public import Zcash.Runtime.Historical.ScriptBlakeSchedule
public import Zcash.Runtime.Historical.ScriptBackendExchange
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.ScriptSigningOrdinals
public import Zcash.Validation.Historical.ScriptSigningTreeSizes
public import Zcash.Validation.Historical.ScriptExecutionExec
public import Zcash.Validation.Historical.UtxoProvenanceProofs
public import Zcash.Validation.Historical.AdmissionSpec
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Pools.Transparent.Script.VM.EventBounds

@[expose] public section

namespace Zcash.Runtime.Historical.ScriptSigningCapacity

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Validation.Historical
open Zcash.Pools.Transparent.Script
open Zcash.Transaction.SignatureDigest
open Zcash.Transaction.Digest.V5.Staged
open ScriptBlakeSchedule ScriptSigningSizes ScriptSigningTreeSizes

/-- The arithmetic bound must be on the actual paired identity, not merely
on each of its two coordinates considered as uint64s. -/
theorem signing_request_bound {input ordinal : Nat} (i : input ≤ 2000000) (o : ordinal < 1200000) :
    ScriptDigest.signingRequest input ordinal < 2 ^ 64 := by
  have p := Nat.pow_le_pow_left (show input + ordinal ≤ 3200000 by omega) 2
  unfold ScriptDigest.signingRequest
  omega

private theorem scope_fits (tx : ScriptDigest.TxView) {job occurrence input ordinal : Nat}
    (j : job < 2 ^ 64) (occ : occurrence < 2 ^ 64) (i : input ≤ 2000000) (o : ordinal < 1200000) :
    ScopeFits (ScriptDigest.signingScope job occurrence input ordinal tx) := by
  refine ⟨j, occ, show input < 2 ^ 64 by omega, decide_eq_true (signing_request_bound i o), ?_⟩
  cases tx <;> rfl

private theorem v3_plan_widths {v : Zcash.Transaction.V3.View} {ctx : Context} {planned : Plan}
    (wire : Zcash.Transaction.V3.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000)
    {input code amount} (target : ctx.target = .transparent input code amount) (width : code.size ≤ 10000)
    (built : V3.plan v ctx = .ok planned) : ZipWidths planned := by
  unfold V3.plan at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  split at built
  · contradiction
  · split at built
    · contradiction
    · cases built
      exact ⟨fun row mem => Nat.lt_of_le_of_lt (v3_components ctx wire bytes row mem) (by decide),
        fun ds bytes built => Nat.lt_of_le_of_lt (v3_final target width built) (by decide)⟩

private theorem v4_plan_widths {v : Zcash.Transaction.V4.View} {ctx : Context} {planned : Plan}
    (wire : Zcash.Transaction.V4.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000)
    {input code amount} (target : ctx.target = .transparent input code amount) (width : code.size ≤ 10000)
    (built : V4.plan v ctx = .ok planned) : ZipWidths planned := by
  unfold V4.plan at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  split at built
  · contradiction
  · split at built
    · contradiction
    · cases built
      exact ⟨fun row mem => Nat.lt_of_le_of_lt (v4_components ctx wire bytes row mem) (by decide),
        fun ds bytes built => Nat.lt_of_le_of_lt (v4_final target width built) (by decide)⟩

private theorem zip_source {tx : ScriptDigest.TxView} {previous input trial view ctx}
    (wire : tx.Wire) (raw : tx.bytes.size ≤ 2000000)
    {inp} (selected : tx.supported.inputs[input]? = some inp)
    (program : trial.candidate.site.program.size ≤ 10000)
    (chosen : ScriptDigest.plan tx previous input trial = .ok (.zip view ctx)) :
    input ≤ 2000000 ∧ ctx.targetIndex = input ∧
      ∀ p, ScriptZip.plan view ctx = .ok p → ZipWidths p := by
  cases tx with
  | sprout v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases coinAt : previous[input]? with
      | none => simp [coinAt] at chosen
      | some coin =>
        cases made : Sprout.preimage v (ScriptDigest.target 0 input trial coin) <;>
          simp [coinAt, made, Except.map, Except.mapError] at chosen
  | v5 v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases made : V5.tree v (ScriptDigest.context previous input trial) <;>
        simp [made, Except.map, Except.mapError] at chosen
  | v6 v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases made : V6.tree v (ScriptDigest.context previous input trial) <;>
        simp [made, Except.map, Except.mapError] at chosen
  | zip v branch =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases coinAt : previous[input]? with
      | none => simp [coinAt] at chosen
      | some coin =>
        simp only [coinAt, Except.ok.injEq, ScriptDigest.Plan.zip.injEq] at chosen
        obtain ⟨rfl, rfl⟩ := chosen
        have index := (List.getElem?_eq_some_iff.mp selected).1
        cases v with
        | v3 v =>
          have count := (v3_counts wire raw).1
          refine ⟨by change input < v.inputs.length at index; omega, rfl, fun p built => ?_⟩
          cases made : V3.plan v (ScriptDigest.target branch input trial coin) with
          | error e => simp [ScriptZip.plan, made, Except.mapError] at built
          | ok plan =>
            simp only [ScriptZip.plan, made, Except.mapError, Except.ok.injEq] at built
            subst p
            exact v3_plan_widths wire raw rfl program made
        | v4 v =>
          have count := (v4_counts wire raw).1
          refine ⟨by change input < v.inputs.length at index; omega, rfl, fun p built => ?_⟩
          cases made : V4.plan v (ScriptDigest.target branch input trial coin) with
          | error e => simp [ScriptZip.plan, made, Except.mapError] at built
          | ok plan =>
            simp only [ScriptZip.plan, made, Except.mapError, Except.ok.injEq] at built
            subst p
            exact v4_plan_widths wire raw rfl program made

private theorem previous_scripts {previous : List Output} (sized : ∀ o ∈ previous, o.scriptPubKey.size ≤ 10000)
    (input : Nat) (trial : VM.Trial) :
    ∀ o ∈ (ScriptDigest.context previous input trial).previousOutputs, o.scriptPubKey.size ≤ 10000 := by
  intro o member
  obtain ⟨source, found, rfl⟩ := List.mem_map.mp member
  exact sized source found

private theorem modern_source {tx : ScriptDigest.TxView} {previous input trial node}
    (wire : tx.Wire) (raw : tx.bytes.size ≤ 2000000)
    {inp} (selected : tx.supported.inputs[input]? = some inp)
    (prior : ∀ o ∈ previous, o.scriptPubKey.size ≤ 10000)
    (chosen : ScriptDigest.plan tx previous input trial = .ok (.modern node)) :
    input ≤ 2000000 ∧ required node < 2 ^ 64 := by
  have index := (List.getElem?_eq_some_iff.mp selected).1
  cases tx with
  | sprout v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases coinAt : previous[input]? with
      | none => simp [coinAt] at chosen
      | some coin =>
        by_cases width : trial.candidate.site.program.size ≤ 10000
        · cases made : Sprout.preimage v (ScriptDigest.target 0 input trial coin) <;>
            simp [coinAt, width, made, Except.map, Except.mapError] at chosen
        · simp [coinAt, width] at chosen
  | zip v branch =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · cases coinAt : previous[input]? <;> simp [coinAt] at chosen
  | v5 v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · let ctx := ScriptDigest.context previous input trial
      cases tree : V5.tree v ctx with
      | error e => simp [ctx, tree, Except.map, Except.mapError] at chosen
      | ok root =>
        have original : V5.tree v (ScriptDigest.context previous input trial) = .ok root := tree
        simp only [original, Except.map, Except.mapError, Except.ok.injEq, ScriptDigest.Plan.modern.injEq] at chosen
        subst node
        have i := (v5_counts wire raw).1
        change input < v.inputs.length at index
        have checked : V5.checkContext v ctx = .ok () := by
          cases check : V5.checkContext v ctx with
          | error e => simp [V5.tree, check, bind, Except.bind] at tree
          | ok u => cases u; rfl
        have valid := (V5.checkContext_valid_iff v ctx).mp checked
        have length : ctx.previousOutputs.length = v.inputs.length := valid.2.2.2.2.1
        exact ⟨by omega, v5_required wire raw (length.symm ▸ i) (previous_scripts prior input trial) tree⟩
  | v6 v =>
    simp only [ScriptDigest.plan] at chosen
    split at chosen
    · contradiction
    · let ctx := ScriptDigest.context previous input trial
      cases tree : V6.tree v ctx with
      | error e => simp [ctx, tree, Except.map, Except.mapError] at chosen
      | ok root =>
        have original : V6.tree v (ScriptDigest.context previous input trial) = .ok root := tree
        simp only [original, Except.map, Except.mapError, Except.ok.injEq, ScriptDigest.Plan.modern.injEq] at chosen
        subst node
        have i := (v6_counts wire raw).1
        change input < v.inputs.length at index
        have checked : V6.checkContext v ctx = .ok () := by
          cases check : V6.checkContext v ctx with
          | error e => simp [V6.tree, check, bind, Except.bind] at tree
          | ok u => cases u; rfl
        have valid := (V6.checkContext_valid_iff v ctx).mp checked
        have length : ctx.previousOutputs.length = v.inputs.length := valid.2.2.2.2.1
        exact ⟨by omega, v6_required wire raw (length.symm ▸ i) (previous_scripts prior input trial) tree⟩

/-- Source binding for a reached verify. Builds and runs the actual historical
signing planner with its exact tag, selected source input and ordinal. Only
legal native batches may invoke the service; the resulting bytes match the
same signing planner evaluated with the ideal ordered replies. -/
theorem message_reached {ε σ : Type} (hash : Interpretation) (answer : List Request → List Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (answer requests))
    (exchange : List Request → EST ε σ (List Reply)) {idle : ST.Internal.Void σ → Prop}
    (provider : ExchangeReady answer exchange idle) {tx : ScriptDigest.TxView} {previous input occurrence ordinal trial digest verdict}
    (wire : tx.Wire) (raw : tx.bytes.size ≤ 2000000)
    {inp events result} {coin : Output} (selected : tx.supported.inputs[input]? = some inp)
    (run : VM.Evaluation (ScriptExecution.context tx input inp) (inp.scriptSig.extract tx.bytes)
      coin.scriptPubKey events result)
    (site : events[ordinal]? = some (.verify trial digest verdict))
    (prior : ∀ o ∈ previous, o.scriptPubKey.size ≤ 10000)
    {job} (jobBound : job < 2 ^ 64) (occurrenceBound : occurrence < 2 ^ 64) {w} (ready : idle w) :
    ∃ t, ScriptDigest.messageM exchange job occurrence tx previous input ordinal trial w =
      .ok (ScriptDigest.messageM (m := Id) answer job occurrence tx previous input ordinal trial) t ∧ idle t := by
  have o := ScriptSigningOrdinals.event_ordinal run site
  obtain ⟨⟨program, _, _, _⟩, _, _, _, _, _, _, _⟩ := run.verify_shape (List.mem_of_getElem? site)
  cases chosen : ScriptDigest.plan tx previous input trial with
  | error e => exact ⟨w, by simp only [ScriptDigest.messageM, chosen]; rfl, ready⟩
  | ok selectedPlan =>
    cases selectedPlan with
    | sprout bytes => exact ⟨w, by simp only [ScriptDigest.messageM, chosen]; rfl, ready⟩
    | zip view ctx =>
      obtain ⟨i, index, width⟩ := zip_source wire raw selected program chosen
      cases planned : ScriptZip.plan view ctx with
      | error error => exact ⟨w, by simp only [ScriptDigest.messageM, chosen, ScriptZip.digestM, planned]; rfl, ready⟩
      | ok plan =>
        obtain ⟨t, finished, stillReady⟩ := run_zip (view := view)
          answer exchange provider jobBound occurrenceBound
          (signing_request_bound i o) (by rw [index]; omega) (width plan planned) ready
        exact ⟨t, by simp only [ScriptDigest.messageM, chosen, ScriptZip.digestM, planned,
          bind, EST.bind, finished, pure, EST.pure], stillReady⟩
    | modern node =>
      obtain ⟨i, storage⟩ := modern_source wire raw selected prior chosen
      obtain ⟨t, finished, stillReady⟩ := run_selected hash answer truth exchange provider
        (scope_fits tx jobBound occurrenceBound i o) storage ready
      refine ⟨t, ?_, stillReady⟩
      rw [ScriptDigest.messageM_modern_complete hash answer truth job occurrence tx previous input ordinal trial chosen]
      simp only [ScriptDigest.messageM_modern exchange job occurrence tx previous input ordinal trial chosen,
        bind, EST.bind, finished, pure, EST.pure]
      rfl

/-- Recover the entire earlier output, never a truncation of the currently
executed script. The other branch is a live origin in the retained parent. -/
theorem selected_previous_scripts {initial state block prepared} {ordinal : Nat} {previous : List Output}
    (source : UtxoProvenance.PreparedTrace initial state block prepared)
    (selected : prepared.scriptContexts[ordinal]? = some previous)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output) :
    ∀ o ∈ previous, o.scriptPubKey.size ≤ 10000 := by
  obtain ⟨_, origins, _, context, rfl⟩ := source.contextAt selected
  intro o member
  obtain ⟨origin, hit, rfl⟩ := List.mem_map.mp member
  obtain earlier | ⟨_, _, _, _, created⟩ := context.live_origin hit
  · exact (parent origin earlier).1
  · obtain ⟨_, output, _, _, eligible, rfl⟩ := created
    exact eligible.1

/-- The accepted wire grammar recovers the same selected view, within the
original block's backing extent, and a representable occurrence number. -/
theorem selected_extent {sha hash raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx) :
    tx.Wire ∧ tx.bytes.size ≤ 2000000 ∧ j.txIndex < 2 ^ 64 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  have original : (BlockProjection.originalBlockBytes plan.view) = raw := by
    simpa [ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq frame
  have size := shape.1
  change (BlockProjection.originalBlockBytes plan.view).size ≤ 2000000 at size
  rw [original] at size
  have count := Zcash.Encoding.Fields.CompactSize64Spec_value_range frame.count
  unfold ScriptExecution.selected at selected
  split at selected
  · change (plan.view.transactions[j.txIndex]?).map (ScriptDigest.TxView.ofView prepared.era) = some tx at selected
    cases hit : plan.view.transactions[j.txIndex]? with
    | none => simp [hit] at selected
    | some row =>
      obtain ⟨wire, backing, _, _⟩ := frame.transaction_at hit
      simp only [hit, Option.map_some, Option.some.injEq] at selected
      subst tx
      refine ⟨by simpa only [ScriptDigest.TxView.Wire, ScriptDigest.TxView.supported_ofView] using wire,
        ?_, ?_⟩
      · simpa only [ScriptDigest.TxView.bytes, ScriptDigest.TxView.supported_ofView, backing] using size
      · have idx := (List.getElem?_eq_some_iff.mp hit).1
        unfold Zcash.Encoding.Fields.maxCompactSize64 at count
        omega
  · contradiction

/-- Native (`concrete = false`) Script signing, at the exact selected block
occurrence/input/event of `ScriptTrace`. The only storage policy inherited
from the parent is the source spendable-output invariant. -/
theorem selected_message {ε σ : Type} {sha hash raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (context : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    {inp input events result} {coin : Output} (inputSite : tx.supported.inputs[input]? = some inp)
    (run : VM.Evaluation (ScriptExecution.context tx input inp) (inp.scriptSig.extract tx.bytes)
      coin.scriptPubKey events result)
    {ordinal trial digest verdict} (site : events[ordinal]? = some (.verify trial digest verdict))
    (answer : List Request → List Reply) (truth : ∀ requests, Batch.Truthful hash requests (answer requests))
    (exchange : List Request → EST ε σ (List Reply)) {idle : ST.Internal.Void σ → Prop}
    (provider : ExchangeReady answer exchange idle) {job} (jobBound : job < 2 ^ 64) {w} (ready : idle w) :
    ∃ t, ScriptDigest.messageM exchange job j.txIndex tx j.previousOutputs input ordinal trial w =
      .ok (ScriptDigest.messageM (m := Id) answer job j.txIndex tx j.previousOutputs input ordinal trial) t ∧ idle t := by
  obtain ⟨wire, raw, occurrenceBound⟩ := selected_extent source shape selected
  exact message_reached hash answer truth exchange provider wire raw inputSite run site
    (selected_previous_scripts resolved context parent) jobBound occurrenceBound ready

/-- Compose the actual historical producer with the native BLAKE backend.
The service assumption is on each delivered frame or incremental piece,
not on a completed signing request or a successful transcript. -/
theorem native_message {backend : ScriptBackend.Backend} (provider : ScriptBackend.BlakeProvider backend)
    {sha raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    {initial} (resolved : UtxoProvenance.PreparedTrace initial prepared.before projection.block prepared)
    (context : prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (parent : ∀ origin, UtxoProvenance.Live initial origin → SourceSpendable origin.coin.output)
    {inp input events result} {coin : Output} (inputSite : tx.supported.inputs[input]? = some inp)
    (run : VM.Evaluation (ScriptExecution.context tx input inp) (inp.scriptSig.extract tx.bytes)
      coin.scriptPubKey events result)
    {ordinal trial digest verdict} (site : events[ordinal]? = some (.verify trial digest verdict))
    {job} (jobBound : job < 2 ^ 64) {w} (ready : provider.idle w) :
    ∃ t, ScriptDigest.messageM backend.blake job j.txIndex tx j.previousOutputs input ordinal trial w =
      .ok (ScriptDigest.messageM (m := Id) ConcreteBlake.exchange
        job j.txIndex tx j.previousOutputs input ordinal trial) t ∧ provider.idle t :=
  selected_message source shape selected resolved context parent inputSite run site
    ConcreteBlake.exchange ConcreteBlake.exchange_truth backend.blake
    (fun _ fits _ ready => ScriptBackend.blake_complete provider fits ready) jobBound ready

end Zcash.Runtime.Historical.ScriptSigningCapacity
