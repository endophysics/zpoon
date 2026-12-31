module

import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Experimental.NU8.Resources.HistoricalSigning
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Validation.Historical.AdmissionSpec
public import Zcash.Pools.Transparent.Script.VM.EventBounds
public import Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.NU8ScriptDigestCapacity
public import Zcash.Runtime.NU8HistoricalScriptContexts
public import Zcash.Experimental.NU8.Resources.ScriptCoordinates

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalScriptCapacity

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Experimental.NU8.Resources.HistoricalSigning
open Zcash.Runtime.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Validation.Historical

/-- The extra double-SHA demand in the pre-Overwinter prefix is not a VM
stack operand. Bound the exact rewritten transaction instead, with its one
executed script and original output and JoinSplit records. -/
theorem signing_sha {v : Zcash.Transaction.Legacy.View} {previous input trial digest prim}
    {ctx : Json} (context : ScriptBackend.ContextFits ctx)
    (wire : (ScriptDigest.TxView.sprout v).Wire) (rawSize : v.cursor.bytes.size ≤ 2000000)
    (source : ScriptDigest.DigestSpec Model.hash prim (.sprout v) previous input trial digest)
    (evaluation : VM.Evaluation c unlock lock events verdict)
    (reached : VM.Event.verify trial digest accepted ∈ events) (job occurrence ordinal : Nat) :
    ∃ bytes,
      ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job occurrence (.sprout v) previous input ordinal trial =
        .ok (.sha256d bytes) ∧
      ScriptBackend.EventFits ctx (.hash trial.candidate.site .hash256 bytes .empty) := by
  obtain ⟨suffix, coin, bytes, resolved, codeSize, preimage, _⟩ := source
  have wire : Zcash.Transaction.Legacy.ViewWireSpec v.cursor v v.next := wire
  have sourceSize : (Sprout.selectedScript (ScriptDigest.target 0 input trial coin)).size ≤ 10000 := codeSize
  have fit := sprout_preimage_fits wire rawSize sourceSize preimage
  have built := (Sprout.preimage_iff (Sprout.bounds_of_wire_script_limit wire sourceSize)).mpr preimage
  have ⟨site, _, _, _, _, _, _, _⟩ := evaluation.verify_shape reached
  obtain ⟨program, pc, ordinalBound, opcode⟩ := site
  refine ⟨bytes, ?_, ScriptBackend.hash_fits context ⟨program, by omega, by omega, opcode⟩ fit⟩
  rw [NU8ScriptDigestCapacity.historical_local_plan]
  simp [ScriptDigest.message, ScriptDigest.plan, suffix, resolved, codeSize, built, bind, Except.bind,
    pure, Except.pure, Except.map, Except.mapError]

/-- At the original selected Script transaction, use the whole-block source
grammar (not a caller-supplied preimage limit) to recover both exact legacy
wire and complete backing size. The historical block shape already proves
the 2 MB source bound. -/
theorem selected_sprout_source {sha raw projection prepared j v}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some (.sprout v)) :
    Zcash.Transaction.Legacy.ViewWireSpec v.cursor v v.next ∧ v.cursor.bytes.size ≤ 2000000 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  have original : (BlockProjection.originalBlockBytes plan.view) = raw := by
    simpa [ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq frame
  have size := shape.1
  change (BlockProjection.originalBlockBytes plan.view).size ≤ 2000000 at size
  rw [original] at size
  unfold ScriptExecution.selected at selected
  split at selected
  · change (plan.view.transactions[j.txIndex]?).map (ScriptDigest.TxView.ofView prepared.era) =
      some (.sprout v) at selected
    cases hit : plan.view.transactions[j.txIndex]? with
    | none => simp [hit] at selected
    | some tx =>
      obtain ⟨wire, backing, _, _⟩ := frame.transaction_at hit
      cases tx with
      | legacy original =>
        simp only [hit, Option.map_some, ScriptDigest.TxView.ofView, Option.some.injEq,
          ScriptDigest.TxView.sprout.injEq] at selected
        subst v
        exact ⟨wire, backing ▸ size⟩
      | _ => simp [hit, ScriptDigest.TxView.ofView] at selected
  · contradiction

/-- Focused predecessor client. This is the pending extra hash made by
`ScriptTrace.answer` when the selected transaction is pre-Overwinter; the
digest producer is evaluated on the *same* resolved coins and ordinal. -/
theorem selected_sprout_sha {sha raw projection prepared j v input wire coin events prim}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some (.sprout v))
    (execution : ScriptExecution.InputSource Model.hash prim (.sprout v) j.previousOutputs input wire coin events)
    {ctx : Json} (context : ScriptBackend.ContextFits ctx)
    {ordinal trial digest accepted}
    (site : events[ordinal]? = some (.verify trial digest accepted)) (job : Nat) :
    ∃ bytes,
      ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job j.txIndex (.sprout v)
        j.previousOutputs input ordinal trial = .ok (.sha256d bytes) ∧
      ScriptBackend.FrameFits [ScriptBackend.eventWire ctx
        (.hash trial.candidate.site .hash256 bytes .empty)] := by
  obtain ⟨wire, size⟩ := selected_sprout_source source shape selected
  have reached := List.mem_of_getElem? site
  obtain ⟨bytes, exactDemand, fit⟩ := signing_sha context wire size
    (execution.message _ _ _ reached) execution.evaluated reached job j.txIndex ordinal
  exact ⟨bytes, exactDemand, ScriptBackend.event_fits_frames fit⟩

private theorem selected_occurrence_bounded {sha raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx) :
    j.txIndex < 2 ^ 64 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  have count := Zcash.Encoding.Fields.CompactSize64Spec_value_range frame.count
  unfold ScriptExecution.selected at selected
  split at selected
  · change (plan.view.transactions[j.txIndex]?).map (ScriptDigest.TxView.ofView prepared.era) = some tx at selected
    cases hit : plan.view.transactions[j.txIndex]? with
    | none => simp [hit] at selected
    | some row =>
      have index := (List.getElem?_eq_some_iff.mp hit).1
      unfold Zcash.Encoding.Fields.maxCompactSize64 at count
      omega
  · contradiction

private theorem sprout_input_bounded {v : Zcash.Transaction.Legacy.View}
    (shape : Zcash.Transaction.Legacy.ViewWireSpec v.cursor v v.next)
    {input : Nat} {w : Zcash.Transaction.Transparent.Wire.InputView}
    (selected : v.inputs[input]? = some w) : input < 2 ^ 64 := by
  have index := (List.getElem?_eq_some_iff.mp selected).1
  have count : v.inputs.length ≤ Zcash.Encoding.Fields.maxCompactSize64 := by
    cases v with
    | v1 v =>
      obtain ⟨_,_,_,_,_,_,_,_,inputs,_,_⟩ := shape
      exact inputs.length_bound
    | effectiveV2 v =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,inputs,_,_,_,_⟩ := shape
      exact inputs.length_bound
  unfold Zcash.Encoding.Fields.maxCompactSize64 at count
  omega

/-- At the pre-Overwinter ScriptTrace signing site, both the selected SHA
demand and its complete nested context fit. The public digest identity is
the branch startup's profile fingerprint, not arbitrary supplied JSON. -/
theorem prefix_sprout_sha {sha raw projection prepared j v input wire coin events prim}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some (.sprout v))
    (execution : ScriptExecution.InputSource Model.hash prim (.sprout v) j.previousOutputs input wire coin events)
    {ordinal trial digest accepted}
    (site : events[ordinal]? = some (.verify trial digest accepted))
    (job : Nat) (jobBound : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    let ctx := NU8HistoricalScriptContexts.eventContext (NU8HistoricalScriptContexts.origin j) job j.txIndex
      (ScriptExecution.version (.sprout v)) (ScriptDigest.TxView.branch (.sprout v)) input ordinal
    let ctx := ctx.setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate))
    ∃ bytes,
      ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job j.txIndex (.sprout v)
        j.previousOutputs input ordinal trial = .ok (.sha256d bytes) ∧
      ScriptBackend.FrameFits [ScriptBackend.eventWire ctx
        (.hash trial.candidate.site .hash256 bytes .empty)] := by
  obtain ⟨frame, _⟩ := selected_sprout_source source shape selected
  have origin := NU8HistoricalScriptContexts.origin_bound j height profile.property profileOwner
  have occurrence := selected_occurrence_bounded source selected
  have inputBound := sprout_input_bounded frame execution.selected
  have ordinalBound := Zcash.Experimental.NU8.Resources.ScriptCoordinates.event_ordinal execution.evaluated site
  have reached := execution.evaluated.verify_shape (List.mem_of_getElem? site)
  have versionBound : ScriptExecution.version (.sprout v) < 2 ^ 64 := by
    cases v with
    | v1 => change 1 < 2 ^ 64; decide
    | effectiveV2 => change 2 < 2 ^ 64; decide
  have branchBound : ScriptDigest.TxView.branch (.sprout v) < 2 ^ 64 := by
    change Zcash.Upgrades.Historical.branchId .sprout < 2 ^ 64
    decide
  exact selected_sprout_sha source shape selected execution
    (NU8HistoricalScriptContexts.signing_context reached origin jobBound occurrence versionBound
      branchBound inputBound ordinalBound) site job

private theorem selected_wire_branch {sha raw projection prepared j tx}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx) :
    tx.Wire ∧ tx.branch < 2 ^ 64 := by
  obtain ⟨plan, txs, frame, _, _, same⟩ := source
  subst projection
  unfold ScriptExecution.selected at selected
  split at selected
  · change (plan.view.transactions[j.txIndex]?).map (ScriptDigest.TxView.ofView prepared.era) = some tx at selected
    cases hit : plan.view.transactions[j.txIndex]? with
    | none => simp [hit] at selected
    | some row =>
      obtain ⟨source, _, _, _⟩ := frame.transaction_at hit
      simp only [hit, Option.map_some, Option.some.injEq] at selected
      subst tx
      refine ⟨by simpa only [ScriptDigest.TxView.Wire, ScriptDigest.TxView.supported_ofView] using source, ?_⟩
      cases row with
      | legacy =>
        change Zcash.Upgrades.Historical.branchId .sprout < 2 ^ 64
        decide
      | v3 | v4 =>
        change Zcash.Upgrades.Historical.branchId prepared.era < 2 ^ 64
        cases prepared.era <;> decide
      | v5 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
      | v6 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
  · contradiction

private theorem input_bounded {tx : ScriptDigest.TxView} (wire : tx.Wire)
    {input : Nat} {w : Zcash.Transaction.Transparent.Wire.InputView}
    (selected : tx.supported.inputs[input]? = some w) : input < 2 ^ 64 := by
  have index := (List.getElem?_eq_some_iff.mp selected).1
  cases tx with
  | sprout v => exact sprout_input_bounded wire selected
  | zip v branch =>
    cases v with
    | v3 v =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,inputs,_,_,_,_,_,_⟩ := wire
      have count := inputs.length_bound
      change input < v.inputs.length at index
      unfold Zcash.Encoding.Fields.maxCompactSize64 at count
      omega
    | v4 v =>
      obtain ⟨_,_,_,_,_,_,body⟩ := wire
      obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_,_,_,_,_,_,_,_⟩ := body
      have count := inputs.length_bound
      change input < v.inputs.length at index
      unfold Zcash.Encoding.Fields.maxCompactSize64 at count
      omega
  | v5 v =>
    obtain ⟨_,_,_,_,_,_,body⟩ := wire
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    have count := inputs.length_bound
    change input < v.inputs.length at index
    unfold Zcash.Encoding.Fields.maxCompactSize64 at count
    omega
  | v6 v =>
    obtain ⟨_,_,_,front,_,_,_⟩ := wire
    obtain ⟨_,_,_,_,_,body⟩ := front
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    have count := inputs.length_bound
    change input < v.common.inputs.length at index
    unfold Zcash.Encoding.Fields.maxCompactSize64 at count
    omega

private theorem version_bound (tx : ScriptDigest.TxView) : ScriptExecution.version tx < 2 ^ 64 := by
  cases tx with
  | sprout v =>
    cases v with
    | v1 => change 1 < 2 ^ 64; decide
    | effectiveV2 => change 2 < 2 ^ 64; decide
  | zip v _ =>
    cases v with
    | v3 => change 3 < 2 ^ 64; decide
    | v4 => change 4 < 2 ^ 64; decide
  | v5 => change 5 < 2 ^ 64; decide
  | v6 => change 6 < 2 ^ 64; decide

/-- All actual ordinary historical VM primitives, including false verifies
and reached calls before a failing result. At HASH160 the selected local-SHA
route can instead send the associated RIPEMD160 request on the 32-byte
intermediate at the same site. -/
def OrdinaryFits (ctx : Json) : VM.Event → Prop
  | .attempt _ => True
  | .hash site algorithm input _ =>
    ScriptBackend.EventFits ctx (.hash site algorithm input .empty) ∧
      ∀ native, ScriptSha.providerRequest (.hash site algorithm input .empty) = some native →
        ScriptBackend.EventFits ctx native
  | .verify trial digest _ => ScriptBackend.EventFits ctx (.verify trial digest false)

theorem ordinary_shape {ctx : Json} {context unlock lock events verdict e}
    (bound : ScriptBackend.ContextFits ctx)
    (run : VM.Evaluation context unlock lock events verdict) (reached : e ∈ events) :
    OrdinaryFits ctx e := by
  cases e with
  | attempt => trivial
  | hash site algorithm input output =>
    obtain ⟨⟨code,pc,ordinal,opcode⟩, bytes⟩ := run.hash_shape reached
    have location : ScriptBackend.SiteFits site := ⟨code,by omega,by omega,opcode⟩
    have fit := ScriptBackend.hash_fits (algorithm := algorithm) bound location
      (Nat.le_trans bytes (by decide : 520 ≤ Batch.maxInputBytes))
    refine ⟨fit, fun native reduced => ?_⟩
    cases algorithm with
    | ripemd160 | sha1 =>
      have same := Option.some.inj reduced
      exact same ▸ fit
    | sha256 | hash256 => cases reduced
    | hash160 =>
      let intermediate := (Zcash.Primitives.Sha256.hash input).val
      have width : intermediate.size ≤ Batch.maxInputBytes :=
        Nat.le_trans (Nat.le_of_eq (Zcash.Primitives.Sha256.hash input).property) (by decide)
      have same : VM.Event.hash site .ripemd160 intermediate .empty = native := Option.some.inj reduced
      exact same ▸ ScriptBackend.hash_fits bound location width
  | verify trial digest accepted =>
    obtain ⟨⟨code,pc,ordinal,opcode⟩, sig, key, opBytes, keyBytes, der, exactTag, width⟩ :=
      run.verify_shape reached
    exact ScriptBackend.verify_fits bound
      ⟨⟨code,by omega,by omega,opcode⟩,by omega,by omega,by omega,by omega⟩ (by omega) exactTag width

/-- This is the `ScriptTrace.answer` context for every selected historical
input. Bounds come from the original occurrence and reached VM event; no
potentially successful transport or pre-rendered size is supplied. -/
theorem prefix_ordinary_site {sha raw projection prepared j tx input wire events verdict} {coin : Output}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (selectedInput : tx.supported.inputs[input]? = some wire)
    (run : VM.Evaluation (ScriptExecution.context tx input wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) {ordinal e} (reached : events[ordinal]? = some e)
    (job : Nat) (jobBound : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    OrdinaryFits (NU8HistoricalScriptContexts.eventContext (NU8HistoricalScriptContexts.origin j) job j.txIndex
      (ScriptExecution.version tx) tx.branch input ordinal) e := by
  obtain ⟨wire, branch⟩ := selected_wire_branch source selected
  have context := NU8HistoricalScriptContexts.event_context
    (NU8HistoricalScriptContexts.origin_bound j height profile.property profileOwner)
    jobBound (selected_occurrence_bounded source selected) (version_bound tx) branch
    (input_bounded wire selectedInput)
    (Zcash.Experimental.NU8.Resources.ScriptCoordinates.event_ordinal run reached)
  exact ordinary_shape context run (List.mem_of_getElem? reached)

/-- Each typed demand fits the actual one-row native exchange, including the
echoed request, result envelope and LF. Owned turns consume the same field
and context facts without opening a native worker. -/
theorem ordinary_frames {ctx : Json} {e : VM.Event} (fit : OrdinaryFits ctx e) :
    match e with
    | .attempt _ => True
    | .hash site algorithm input _ =>
      ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.hash site algorithm input .empty)] ∧
        ∀ native, ScriptSha.providerRequest (.hash site algorithm input .empty) = some native →
          ScriptBackend.FrameFits [ScriptBackend.eventWire ctx native]
    | .verify trial digest _ =>
      ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial digest false)] := by
  cases e with
  | attempt => trivial
  | hash => exact ⟨ScriptBackend.event_fits_frames fit.1,
      fun native reduced => ScriptBackend.event_fits_frames (fit.2 native reduced)⟩
  | verify => exact ScriptBackend.event_fits_frames fit

def hashTurn (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (localSha : Bool) (context : Json) (event : VM.Event) : IO VM.Event :=
  if profile.hash.isSome then ScriptBackend.ownedFor backend profile context event
  else if localSha || profile.enabled then backend.callSha context event
  else backend.call context event

def verifyTurn (backend : ScriptBackend.Backend) (profile : ScriptLocal.Profile)
    (context : Json) (trial : VM.Trial) (digest : ByteArray) : IO VM.Event :=
  if profile.verify.isSome then ScriptBackend.ownedFor backend profile context (.verify trial digest false)
  else backend.call context (.verify trial digest false)

def captureLocal (batches : ScriptTrace.Batches)
    (requests : List Batch.Request) : IO (List Batch.Reply) := do
  let replies ← ScriptBackend.Backend.localBlake requests
  batches.modify (·.push replies)
  return replies

/-- This callback is the exact hash arm invoked by `ScriptTrace.attach`.
The two possible native frames (original and residual SHA route) are sized
before choosing a provider, and optional diagnostic retention is unchanged. -/
theorem prefix_hash_callback {sha raw projection prepared j tx input wire events verdict} {coin : Output}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (selectedInput : tx.supported.inputs[input]? = some wire)
    (run : VM.Evaluation (ScriptExecution.context tx input wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) {ordinal site algorithm bytes output}
    (reached : events[ordinal]? = some (.hash site algorithm bytes output))
    (job : Nat) (jobBound : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profileDigest : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profileDigest.val)
    (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event))
    (localSha : Bool) (hash160 : Option (IO.Ref (Array VM.Event))) (profile : ScriptLocal.Profile) :
    let origin := NU8HistoricalScriptContexts.origin j
    let ctx := NU8HistoricalScriptContexts.eventContext origin job j.txIndex (ScriptExecution.version tx)
      tx.branch input ordinal
    let pending := VM.Event.hash site algorithm bytes .empty
    ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] ∧
      (∀ native, ScriptSha.providerRequest pending = some native →
        ScriptBackend.FrameFits [ScriptBackend.eventWire ctx native]) ∧
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input origin ordinal
        pending true localSha hash160 profile =
        (do
          let reply ← hashTurn backend profile localSha ctx pending
          if (localSha || profile.enabled) && algorithm == .hash160 then
            if let some retained := hash160 then retained.modify (·.push reply)
          return reply) := by
  obtain ⟨native, residual⟩ := ordinary_frames
    (prefix_ordinary_site source selected selectedInput run reached job jobBound height profileDigest profileOwner)
  refine ⟨native, residual, ?_⟩
  unfold ScriptTrace.answer hashTurn NU8HistoricalScriptContexts.eventContext
  by_cases owned : profile.hash.isSome = true <;>
    by_cases useSha : (localSha || profile.enabled) = true <;>
      cases algorithm <;> cases hash160 <;> simp [owned, useSha]

private theorem bind_stage {α β : Type} {stage : IO α} {next : α → IO β}
    {w t : ST.Internal.Void IO.RealWorld} {value : α} (atStage : stage w = .ok value t) :
    EST.bind stage next w = next value t := by
  simp [EST.bind, atStage]

/-- The selected concrete digest collector reaches this exact verify callback
after its local staged computation. Capacity holds for every typed digest
before staging or provider delivery; the world equation only identifies the
continuation, not a premise of the bound. -/
theorem prefix_ready_verify_callback {sha raw projection prepared j tx input wire events verdict} {coin : Output}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (selectedInput : tx.supported.inputs[input]? = some wire)
    (run : VM.Evaluation (ScriptExecution.context tx input wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) {ordinal trial recorded accepted}
    (reached : events[ordinal]? = some (.verify trial recorded accepted))
    (job : Nat) (jobBound : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profileDigest : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profileDigest.val)
    (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event))
    (localSha : Bool) (hash160 : Option (IO.Ref (Array VM.Event))) (profile : ScriptLocal.Profile) :
    let origin := NU8HistoricalScriptContexts.origin j
    let ctx := NU8HistoricalScriptContexts.eventContext origin job j.txIndex (ScriptExecution.version tx)
      tx.branch input ordinal
    (∀ digest : Digest, ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial digest.val false)]) ∧
    ∀ (digest : Digest) (w t : ST.Internal.Void IO.RealWorld),
      ScriptDigest.messageM (captureLocal batches) job j.txIndex tx j.previousOutputs input ordinal trial w =
        .ok (.ok (.ready digest)) t →
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input origin ordinal
        (.verify trial .empty false) true localSha hash160 profile w =
          verifyTurn backend profile ctx trial digest.val t := by
  have fit := prefix_ordinary_site source selected selectedInput run reached
    job jobBound height profileDigest profileOwner
  obtain ⟨context,candidate,der,suffix,_,_⟩ := fit
  refine ⟨fun digest => ScriptBackend.event_fits_frames
    (ScriptBackend.verify_fits context candidate der suffix digest.property), ?_⟩
  intro digest w t stage
  unfold ScriptTrace.answer
  change EST.bind (ScriptDigest.messageM (captureLocal batches) job j.txIndex tx j.previousOutputs input ordinal trial)
    _ w = _
  refine (bind_stage stage).trans ?_
  unfold verifyTurn NU8HistoricalScriptContexts.eventContext
  rfl

private theorem sprout_plan_from_demand {v : Zcash.Transaction.Legacy.View} {previous input trial bytes}
    (demand : ScriptDigest.message Model.hash (.sprout v) previous input trial = .ok (.sha256d bytes)) :
    ScriptDigest.plan (.sprout v) previous input trial = .ok (.sprout bytes) := by
  cases h : ScriptDigest.plan (.sprout v) previous input trial with
  | error e => simp [ScriptDigest.message, h, bind, Except.bind] at demand
  | ok p =>
    cases p with
    | sprout raw => simpa [ScriptDigest.message, h, bind, Except.bind, pure, Except.pure] using demand
    | zip view ctx =>
      cases digest : ScriptZip.digest Model.hash view ctx <;>
        simp [ScriptDigest.message, h, digest, bind, Except.bind, pure, Except.pure, Except.mapError] at demand
    | modern node => simp [ScriptDigest.message, h, bind, Except.bind, pure, Except.pure] at demand

/-- The concrete pre-Overwinter callback sends the exact bounded SHA-256d
preimage (never a BLAKE request), retains the returned signing event, and
then uses that event's digest for the real ECDSA continuation. -/
theorem prefix_sprout_callback {sha raw projection prepared j v input wire coin events prim}
    (source : MixedBlockProjection.Source sha Model.hash ⟨raw, 0, raw.size⟩ projection)
    (shape : SourceBlockShape projection.block)
    (selected : ScriptExecution.selected projection prepared j = some (.sprout v))
    (execution : ScriptExecution.InputSource Model.hash prim (.sprout v) j.previousOutputs input wire coin events)
    {ordinal trial digest accepted}
    (site : events[ordinal]? = some (.verify trial digest accepted))
    (job : Nat) (jobBound : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profileDigest : Zcash.Primitives.Sha256.Digest)
    (profileOwner : j.profileSha256 = Protocol.hexOfBytes profileDigest.val)
    (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches) (signing : IO.Ref (Array VM.Event))
    (localSha : Bool) (hash160 : Option (IO.Ref (Array VM.Event))) (profile : ScriptLocal.Profile) :
    let tx : ScriptDigest.TxView := .sprout v
    let origin := NU8HistoricalScriptContexts.origin j
    let ctx := NU8HistoricalScriptContexts.eventContext origin job j.txIndex (ScriptExecution.version tx)
      tx.branch input ordinal
    let signingCtx := ctx.setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate))
    ∃ bytes,
      ScriptBackend.FrameFits [ScriptBackend.eventWire signingCtx (.hash trial.candidate.site .hash256 bytes .empty)] ∧
      (∀ returned : Digest, ScriptBackend.FrameFits [ScriptBackend.eventWire ctx (.verify trial returned.val false)]) ∧
      ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs input origin ordinal
        (.verify trial .empty false) true localSha hash160 profile =
        (do
          let reply ← hashTurn backend profile localSha signingCtx (.hash trial.candidate.site .hash256 bytes .empty)
          let .hash _ _ _ digest := reply | throw (IO.userError "script-backend protocol: signing hash")
          signing.modify (·.push reply)
          verifyTurn backend profile ctx trial digest) := by
  obtain ⟨bytes, demand, fits⟩ := prefix_sprout_sha source shape selected execution site
    job jobBound height profileDigest profileOwner
  obtain ⟨context,candidate,der,suffix,_,_⟩ := prefix_ordinary_site source selected
    execution.selected execution.evaluated site job jobBound height profileDigest profileOwner
  rw [NU8ScriptDigestCapacity.historical_local_plan] at demand
  have plan := sprout_plan_from_demand demand
  refine ⟨bytes, fits, fun returned => ScriptBackend.event_fits_frames
    (ScriptBackend.verify_fits context candidate der suffix returned.property), ?_⟩
  unfold ScriptTrace.answer hashTurn verifyTurn NU8HistoricalScriptContexts.eventContext
  simp only [ScriptDigest.messageM, plan]
  by_cases owned : profile.hash.isSome = true <;>
    by_cases useSha : (localSha || profile.enabled) = true <;>
      simp only [owned, useSha, ite_eq_left] <;> rfl

end Zcash.Runtime.NU8HistoricalScriptCapacity
