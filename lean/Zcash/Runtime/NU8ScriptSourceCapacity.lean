module

import all Init.System.ST
import all Lean.Data.Json.Basic
import all Zcash.Runtime.NU8LegacyWork
import all Zcash.Runtime.NU8OldScript
import all Zcash.Runtime.V7LegacyDriver
import all Zcash.Runtime.WireV7.Transport
public import Zcash.Pools.Transparent.Script.VM.EventBounds
public import Zcash.Experimental.NU8.Resources.ScriptCoordinates
public import Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.NU8ScriptContextWidths
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8ScriptDigestCapacity

@[expose] public section

namespace Zcash.Runtime.NU8ScriptSourceCapacity

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Experimental.NU8 Authorization Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Compact (measure sumWidths stringWidth)
open Zcash.Runtime.NU8ScriptContextWidths

private theorem coord_bytes {n : Nat} (h : n < 2 ^ 64) : (toString n).utf8ByteSize ≤ 20 :=
  ScriptBackend.nat_decimal_bytes (by decide) (by omega)

theorem legacy_context {id : String} {job : Nat} (input : Legacy.Job) (ordinal : Nat)
    (idWidth : stringWidth id ≤ 43) (jobBound : job < 2 ^ 64)
    (occurrence : input.occurrence < 2 ^ 64) (index : input.context.inputIndex < 2 ^ 64)
    (event : ordinal < 2 ^ 64) :
    ScriptBackend.ContextFits (V7LegacyProbe.eventContext id job input ordinal) := by
  have jobBound := coord_bytes jobBound
  have occurrence := coord_bytes occurrence
  have index := coord_bytes index
  have event := coord_bytes event
  unfold ScriptBackend.ContextFits ScriptBackend.contextWidth V7LegacyProbe.eventContext Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← measure 28 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("event",toJson ordinal),("id",.str id),("index",toJson input.context.inputIndex),
       ("job",.str (toString job)),("message",.str (WireV7.Transport.encodeHex input.message.val)),
       ("occurrence",toJson input.occurrence)]
    some (size + 2)) = some n ∧ n ≤ ScriptBackend.maxContextBytes
  simp only [sumWidths, ScriptBackend.measure_nat, NU8Compact.measure, bind, Option.bind,
    decimal_width, hex_width, input.message.property]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "event" = 7 ∧ stringWidth "id" = 4 ∧ stringWidth "index" = 7 ∧
      stringWidth "job" = 5 ∧ stringWidth "message" = 9 ∧ stringWidth "occurrence" = 12 := by
    simp only [stringWidth, NU8Compact.plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d,e,f⟩ := keys
  rw [a,b,c,d,e,f]
  unfold ScriptBackend.maxContextBytes
  omega

theorem collector_id_width {session job : Nat} (sessionBound : session < 2 ^ 64) (jobBound : job < 2 ^ 64) :
    stringWidth s!"{session}:{job}" ≤ 43 := by
  change stringWidth (toString session ++ ":" ++ toString job) ≤ 43
  rw [paired_decimal_width]
  have a := coord_bytes sessionBound
  have b := coord_bytes jobBound
  omega

theorem origin_width {session job : Nat} (block fingerprint : Zcash.Types.Hash32)
    (sessionBound : session < 2 ^ 64) (jobBound : job < 2 ^ 64) :
    ∃ width, measure 28 (Json.mkObj [("session",toJson session),("generation",toJson job),
      ("block",.str block.displayHex),("fingerprint",.str fingerprint.displayHex)]) = some width ∧ width ≤ 256 := by
  have sessionBound := coord_bytes sessionBound
  have jobBound := coord_bytes jobBound
  unfold Json.mkObj
  change ∃ width, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← measure 27 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("block",.str block.displayHex),("fingerprint",.str fingerprint.displayHex),("generation",toJson job),
       ("session",toJson session)]
    some (size + 2)) = some width ∧ width ≤ 256
  simp only [sumWidths, ScriptBackend.measure_nat, NU8Compact.measure, bind, Option.bind, display_width]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "block" = 7 ∧ stringWidth "fingerprint" = 13 ∧
      stringWidth "generation" = 12 ∧ stringWidth "session" = 9 := by
    simp only [stringWidth, NU8Compact.plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d⟩ := keys
  rw [a,b,c,d]
  omega

theorem old_context {origin : Json} {job : Nat} (j : OldScript.Job) (ordinal : Nat)
    (source : ∃ width, measure 28 origin = some width ∧ width ≤ 256)
    (jobBound : job < 2 ^ 64) (occurrence : j.occurrence < 2 ^ 64) (index : j.input < 2 ^ 64)
    (event : ordinal < 2 ^ 64) :
    ScriptBackend.ContextFits (NU8OldScript.eventContext origin job j ordinal) := by
  let version := Zcash.Validation.Historical.ScriptExecution.version j.signing
  have versionBound : version < 2 ^ 64 := by
    cases j with
    | mk _ tx =>
      cases tx with
      | v5 => change 5 < 2 ^ 64; decide
      | v6 => change 6 < 2 ^ 64; decide
  have branchBound : j.tx.branch < 2 ^ 64 := by
    cases j.tx with
    | v5 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
    | v6 v => exact Nat.lt_trans v.branchId.toNat_lt (by decide)
  have jobBound := coord_bytes jobBound
  have occurrence := coord_bytes occurrence
  have index := coord_bytes index
  have event := coord_bytes event
  have versionBound := coord_bytes versionBound
  have branchBound := coord_bytes branchBound
  obtain ⟨width, source, hwidth⟩ := source
  unfold ScriptBackend.ContextFits ScriptBackend.contextWidth NU8OldScript.eventContext Json.mkObj
  change ∃ n, (do
    let size ← sumWidths (fun (kv : String × Json) => do
      let width ← measure 28 kv.2
      some (stringWidth kv.1 + 1 + width))
      [("branch",toJson j.tx.branch),("input",toJson j.input),("job",toJson job),("ordinal",toJson ordinal),
       ("source",origin),("transaction",toJson j.occurrence),("version",toJson version)]
    some (size + 2)) = some n ∧ n ≤ ScriptBackend.maxContextBytes
  simp only [sumWidths, ScriptBackend.measure_nat, source, bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  have keys : stringWidth "branch" = 8 ∧ stringWidth "input" = 7 ∧ stringWidth "job" = 5 ∧
      stringWidth "ordinal" = 9 ∧ stringWidth "source" = 8 ∧ stringWidth "transaction" = 13 ∧
      stringWidth "version" = 9 := by
    simp only [stringWidth, NU8Compact.plain, String.all_bool_eq]
    decide
  obtain ⟨a,b,c,d,e,f,g⟩ := keys
  rw [a,b,c,d,e,f,g]
  unfold ScriptBackend.maxContextBytes
  omega

private theorem site_fits {site : VM.Site} (shape : VM.SiteBounded site) :
    ScriptBackend.SiteFits site := by
  obtain ⟨code, pc, ordinal, opcode⟩ := shape
  exact ⟨code, by omega, by omega, opcode⟩

/-- The native hash sees the element, not the entire script or transaction.
The script is echoed separately exactly once. -/
theorem hash_fits {ctx : Json} (context : ScriptBackend.ContextFits ctx)
    (run : VM.Evaluation c unlock lock events result)
    (event : VM.Event.hash site alg input output ∈ events) :
    ScriptBackend.EventFits ctx (.hash site alg input .empty) := by
  obtain ⟨site, operand⟩ := run.hash_shape event
  exact ScriptBackend.hash_fits context (site_fits site)
    (Nat.le_trans operand (by decide : 520 ≤ Batch.maxInputBytes))

/-- A reached candidate may produce a negative verify. Its DER prefix,
operand, key and source site nevertheless fit independently of the result. -/
theorem verify_fits {ctx : Json} (context : ScriptBackend.ContextFits ctx)
    (run : VM.Evaluation c unlock lock events result)
    (event : VM.Event.verify trial digest accepted ∈ events)
    {message : ByteArray} (width : message.size = 32) :
    ScriptBackend.EventFits ctx (.verify trial message false) := by
  obtain ⟨site, sigIndex, keyIndex, operand, key, der, tag, _⟩ := run.verify_shape event
  exact ScriptBackend.verify_fits context
    ⟨site_fits site, by omega, by omega, by omega, by omega⟩ (by omega) tag width

theorem legacy_hash {backend : ScriptBackend.Backend} {id job row ordinal site alg input output result}
    (run : Legacy.Execution row result) (event : VM.Event.hash site alg input output ∈ row.events)
    (context : ScriptBackend.ContextFits (V7LegacyProbe.eventContext id job row.input ordinal)) :
    let c := V7LegacyProbe.eventContext id job row.input ordinal
    ScriptBackend.EventFits c (.hash site alg input .empty) ∧
      NU8LegacyWork.legacyCall backend id job row.input ordinal (.hash site alg input .empty) =
        NU8ScriptBackend.call backend c (.hash site alg input .empty) :=
  ⟨hash_fits context run.1 event, rfl⟩

theorem legacy_verify {backend : ScriptBackend.Backend} {id job row ordinal trial digest accepted result}
    (run : Legacy.Execution row result) (event : VM.Event.verify trial digest accepted ∈ row.events)
    (context : ScriptBackend.ContextFits (V7LegacyProbe.eventContext id job row.input ordinal)) :
    let c := V7LegacyProbe.eventContext id job row.input ordinal
    ScriptBackend.EventFits c (.verify trial row.input.message.val false) ∧
      digest = row.input.message.val ∧
      NU8LegacyWork.legacyCall backend id job row.input ordinal (.verify trial .empty false) =
        NU8ScriptBackend.call backend c (.verify trial row.input.message.val false) :=
  ⟨verify_fits context run.1 event row.input.message.property, run.2 _ _ _ event, rfl⟩

theorem old_hash {backend : ScriptBackend.Backend} {origin job j row ordinal site alg input output prim}
    (source : OldScript.InputSource Model.hash prim j row)
    (event : VM.Event.hash site alg input output ∈ row.events)
    (context : ScriptBackend.ContextFits (NU8OldScript.eventContext origin job j ordinal)) :
    let c := NU8OldScript.eventContext origin job j ordinal
    ScriptBackend.EventFits c (.hash site alg input .empty) ∧
      NU8LegacyWork.oldCall backend origin job j ordinal (.hash site alg input .empty) =
        NU8ScriptBackend.call backend c (.hash site alg input .empty) :=
  ⟨hash_fits context source.2.2.1 event, rfl⟩

theorem old_verify {backend : ScriptBackend.Backend} {origin job j row ordinal trial digest accepted prim}
    (wire : j.tx.Wire) (source : OldScript.InputSource Model.hash prim j row)
    (event : VM.Event.verify trial digest accepted ∈ row.events)
    (context : ScriptBackend.ContextFits (NU8OldScript.eventContext origin job j ordinal)) :
    let c := NU8OldScript.eventContext origin job j ordinal
    ScriptBackend.EventFits c (.verify trial digest false) ∧
      NU8LegacyWork.oldCall backend origin job j ordinal (.verify trial .empty false) =
        NU8ScriptBackend.call backend c (.verify trial digest false) := by
  obtain ⟨answer, same, computed⟩ := NU8ScriptDigestCapacity.old_source_digest wire source event job ordinal
  refine ⟨verify_fits context source.2.2.1 event (same ▸ answer.property), ?_⟩
  simp only [NU8LegacyWork.oldCall, NU8OldScript.answer, computed]
  cases same
  rfl

/-- The selected legacy record from an admitted source determines the pending
verify and its complete envelope. The only finite-coordinate hypotheses are
the allocated session and generation, not fields read back from the worker. -/
theorem selected_legacy_verify {m q x answers build backend session row ordinal trial digest accepted}
    (prepared : PreparedSource m q x)
    (resources : AuthorizationProgress.Resources (x.view q) answers)
    (modern : AuthorizationProgress.ModernInputs (x.view q) build answers)
    (rowMember : row ∈ answers.legacy.records)
    (site : row.events[ordinal]? = some (.verify trial digest accepted))
    (sessionBound : session < 2 ^ 64) (jobBound : q.input.job < 2 ^ 64) :
    let id := s!"{session}:{q.input.job}"
    let c := V7LegacyProbe.eventContext id q.input.job row.input ordinal
    ScriptBackend.EventFits c (.verify trial row.input.message.val false) ∧
      digest = row.input.message.val ∧
      NU8LegacyWork.legacyCall backend id q.input.job row.input ordinal (.verify trial .empty false) =
        NU8ScriptBackend.call backend c (.verify trial row.input.message.val false) := by
  let run := modern.legacyRun _ rowMember
  have demand : row.input ∈ Authorization.Legacy.jobs (x.view q).proposal :=
    modern.legacyOrder ▸ List.mem_map_of_mem rowMember
  obtain ⟨occurrence, index⟩ := Resources.ScriptCoordinates.legacy_planned prepared resources demand
  have event := List.mem_of_getElem? site
  have ordinalBound := Resources.ScriptCoordinates.event_ordinal run.1 site
  exact legacy_verify run event (legacy_context row.input ordinal
    (collector_id_width sessionBound jobBound) jobBound occurrence index ordinalBound)

/-- Focused old-format caller: one actual resolved V5/V6 input and reached
trial require neither a native digest frame nor a returned-transport premise. -/
theorem selected_old_verify {m q x answers jobs j row trial digest accepted prim session ordinal backend}
    (prepared : PreparedSource m q x)
    (resources : AuthorizationProgress.Resources (x.view q) answers)
    (plan : OldScript.plan (x.view q) = .ok jobs) (member : j ∈ jobs)
    (source : OldScript.InputSource Model.hash prim j row)
    (site : row.events[ordinal]? = some (.verify trial digest accepted))
    (sessionBound : session < 2 ^ 64) (jobBound : q.input.job < 2 ^ 64) :
    let origin := Json.mkObj [("session",toJson session),("generation",toJson q.input.job),
      ("block",.str (x.view q).block.headerId.displayHex),
      ("fingerprint",.str (x.view q).block.fingerprint.displayHex)]
    let c := NU8OldScript.eventContext origin q.input.job j ordinal
    ScriptBackend.EventFits c (.verify trial digest false) ∧
      NU8LegacyWork.oldCall backend origin q.input.job j ordinal (.verify trial .empty false) =
        NU8ScriptBackend.call backend c (.verify trial digest false) := by
  obtain ⟨occurrence, index⟩ := Resources.ScriptCoordinates.old_planned prepared resources plan member
  have event := List.mem_of_getElem? site
  have ordinalBound := Resources.ScriptCoordinates.event_ordinal source.2.2.1 site
  exact old_verify ((OldScript.planRows_sound plan).wire j member) source event
    (old_context j ordinal (origin_width (x.view q).block.headerId (x.view q).block.fingerprint
      sessionBound jobBound) jobBound occurrence index ordinalBound)

end Zcash.Runtime.NU8ScriptSourceCapacity
