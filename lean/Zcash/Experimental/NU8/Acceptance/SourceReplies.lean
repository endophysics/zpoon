module
import all Init.Data.Range.Basic
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.Values

public import Zcash.Experimental.NU8.Acceptance.SourcePrimitives

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SourceReplies

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Validation.Historical Zcash.Pools.Transparent.Script
open AuthorizationProgress

/-- A schedule is described by source rows, not a plan or the result of
executing the scheduler. -/
def ScheduleSource (p : Policy.Prepared) : Prop :=
  ∃ rows, ShieldedPreparation.PlannedRows p.request.parent.economics.cut 0
    p.block.view.transactions p.proposal.rows p.proposal.signatures rows

/-- The runtime plan is constructed from the source-row derivation. -/
theorem schedule {p : Policy.Prepared} (source : ScheduleSource p) :
    ∃ plan, ShieldedPreparation.Planned p plan := by
  obtain ⟨rows, h⟩ := source
  exact ⟨⟨p, rows⟩, ⟨rfl, h⟩⟩

/-- Events are mathematical execution witnesses, not transport records.
The signature-message condition applies to every reached verification,
including a false result. -/
def OldTrace (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (j : OldScript.Job) : Prop :=
  ∃ events, VM.Evaluation (ScriptExecution.context j.signing j.input j.wire)
      (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey events (.ok ()) ∧
    (∀ e ∈ events, VM.Meaning prim e) ∧
    (∀ trial digest result, VM.Event.verify trial digest result ∈ events →
      ScriptDigest.DigestSpec hash prim j.signing j.previous j.input trial digest)

/-- An empty unlocking script spending an OP_TRUE output needs no primitive
calls, regardless of transaction context. -/
theorem oldTrueTrace {hash prim} (j : OldScript.Job)
    (unlock : j.wire.scriptSig.extract j.tx.bytes = ByteArray.empty)
    (lock : j.coin.scriptPubKey = ByteArray.mk #[81]) : OldTrace hash prim j := by
  refine ⟨[], ?_, by simp, by simp⟩
  rw [unlock, lock]
  apply (VM.execute_iff _ _ _ _ _).mp
  with_unfolding_all exact .done

/-- Ordered old-script records are synthesized from individual semantic
traces. Occurrence and input ownership are fixed by the jobs themselves. -/
theorem oldRecords {hash prim} (jobs : List OldScript.Job)
    (traces : ∀ j ∈ jobs, OldTrace hash prim j) :
    ∃ records, OldScript.Covered hash prim jobs records ∧
      (∀ r ∈ records, ∀ e ∈ r.events, VM.Meaning prim e) := by
  induction jobs with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons j js ih =>
    obtain ⟨events, run, truth, digest⟩ := traces j (by simp)
    obtain ⟨records, covered, truthful⟩ := ih (fun job mem => traces job (by simp [mem]))
    refine ⟨⟨j.occurrence, j.input, events⟩ :: records, .cons ⟨rfl, rfl, run, truth, digest⟩ covered, ?_⟩
    intro r member e event
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact truth e event
    · exact truthful r member e event

/-- Source-bound old rows and event traces determine a scoped transcript;
no transcript, record, or execution-result equation is a premise. -/
theorem oldTranscript {hash prim p jobs}
    (rows : OldRowsSource p.request.parameters.epoch p.proposal.rows jobs)
    (traces : ∀ j ∈ jobs, OldTrace hash prim j) :
    ∃ t, OldSource hash prim p t ∧ OldScript.Truthful prim t := by
  obtain ⟨records, covered, truth⟩ := oldRecords jobs traces
  exact ⟨⟨Legacy.binding p.flight.context.profile p.request, records⟩,
    ⟨rfl, jobs, rows, covered⟩, truth⟩

/-- Modern legacy-script traces also carry only semantic events. -/
def LegacyTrace (prim : VM.Primitives) (j : Legacy.Job) : Prop :=
  ∃ events, VM.Evaluation j.context j.unlock j.lock events (.ok ()) ∧
    (∀ trial digest b, VM.Event.verify trial digest b ∈ events → digest = j.message.val) ∧
    (∀ e ∈ events, VM.Meaning prim e)

theorem legacyRecords {prim} (jobs : List Legacy.Job)
    (traces : ∀ j ∈ jobs, LegacyTrace prim j) :
    ∃ records, records.map Legacy.Record.input = jobs ∧
      (∀ r ∈ records, Legacy.Execution r (.ok ())) ∧ Legacy.Truthful prim records := by
  induction jobs with
  | nil => exact ⟨[], rfl, by simp, by simp [Legacy.Truthful]⟩
  | cons j js ih =>
    obtain ⟨events, run, digest, truth⟩ := traces j (by simp)
    obtain ⟨records, order, execution, truthful⟩ := ih (fun job mem => traces job (by simp [mem]))
    refine ⟨⟨j, events⟩ :: records, ?_, ?_, ?_⟩
    · simp [order]
    · intro r mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨run, digest⟩
      · exact execution r mem
    · intro r mem e event
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact truth e event
      · exact truthful r mem e event

/-- A PQ source trace contains semantic VM events and the original parsed
opening. It contains neither a session nor provider receipts. -/
structure PQTrace where
  input : PQ.Job
  opened : PQ.VM.Input
  events : List PQ.VM.Event
  count : Nat

def PQTrace.Valid (a : Transparent.Meaning) (build : PQ.Build) (t : PQTrace) : Prop :=
  PQOpening t.input.script t.input.commitment t.opened ∧
  PQ.VM.Runs (PQ.program t.input t.opened) t.events (.ok t.count) ∧
  ∀ event ∈ t.events, match event with
    | .hash _ double input output =>
      output = (if double then a.pq.sha256 build (a.pq.sha256 build input).val
        else a.pq.sha256 build input).val
    | .verify _ key signature accepted =>
      accepted = a.pq.verify build key t.input.message.val PQ.context signature

def PQTrace.resource (t : PQTrace) : PQ.Resource :=
  ⟨t.input.occurrence, t.input.index, t.input.span, PQ.VM.checks t.opened.body.data,
    PQ.VM.verifyEvents t.events⟩

def PQTrace.record (s : PQ.Session) (t : PQTrace) : PQ.Record :=
  ⟨t.input, some t.opened.body.data,
    t.events.map (fun event => ⟨PQ.header s t.input t.opened.body.data, event⟩)⟩

theorem PQTrace.events_record (s : PQ.Session) (t : PQTrace) :
    (t.record s).events = t.events := by
  simp [PQTrace.record, PQ.Record.events, Function.comp_def]

theorem PQTrace.resource_record (s : PQ.Session) (t : PQTrace) :
    (t.record s).resource = t.resource := by
  simp [PQTrace.record, PQ.Record.resource, PQTrace.resource, PQ.Record.events, Function.comp_def]

theorem PQTrace.record_source {a build} {t : PQTrace} (s : PQ.Session) (h : t.Valid a build) :
    PQRecordSource s (t.record s) := by
  refine ⟨t.opened, t.count, h.1, rfl, ?_, ?_⟩
  · intro c mem
    simp only [PQTrace.record, List.mem_map] at mem
    obtain ⟨event, _, rfl⟩ := mem
    rfl
  · rw [PQTrace.events_record]
    exact h.2.1

theorem PQTrace.record_truth {a build} {t : PQTrace} (s : PQ.Session) (h : t.Valid a build) :
    ∀ c ∈ (t.record s).calls, Transparent.CallMeaning a build (t.record s) c := by
  intro c mem
  simp only [PQTrace.record, List.mem_map] at mem
  obtain ⟨event, member, rfl⟩ := mem
  exact h.2.2 event member

/-- Transparent source validity, including explicit resource bounds, is
stated on original jobs and mathematical traces, not provider transcripts. -/
structure TransparentSource (a : Transparent.Meaning) (p : Policy.Prepared)
    (build : PQ.Build) : Prop where
  legacy : ∀ j ∈ Legacy.jobs p.proposal, LegacyTrace a.script j
  old : ∃ jobs, OldRowsSource p.request.parameters.epoch p.proposal.rows jobs ∧
    ∀ j ∈ jobs, OldTrace Zcash.Primitives.Blake2b256.Model.hash a.script j
  pq : ∃ traces : List PQTrace,
    traces.map PQTrace.input = PQ.jobs p.proposal ∧
    (∀ t ∈ traces, t.Valid a build) ∧
    PQ.Within p.flight.context.source.position p.flight.context.source.limit
      (traces.map PQTrace.resource) ∧
    (∀ t ∈ traces, t.input.script = t.input.span.extract p.flight.context.source.bytes) ∧
    Policy.staticLegacy p.flight.transactions + (p.proposal.rows.map Policy.p2shRow).sum +
      (traces.map fun t => t.resource.sigops).sum ≤ 20000 ∧
    (traces.map fun t => t.resource.dynamic).sum ≤
      (traces.map fun t => t.input.span.length).sum / 7812 ∧
    (traces.map fun t => t.input.span.length).sum ≤ p.flight.context.source.remaining ∧
    (traces.map fun t => t.resource.dynamic).sum ≤ p.flight.context.source.remaining / 7812 ∧
    (traces.map fun t => t.resource.dynamic).sum ≤ 256
  pqRowsLength : p.proposal.rows.length = p.proposal.signatures.length
  pqRowsSupported : ∀ pair ∈ p.proposal.rows.zip p.proposal.signatures,
    PQRowValid pair.1 pair.2
  rowCount : p.flight.transactions.length = p.proposal.rows.length
  rowSource : ∀ item ∈ ((p.flight.transactions.zip p.proposal.rows).zipIdx),
    ResourceRow p.flight.context.source item.2 item.1.1 item.1.2
  valid : p.flight.context.source.Valid
  refinement : PQ.Refines a.pq build a.bonsai a.sha

theorem TransparentSource.realize {a p build} (h : TransparentSource a p build) :
    ∃ scripts old, ModernInputs p build scripts ∧ Resources p scripts ∧
      OldSource Zcash.Primitives.Blake2b256.Model.hash a.script p old ∧
      Transparent.Truthful a build scripts old := by
  obtain ⟨legacy, legacyOrder, legacyRun, legacyTruth⟩ :=
    legacyRecords (Legacy.jobs p.proposal) h.legacy
  obtain ⟨jobs, rows, traces⟩ := h.old
  obtain ⟨old, oldSource, oldTruth⟩ := oldTranscript rows traces
  obtain ⟨ts, order, valid, disjoint, original, limit, coveredDynamic, covered,
    dynamicBytes, dynamicMax⟩ := h.pq
  let session : PQ.Session := ⟨Legacy.binding p.flight.context.profile p.request, build⟩
  let records := ts.map (PQTrace.record session)
  let scripts : Policy.Answers := ⟨⟨session.scope, legacy⟩, ⟨session, records⟩⟩
  have source : ∀ r ∈ records, PQRecordSource session r := by
    intro r mem
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp mem
    exact PQTrace.record_source session (valid t member)
  have truth : ∀ r ∈ records, ∀ c ∈ r.calls, Transparent.CallMeaning a build r c := by
    intro r mem
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp mem
    exact PQTrace.record_truth session (valid t member)
  have recOrder : records.map PQ.Record.input = PQ.jobs p.proposal := by
    simpa [records, PQTrace.record, Function.comp_def] using order
  have resourceEq : records.map PQ.Record.resource = ts.map PQTrace.resource := by
    simp [records, List.map_map, Function.comp_def, PQTrace.resource_record]
  refine ⟨scripts, old, ?_, ?_, oldSource, ?_⟩
  · exact ⟨rfl, legacyOrder, legacyRun, h.pqRowsLength, h.pqRowsSupported,
      rfl, recOrder, source⟩
  · refine ⟨h.rowCount, h.rowSource, h.valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [scripts, resourceEq] using disjoint
    · intro r mem
      obtain ⟨t, member, rfl⟩ := List.mem_map.mp mem
      exact original t member
    · simpa [scripts, records, List.map_map, Function.comp_def, PQTrace.resource_record] using limit
    · simp only [scripts, records, List.map_map, Function.comp_def, PQTrace.resource_record]
      exact coveredDynamic
    · simpa [scripts, records, List.map_map, Function.comp_def, PQTrace.record] using covered
    · simpa [scripts, records, List.map_map, Function.comp_def, PQTrace.resource_record] using dynamicBytes
    · simpa [scripts, records, List.map_map, Function.comp_def, PQTrace.resource_record] using dynamicMax
  · exact ⟨legacyTruth, oldTruth, truth, h.refinement⟩

/-- With no V7 authorization jobs, old-format source jobs can still be
nonempty. Their paired input traces remain separate semantic premises. -/
theorem TransparentSource.noModernAuth {a p build}
    (legacy : Legacy.jobs p.proposal = [])
    (pq : PQ.jobs p.proposal = [])
    (old : ∃ jobs, OldRowsSource p.request.parameters.epoch p.proposal.rows jobs ∧
      ∀ j ∈ jobs, OldTrace Zcash.Primitives.Blake2b256.Model.hash a.script j)
    (pqRowsLength : p.proposal.rows.length = p.proposal.signatures.length)
    (pqRowsSupported : ∀ pair ∈ p.proposal.rows.zip p.proposal.signatures,
      PQRowValid pair.1 pair.2)
    (rowCount : p.flight.transactions.length = p.proposal.rows.length)
    (rowSource : ∀ item ∈ ((p.flight.transactions.zip p.proposal.rows).zipIdx),
      ResourceRow p.flight.context.source item.2 item.1.1 item.1.2)
    (valid : p.flight.context.source.Valid)
    (limit : Policy.staticLegacy p.flight.transactions +
      (p.proposal.rows.map Policy.p2shRow).sum ≤ 20000)
    (refinement : PQ.Refines a.pq build a.bonsai a.sha) :
    TransparentSource a p build := by
  refine ⟨?_, old, ?_, pqRowsLength, pqRowsSupported,
    rowCount, rowSource, valid, refinement⟩
  · rw [legacy]
    simp
  · refine ⟨[], by simp [pq], by simp, ?_, by simp, ?_, by simp, by simp, by simp, by simp⟩
    · exact .nil valid.1
    · simpa using limit

/-- The no-authorization base still requires source row agreement, actual
static limits, and the fixed PQ adapter refinement. -/
theorem TransparentSource.noAuth {a p build}
    (legacy : Legacy.jobs p.proposal = [])
    (pq : PQ.jobs p.proposal = [])
    (old : OldRowsSource p.request.parameters.epoch p.proposal.rows [])
    (pqRowsLength : p.proposal.rows.length = p.proposal.signatures.length)
    (pqRowsSupported : ∀ pair ∈ p.proposal.rows.zip p.proposal.signatures,
      PQRowValid pair.1 pair.2)
    (rowCount : p.flight.transactions.length = p.proposal.rows.length)
    (rowSource : ∀ item ∈ ((p.flight.transactions.zip p.proposal.rows).zipIdx),
      ResourceRow p.flight.context.source item.2 item.1.1 item.1.2)
    (valid : p.flight.context.source.Valid)
    (limit : Policy.staticLegacy p.flight.transactions +
      (p.proposal.rows.map Policy.p2shRow).sum ≤ 20000)
    (refinement : PQ.Refines a.pq build a.bonsai a.sha) :
    TransparentSource a p build :=
  .noModernAuth legacy pq ⟨[], old, by simp⟩ pqRowsLength pqRowsSupported
    rowCount rowSource valid limit refinement

theorem oldRowsAppend {epoch pre post js ks}
    (left : OldRowsSource epoch pre js) (right : OldRowsSource epoch post ks) :
    OldRowsSource epoch (pre ++ post) (js ++ ks) := by
  induction left with
  | nil => simpa using right
  | cons head tail ih => simpa [List.append_assoc] using OldRowsSource.cons head ih

theorem oldSpendRows {p : Policy.Prepared} {before after row d previous jobs}
    (occurrence : p.proposal.rows = before ++ row :: after)
    (earlier : OldRowsSource p.request.parameters.epoch before [])
    (later : OldRowsSource p.request.parameters.epoch after [])
    (wire : OldWire row d)
    (branch : d.tx.branch = p.request.parameters.epoch)
    (noncoinbase : d.coinbase = false)
    (coins : MixedShielded.LegacyPrevious row.spent previous)
    (paired : OldScript.Paired row.frame.request.ordinal d.tx previous 0
      d.tx.supported.inputs row.spent previous jobs) :
    OldRowsSource p.request.parameters.epoch p.proposal.rows jobs := by
  rw [occurrence]
  have active := OldRowsSource.cons
    (OldRowSource.spends d previous jobs wire branch noncoinbase coins paired) later
  simpa using oldRowsAppend earlier active

/-- A nonempty old-format source row: every resolved spend is paired to
its original input, and every resulting job carries a mathematical script
trace. This applies in particular to V5 OP_TRUE spends; it does not assert
that arbitrary inputs or scripts execute successfully. -/
theorem oldSpendTranscript {hash prim p before after row d previous jobs}
    (occurrence : p.proposal.rows = before ++ row :: after)
    (earlier : OldRowsSource p.request.parameters.epoch before [])
    (later : OldRowsSource p.request.parameters.epoch after [])
    (wire : OldWire row d)
    (branch : d.tx.branch = p.request.parameters.epoch)
    (noncoinbase : d.coinbase = false)
    (coins : MixedShielded.LegacyPrevious row.spent previous)
    (paired : OldScript.Paired row.frame.request.ordinal d.tx previous 0
      d.tx.supported.inputs row.spent previous jobs)
    (nonempty : jobs ≠ [])
    (traces : ∀ j ∈ jobs, OldTrace hash prim j) :
    ∃ t, OldSource hash prim p t ∧ OldScript.Truthful prim t ∧ t.records ≠ [] := by
  have rows := oldSpendRows occurrence earlier later wire branch noncoinbase coins paired
  obtain ⟨records, covered, truth⟩ := oldRecords jobs traces
  have present : records ≠ [] := by
    intro empty
    subst records
    cases covered
    exact nonempty rfl
  exact ⟨⟨Legacy.binding p.flight.context.profile p.request, records⟩,
    ⟨rfl, jobs, rows, covered⟩, truth, present⟩

/-- A nonempty old spend of OP_TRUE outputs has an actual ordered truthful
transcript without any signature, primitive or preassembled record premise.
The prefix can contain the required coinbase transaction. -/
theorem oldTrueSpendTranscript {hash prim p before after row d previous jobs}
    (occurrence : p.proposal.rows = before ++ row :: after)
    (earlier : OldRowsSource p.request.parameters.epoch before [])
    (later : OldRowsSource p.request.parameters.epoch after [])
    (wire : OldWire row d)
    (branch : d.tx.branch = p.request.parameters.epoch)
    (noncoinbase : d.coinbase = false)
    (coins : MixedShielded.LegacyPrevious row.spent previous)
    (paired : OldScript.Paired row.frame.request.ordinal d.tx previous 0
      d.tx.supported.inputs row.spent previous jobs)
    (nonempty : jobs ≠ [])
    (scripts : ∀ j ∈ jobs, j.wire.scriptSig.extract j.tx.bytes = ByteArray.empty ∧
      j.coin.scriptPubKey = ByteArray.mk #[81]) :
    ∃ t, OldSource hash prim p t ∧ OldScript.Truthful prim t ∧ t.records ≠ [] :=
  oldSpendTranscript occurrence earlier later wire branch noncoinbase coins paired nonempty
    (fun j member => oldTrueTrace j (scripts j member).1 (scripts j member).2)

/-- A single source input and its actual resolved outpoint form one job. -/
theorem oldSinglePair {occ tx previous i wire coin output}
    (point : wire.previousOutput = coin.point) :
    OldScript.Paired occ tx previous i [wire] [coin] [output]
      [⟨occ, tx, previous, i, wire, output⟩] :=
  .cons point .nil

/-- Joining independently constructed response components does not assert
provider availability. This lemma is used only after their source proofs
have constructed each component. -/
theorem join {m q x build rows scripts old es recovery}
    (planned : ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
      (x.view q).block.view.transactions (x.view q).proposal.rows
      (x.view q).proposal.signatures rows)
    (modern : ModernInputs (x.view q) build scripts)
    (resources : Resources (x.view q) scripts)
    (historical : OldSource Zcash.Primitives.Blake2b256.Model.hash m.transparent.script (x.view q) old)
    (transparent : Transparent.Truthful m.transparent build scripts old)
    (verified : MixedShielded.Verified m.shielded.meaning
      (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (addresses : MixedShielded.Addresses ⟨x.view q, rows⟩ es)
    (actionAddresses : MixedShielded.actionOwners (x.view q) none MixedShielded.Evidence.action?
      0 (MixedShielded.jobs ⟨x.view q, rows⟩) es = true)
    (verdicts : ∀ (i : Nat) j e, (MixedShielded.jobs ⟨x.view q, rows⟩)[i]? = some j →
      es[i]? = some e → TruthfulReceipt m.shielded.meaning j e)
    (native : MixedShielded.NativeMeaning m.shielded.meaning
      (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (fold : MixedShielded.NativeFoldMeaning m.group
      (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (encoding : MixedShielded.NativeEncodingMeaning
      (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (owner : recovery.job = Economics.recoveryJob (x.view q))
    (recovered : Economics.CompleteRows m.recovery (Economics.recoveryJob (x.view q)).source.bytes
      (Economics.recoveryJob (x.view q)).rawSha256 (Economics.recoveryJob (x.view q)).branchId 0
      (Economics.recoveryJob (x.view q)).actions recovery.ironwoodRecovery recovery.recoveredOutputs)
    (recoveryTruth : Economics.truthful m.recovery recovery) :
    Obligations m q x ⟨x.view q, rows⟩ build ⟨scripts, old, es, recovery⟩ :=
  ⟨⟨rfl, planned⟩, modern, resources, historical, verified, addresses, actionAddresses,
    ⟨transparent, native, fold, encoding, recoveryTruth⟩, verdicts, owner, recovered⟩

/-- Generic source composition, parametrized only to keep the independent
shielded and recovery source languages separate from transparent traces. -/
structure SourceFor
    (shielded : Meaning → Policy.Prepared → List MixedShielded.Row → Prop)
    (recovery : Meaning → Policy.Prepared → Prop)
    (m : Meaning) (q : Scope) (x : Prescription) (build : PQ.Build) : Prop where
  transparent : TransparentSource m.transparent (x.view q) build
  rows : ∃ rows, ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
    (x.view q).block.view.transactions (x.view q).proposal.rows
    (x.view q).proposal.signatures rows ∧ shielded m (x.view q) rows
  recovery : recovery m (x.view q)

theorem SourceFor.obligations {shielded recovery m q x build}
    (source : SourceFor shielded recovery m q x build)
    (shieldedRealize : ∀ rows, shielded m (x.view q) rows →
      ∃ es, MixedShielded.Verified m.shielded.meaning
        (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.Addresses ⟨x.view q, rows⟩ es ∧
      MixedShielded.actionOwners (x.view q) none MixedShielded.Evidence.action?
        0 (MixedShielded.jobs ⟨x.view q, rows⟩) es = true ∧
      (∀ (i : Nat) j e, (MixedShielded.jobs ⟨x.view q, rows⟩)[i]? = some j →
        es[i]? = some e → TruthfulReceipt m.shielded.meaning j e) ∧
      MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.NativeEncodingMeaning (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (recoveryRealize : recovery m (x.view q) →
      ∃ r : Economics.Replies, r.job = Economics.recoveryJob (x.view q) ∧
        Economics.CompleteRows m.recovery (Economics.recoveryJob (x.view q)).source.bytes
          (Economics.recoveryJob (x.view q)).rawSha256 (Economics.recoveryJob (x.view q)).branchId 0
          (Economics.recoveryJob (x.view q)).actions r.ironwoodRecovery r.recoveredOutputs ∧
        Economics.truthful m.recovery r) :
    ∃ plan answers, Obligations m q x plan build answers := by
  obtain ⟨scripts, old, modern, resources, historical, transparent⟩ := source.transparent.realize
  obtain ⟨rows, planned, shieldedSource⟩ := source.rows
  obtain ⟨es, verified, addresses, actionAddresses, verdicts, native, fold, encoding⟩ := shieldedRealize rows shieldedSource
  obtain ⟨replies, owner, recovered, recoveryTruth⟩ := recoveryRealize source.recovery
  exact ⟨⟨x.view q, rows⟩, ⟨scripts, old, es, replies⟩,
    join planned modern resources historical transparent verified addresses actionAddresses verdicts native fold encoding
      owner recovered recoveryTruth⟩

theorem SourceFor.admitted {shielded recovery m q x build}
    (source : SourceFor shielded recovery m q x build)
    (prepared : PreparedSource m q x) (state : ConstructibleState m q x)
    (shieldedRealize : ∀ rows, shielded m (x.view q) rows →
      ∃ es, MixedShielded.Verified m.shielded.meaning
        (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.Addresses ⟨x.view q, rows⟩ es ∧
      MixedShielded.actionOwners (x.view q) none MixedShielded.Evidence.action?
        0 (MixedShielded.jobs ⟨x.view q, rows⟩) es = true ∧
      (∀ (i : Nat) j e, (MixedShielded.jobs ⟨x.view q, rows⟩)[i]? = some j →
        es[i]? = some e → TruthfulReceipt m.shielded.meaning j e) ∧
      MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs ⟨x.view q, rows⟩) es ∧
      MixedShielded.NativeEncodingMeaning (MixedShielded.jobs ⟨x.view q, rows⟩) es)
    (recoveryRealize : recovery m (x.view q) →
      ∃ r : Economics.Replies, r.job = Economics.recoveryJob (x.view q) ∧
        Economics.CompleteRows m.recovery (Economics.recoveryJob (x.view q)).source.bytes
          (Economics.recoveryJob (x.view q)).rawSha256 (Economics.recoveryJob (x.view q)).branchId 0
          (Economics.recoveryJob (x.view q)).actions r.ironwoodRecovery r.recoveredOutputs ∧
        Economics.truthful m.recovery r) :
    ∃ plan answers, Admitted m q x plan build answers := by
  obtain ⟨plan, answers, obligations⟩ := source.obligations shieldedRealize recoveryRealize
  exact ⟨plan, answers, { toPreparedSource := prepared, construction := state, obligations }⟩

/-- Response-free authorization source relation for this exact input scope.
Rows are semantic source derivations; no runtime plan or transport bundle is
a premise. Primitive meanings and resource bounds remain explicit. -/
abbrev Source := SourceFor ShieldedSource RecoverySource

/-- Empty shielded/recovery demand is a base case, not a premise that all
transactions or all authorization activity are empty. In particular
`transparent` may include nonempty old-format spends. -/
theorem Source.emptyShielded {m : Meaning} {q : Scope} {x : Prescription}
    {build : PQ.Build} {rows : List MixedShielded.Row}
    (transparent : TransparentSource m.transparent (x.view q) build)
    (planned : ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
      (x.view q).block.view.transactions (x.view q).proposal.rows
      (x.view q).proposal.signatures rows)
    (noShielded : MixedShielded.jobs ⟨x.view q, rows⟩ = [])
    (noRecovery : (Economics.recoveryJob (x.view q)).actions = []) :
    Source m q x build := by
  refine ⟨transparent, ⟨rows, planned, ?_⟩, ?_⟩
  · intro j member
    simp [noShielded] at member
  · intro a member
    simp [noRecovery] at member

/-- The no-authorization base, with source row and measurable budget
premises retained explicitly. -/
theorem Source.noAuth {m : Meaning} {q : Scope} {x : Prescription}
    {build : PQ.Build} {rows : List MixedShielded.Row}
    (planned : ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
      (x.view q).block.view.transactions (x.view q).proposal.rows
      (x.view q).proposal.signatures rows)
    (noShielded : MixedShielded.jobs ⟨x.view q, rows⟩ = [])
    (noRecovery : (Economics.recoveryJob (x.view q)).actions = [])
    (legacy : Legacy.jobs (x.view q).proposal = [])
    (pq : PQ.jobs (x.view q).proposal = [])
    (old : OldRowsSource (x.view q).request.parameters.epoch (x.view q).proposal.rows [])
    (pqRowsLength : (x.view q).proposal.rows.length = (x.view q).proposal.signatures.length)
    (pqRowsSupported : ∀ pair ∈ (x.view q).proposal.rows.zip (x.view q).proposal.signatures,
      PQRowValid pair.1 pair.2)
    (rowCount : (x.view q).flight.transactions.length = (x.view q).proposal.rows.length)
    (rowSource : ∀ item ∈ (((x.view q).flight.transactions.zip (x.view q).proposal.rows).zipIdx),
      ResourceRow (x.view q).flight.context.source item.2 item.1.1 item.1.2)
    (valid : (x.view q).flight.context.source.Valid)
    (limit : Policy.staticLegacy (x.view q).flight.transactions +
      ((x.view q).proposal.rows.map Policy.p2shRow).sum ≤ 20000)
    (refinement : PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha) :
    Source m q x build :=
  Source.emptyShielded
    (TransparentSource.noAuth legacy pq old pqRowsLength pqRowsSupported rowCount rowSource
      valid limit refinement) planned noShielded noRecovery

/-- An active old-format transparent spend can coexist with a coinbase
prefix. All framing, input pairing, scheduling and resource premises refer to
the original source; OP_TRUE execution and the nonempty ordered transcript
are proved rather than assumed. -/
theorem Source.oldTrueSpend {m : Meaning} {q : Scope} {x : Prescription}
    {build : PQ.Build} {rows : List MixedShielded.Row} {before after row d previous jobs}
    (planned : ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
      (x.view q).block.view.transactions (x.view q).proposal.rows
      (x.view q).proposal.signatures rows)
    (noShielded : MixedShielded.jobs ⟨x.view q, rows⟩ = [])
    (noRecovery : (Economics.recoveryJob (x.view q)).actions = [])
    (legacy : Legacy.jobs (x.view q).proposal = [])
    (pq : PQ.jobs (x.view q).proposal = [])
    (occurrence : (x.view q).proposal.rows = before ++ row :: after)
    (earlier : OldRowsSource (x.view q).request.parameters.epoch before [])
    (later : OldRowsSource (x.view q).request.parameters.epoch after [])
    (wire : OldWire row d)
    (branch : d.tx.branch = (x.view q).request.parameters.epoch)
    (noncoinbase : d.coinbase = false)
    (coins : MixedShielded.LegacyPrevious row.spent previous)
    (paired : OldScript.Paired row.frame.request.ordinal d.tx previous 0
      d.tx.supported.inputs row.spent previous jobs)
    (nonempty : jobs ≠ [])
    (scripts : ∀ j ∈ jobs, j.wire.scriptSig.extract j.tx.bytes = ByteArray.empty ∧
      j.coin.scriptPubKey = ByteArray.mk #[81])
    (pqRowsLength : (x.view q).proposal.rows.length = (x.view q).proposal.signatures.length)
    (pqRowsSupported : ∀ pair ∈ (x.view q).proposal.rows.zip (x.view q).proposal.signatures,
      PQRowValid pair.1 pair.2)
    (rowCount : (x.view q).flight.transactions.length = (x.view q).proposal.rows.length)
    (rowSource : ∀ item ∈ (((x.view q).flight.transactions.zip (x.view q).proposal.rows).zipIdx),
      ResourceRow (x.view q).flight.context.source item.2 item.1.1 item.1.2)
    (valid : (x.view q).flight.context.source.Valid)
    (limit : Policy.staticLegacy (x.view q).flight.transactions +
      ((x.view q).proposal.rows.map Policy.p2shRow).sum ≤ 20000)
    (refinement : PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha) :
    Source m q x build ∧
      ∃ t, OldSource Zcash.Primitives.Blake2b256.Model.hash m.transparent.script (x.view q) t ∧
        OldScript.Truthful m.transparent.script t ∧ t.records ≠ [] := by
  have old := oldSpendRows occurrence earlier later wire branch noncoinbase coins paired
  have transparent := TransparentSource.noModernAuth legacy pq
    ⟨jobs, old, fun j mem => oldTrueTrace j (scripts j mem).1 (scripts j mem).2⟩
    pqRowsLength pqRowsSupported rowCount rowSource valid limit refinement
  exact ⟨Source.emptyShielded transparent planned noShielded noRecovery,
    oldTrueSpendTranscript occurrence earlier later wire branch noncoinbase coins paired nonempty scripts⟩

/-- Shared granular source and resource conditions for empty shielded and
modern authorization demand. No runtime plan or reply is supplied. -/
structure Quiet (m : Meaning) (q : Scope) (x : Prescription) (build : PQ.Build) : Prop where
  rows : ∃ rows, ShieldedPreparation.PlannedRows (x.view q).request.parent.economics.cut 0
    (x.view q).block.view.transactions (x.view q).proposal.rows
    (x.view q).proposal.signatures rows ∧ MixedShielded.jobs ⟨x.view q, rows⟩ = []
  recovery : (Economics.recoveryJob (x.view q)).actions = []
  legacy : Legacy.jobs (x.view q).proposal = []
  pq : PQ.jobs (x.view q).proposal = []
  pqRowsLength : (x.view q).proposal.rows.length = (x.view q).proposal.signatures.length
  pqRowsSupported : ∀ pair ∈ (x.view q).proposal.rows.zip (x.view q).proposal.signatures,
    PQRowValid pair.1 pair.2
  rowCount : (x.view q).flight.transactions.length = (x.view q).proposal.rows.length
  rowSource : ∀ item ∈ (((x.view q).flight.transactions.zip (x.view q).proposal.rows).zipIdx),
    ResourceRow (x.view q).flight.context.source item.2 item.1.1 item.1.2
  valid : (x.view q).flight.context.source.Valid
  limit : Policy.staticLegacy (x.view q).flight.transactions +
    ((x.view q).proposal.rows.map Policy.p2shRow).sum ≤ 20000
  refinement : PQ.Refines m.transparent.pq build m.transparent.bonsai m.transparent.sha

/-- Base case: all old rows are source-bound but demand no script jobs. -/
structure Base (m : Meaning) (q : Scope) (x : Prescription) (build : PQ.Build) :
    Prop extends Quiet m q x build where
  old : OldRowsSource (x.view q).request.parameters.epoch (x.view q).proposal.rows []

theorem Base.source {m q x build} (s : Base m q x build) : Source m q x build := by
  obtain ⟨rows, planned, empty⟩ := s.rows
  exact Source.noAuth planned empty s.recovery s.legacy s.pq s.old s.pqRowsLength
    s.pqRowsSupported s.rowCount s.rowSource s.valid s.limit s.refinement

/-- A source-bound non-coinbase old row has at least one resolved job, each
spending an OP_TRUE output with an empty unlocking script. The other rows
may include the coinbase, but demand no old script jobs. -/
structure Active (m : Meaning) (q : Scope) (x : Prescription) (build : PQ.Build) :
    Prop extends Quiet m q x build where
  spend : ∃ before after row d previous jobs,
    (x.view q).proposal.rows = before ++ row :: after ∧
    OldRowsSource (x.view q).request.parameters.epoch before [] ∧
    OldRowsSource (x.view q).request.parameters.epoch after [] ∧
    OldWire row d ∧ d.tx.branch = (x.view q).request.parameters.epoch ∧
    d.coinbase = false ∧ MixedShielded.LegacyPrevious row.spent previous ∧
    OldScript.Paired row.frame.request.ordinal d.tx previous 0
      d.tx.supported.inputs row.spent previous jobs ∧ jobs ≠ [] ∧
    ∀ j ∈ jobs, j.wire.scriptSig.extract j.tx.bytes = ByteArray.empty ∧
      j.coin.scriptPubKey = ByteArray.mk #[81]

theorem Active.complete {m q x build} (s : Active m q x build) :
    Source m q x build ∧
      ∃ old, OldSource Zcash.Primitives.Blake2b256.Model.hash m.transparent.script (x.view q) old ∧
        OldScript.Truthful m.transparent.script old ∧ old.records ≠ [] := by
  obtain ⟨rows, planned, empty⟩ := s.rows
  obtain ⟨before, after, row, d, previous, jobs, occurrence, earlier, later,
    wire, branch, noncoinbase, coins, paired, nonempty, scripts⟩ := s.spend
  exact Source.oldTrueSpend planned empty s.recovery s.legacy s.pq occurrence earlier later
    wire branch noncoinbase coins paired nonempty scripts s.pqRowsLength s.pqRowsSupported
    s.rowCount s.rowSource s.valid s.limit s.refinement

theorem Active.source {m q x build} (s : Active m q x build) : Source m q x build :=
  s.complete.1

theorem Active.transcript {m q x build} (s : Active m q x build) :
    ∃ old, OldSource Zcash.Primitives.Blake2b256.Model.hash m.transparent.script (x.view q) old ∧
      OldScript.Truthful m.transparent.script old ∧ old.records ≠ [] :=
  s.complete.2

theorem Source.obligations {m q x build} (source : Source m q x build) :
    ∃ plan answers, Obligations m q x plan build answers :=
  SourceFor.obligations source (fun _ s => ShieldedSource.realize s) RecoverySource.realize

theorem Source.admitted {m q x build} (source : Source m q x build)
    (prepared : PreparedSource m q x) (state : ConstructibleState m q x) :
    ∃ plan answers, Admitted m q x plan build answers :=
  SourceFor.admitted source prepared state (fun _ s => ShieldedSource.realize s) RecoverySource.realize

/-- Independent coin resolution and accounting, source authorization and
tree/history relations suffice at the actual staged acceptance boundary.
The ideal backend is constructed; the returned ticket is the one whose
installed ledger and full source readback are exported. -/
theorem Source.installed {m q x build} (source : Source m q x build)
    (prepared : PreparedSource m q x) (state : ConstructibleState m q x)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    ∃ (b : Backend Id) (out : Ready q), b.build = build ∧ validateM b q = .ok out ∧
      out.after = x.after q.before ∧ Acceptance.Source m q out.after ∧
      out.after.balances = x.proposal.economics.after ∧
      out.after.nsmValueBalance = x.proposal.economics.change.child := by
  obtain ⟨_,_,admission⟩ := source.admitted prepared state
  obtain ⟨b,buildEq,_,truth,out,_,ran,after⟩ :=
    admitted_progress admission prior initialS initialM eligible
  exact ⟨b,out,buildEq,ran,after,validateM_sound prior truth ran,after.symm ▸ prepared.resolution.ledger⟩

end Zcash.Experimental.NU8.Acceptance.SourceReplies
