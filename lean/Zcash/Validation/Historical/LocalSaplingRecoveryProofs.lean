module

public import Zcash.Validation.Historical.LocalSaplingRecovery
public import Zcash.Validation.Historical.SaplingRecoveryProofs
public import Zcash.Pools.Sapling.Recovery.LocalProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalSaplingRecovery

open Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Types
open SaplingAuthorization (componentOf)

structure RowSource (source : Occurrence) (index : Nat) (out : OutputView) (r : Row) : Prop where
  index_eq : r.index = index
  output_eq : r.output = out
  interval : InTransaction source out
  trace : (Recovery.Local.program source.version (out.input source.transaction.original.cursor.bytes)).ExactTrace
    Recovery.localPrimitives r.note r.calls
  related : Recovery.Local.Related Recovery.localPrimitives source.version
    (out.input source.transaction.original.cursor.bytes) r.note

/-- Exactly the original outputs in order, even when two summaries have the
same values or recipients. There is no provider truth premise. -/
inductive SourceRows (source : Occurrence) : Nat → List OutputView → List Row → Prop where
  | nil : SourceRows source index [] []
  | cons : RowSource source index out r → SourceRows source (index + 1) outs rows →
      SourceRows source index (out :: outs) (r :: rows)

theorem runRows_sound {source : Occurrence} {index : Nat} {outputs : List OutputView} {rows : List Row}
    (ok : runRows source index outputs = .ok rows) : SourceRows source index outputs rows := by
  induction outputs generalizing index rows with
  | nil => cases ok; exact .nil
  | cons out outs ih =>
    by_cases inTx : InTransaction source out
    · cases recovered : Recovery.Local.recover source.version (out.input source.transaction.original.cursor.bytes) with
      | error stop => simp [runRows, inTx, recovered] at ok
      | ok result =>
        obtain ⟨note, calls⟩ := result
        cases later : runRows source (index + 1) outs with
        | error e => simp [runRows, inTx, recovered, later, Except.map] at ok
        | ok tail =>
          simp [runRows, inTx, recovered, later, Except.map] at ok
          subst rows
          obtain ⟨trace, related⟩ := Recovery.Local.recover_sound recovered
          exact .cons ⟨rfl, rfl, inTx, trace, related⟩ (ih later)
    · simp [runRows, inTx] at ok

structure SourceProduced (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job)
    (result : Produced) : Prop where
  job_eq : result.job = job
  selected : SelectedSource projection prepared job result.source
  rows : SourceRows result.source 0 result.source.transaction.outputs result.rows

theorem produce_sound {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {job : Job} {result : Produced} (ok : produce projection prepared job = .ok result) :
    SourceProduced projection prepared job result := by
  unfold produce at ok
  cases selection : select projection prepared job with
  | error e => simp [selection, bind, Except.bind] at ok
  | ok source =>
    cases recovered : runRows source.val 0 source.val.transaction.outputs with
    | error e => simp [selection, recovered, bind, Except.bind] at ok
    | ok rows =>
      simp [selection, recovered, bind, Except.bind, pure, Except.pure] at ok
      subst result
      exact ⟨rfl, source.property, runRows_sound recovered⟩

/-- A note refusal is about an original in-interval output, with just the
reached primitive prefix. Later output descriptions are not prerequisites. -/
theorem runRows_note_refused {source : Occurrence} {start index : Nat} {outputs : List OutputView}
    {stop : Recovery.Local.Stop} (h : runRows source start outputs = .error (.note index stop)) :
    ∃ i out, outputs[i]? = some out ∧ index = start + i ∧ InTransaction source out ∧
      Recovery.Local.Stops
        (Recovery.Local.program source.version (out.input source.transaction.original.cursor.bytes))
        stop.stage stop.operation stop.calls := by
  induction outputs generalizing start with
  | nil => simp [runRows] at h
  | cons out outs ih =>
    by_cases inTx : InTransaction source out
    · cases recovered : Recovery.Local.recover source.version (out.input source.transaction.original.cursor.bytes) with
      | error e =>
        simp [runRows, inTx, recovered] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, out, rfl, by simp, inTx, Recovery.Local.recover_refused recovered⟩
      | ok returned =>
        obtain ⟨note, calls⟩ := returned
        cases rest : runRows source (start + 1) outs with
        | error e =>
          simp [runRows, inTx, recovered, rest, Except.map] at h
          subst e
          obtain ⟨i, output, indexed, j, interval, trace⟩ := ih rest
          exact ⟨i + 1, output, by simpa using indexed,
            by simpa [Nat.add_assoc, Nat.add_comm 1 i] using j, interval, trace⟩
        | ok rows => simp [runRows, inTx, recovered, rest, Except.map] at h
    · simp [runRows, inTx] at h

theorem produce_note_refused {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {job : Job} {index : Nat} {stop : Recovery.Local.Stop}
    (h : produce projection prepared job = .error (.note index stop)) :
    ∃ source out, SelectedSource projection prepared job source ∧
      source.transaction.outputs[index]? = some out ∧ InTransaction source out ∧
      Recovery.Local.Stops
        (Recovery.Local.program source.version (out.input source.transaction.original.cursor.bytes))
        stop.stage stop.operation stop.calls := by
  unfold produce at h
  cases selection : select projection prepared job with
  | error e =>
    -- The selector only reports malformed source, never a note refusal.
    simp [selection, bind, Except.bind] at h
    subst e
    unfold select at selection
    split at selection
    · split at selection
      · cases selection
      · dsimp only at selection
        split at selection <;> split at selection <;> cases selection
    · cases selection
  | ok source =>
    cases recovery : runRows source.val 0 source.val.transaction.outputs with
    | error e =>
      simp [selection, recovery, bind, Except.bind] at h
      subst e
      obtain ⟨i, out, indexed, eq, frame, trace⟩ := runRows_note_refused recovery
      simp only [Nat.zero_add] at eq
      subst index
      exact ⟨source.val, out, source.property, indexed, frame, trace⟩
    | ok rows => simp [selection, recovery, bind, Except.bind, pure, Except.pure] at h

theorem produce_receipt_job {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {job : Job} {p : Produced} (ok : produce projection prepared job = .ok p) : p.receipt.job = job :=
  (produce_sound ok).job_eq

theorem SourceRows.length_eq {source : Occurrence} {index : Nat} {outputs : List OutputView} {rows : List Row}
    (h : SourceRows source index outputs rows) : rows.length = outputs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem SourceRows.atIndex {source : Occurrence} {start : Nat} {outputs : List OutputView} {rows : List Row}
    (h : SourceRows source start outputs rows) {i : Nat} {out : OutputView} (atOut : outputs[i]? = some out) :
    ∃ r, rows[i]? = some r ∧ RowSource source (start + i) out r := by
  induction h generalizing i with
  | nil => simp at atOut
  | cons row _ ih =>
    cases i with
    | zero =>
      simp at atOut
      subst out
      exact ⟨_, rfl, row⟩
    | succ i =>
      obtain ⟨r, atRow, readback⟩ := ih (by simpa using atOut)
      exact ⟨r, atRow, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using readback⟩

theorem RowSource.project_shape {source : Occurrence} {index : Nat} {out : OutputView} {r : Row}
    (h : RowSource source index out r) :
    r.project.outputIndex = index ∧ r.project.recipient.size = 43 ∧ 0 ≤ r.project.value ∧
      r.project.value < 2 ^ 64 ∧ r.project.plaintextVersion = source.version.tag := by
  obtain ⟨size, pkd, _, version⟩ := Recovery.Local.related_sizes h.related
  have range := Zcash.Encoding.Fields.littleEndianValue_in_range r.note.valueBytes 0 8
  have valueWidth : r.note.valueBytes.size = 8 := by simp [Recovery.Note.valueBytes, Recovery.part, size]
  refine ⟨h.index_eq, ?_, ?_, ?_, version⟩
  · simp [Row.project, Recovery.Note.project, Recovery.Note.diversifier, Recovery.part, size, pkd]
  · simp [Row.project, Recovery.Note.project]
  · change (Int.ofNat r.note.value) < Int.ofNat (2 ^ 64)
    apply Int.ofNat_lt.mpr
    simpa only [Recovery.Note.value, Recovery.number, valueWidth,
      Zcash.Encoding.Fields.LEValueInRange, Nat.reducePow] using range

theorem SourceRows.project_shape {source : Occurrence} {index : Nat} {outputs : List OutputView} {rows : List Row}
    (h : SourceRows source index outputs rows) :
    consecutiveRecoveredIndices index (rows.map Row.project) = true ∧
    (rows.map Row.project).all (fun o => o.recipient.size = 43 && 0 ≤ o.value &&
      o.value < 2 ^ 64 && o.plaintextVersion < 256) = true := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons row _ ih =>
    obtain ⟨index_eq, recipient, nonnegative, bound, version⟩ := row.project_shape
    have tag : source.version.tag < 256 := by cases source.version <;> decide
    constructor
    · simp [consecutiveRecoveredIndices, index_eq, ih.1]
    · simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨recipient, nonnegative⟩, bound⟩, version ▸ tag⟩ |> fun first => ⟨first, ih.2⟩

/-- The locally derived compatibility row satisfies the ordinary ordered
completion fold's recovery shape. The fold still owns funding checks. -/
theorem SourceProduced.receipt_shape {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {job : Job} {p : Produced} (h : SourceProduced projection prepared job p) :
    successfulReceiptFor prepared job p.receipt = true := by
  obtain ⟨tx, head, bound⟩ := h.selected.projected
  obtain ⟨expected, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, commitments, _⟩ := bound
  have index : job.txIndex = 0 := by rw [expected]; rfl
  have kind : job.kind = .coinbaseRecovery := by rw [expected]; rfl
  have atTx : prepared.block.transactions[job.txIndex]? = some tx := by
    rw [index]
    cases positioned : prepared.block.transactions with
    | nil => simp [positioned] at head
    | cons hd tl => simpa [positioned] using head
  have len : p.outputs.length = tx.saplingCommitments.length := by
    simp [Produced.outputs, h.rows.length_eq, ← commitments]
  obtain ⟨indices, values⟩ := h.rows.project_shape
  have length_eq : p.rows.length = tx.saplingCommitments.length := by simpa [Produced.outputs] using len
  simp [successfulReceiptFor, h.job_eq, kind, Produced.receipt, noModernTrees, zeroCryptoCounts,
    atTx, Produced.outputs, length_eq, indices]
  simpa using values

attribute [local irreducible] Recovery.Plan.ExactTrace

private theorem checkRows_modern (v : ActionAuthorization.TxView) (digest : Hash32)
    {start : Nat} {outs : List WireV5.Output.View} {rows : List Row}
    (h : SourceRows ⟨.modern v, .v2, v.branch⟩ start (outs.map .modern) rows) :
    SaplingRecovery.checkRows v digest start outs
      (rows.map (Row.trace ⟨.modern v, .v2, v.branch⟩ digest)) (rows.map Row.project) = .ok () := by
  induction outs generalizing start rows with
  | nil => cases h; rfl
  | cons out outs ih =>
    change SourceRows ⟨.modern v, .v2, v.branch⟩ start (.modern out :: outs.map .modern) rows at h
    cases h with
    | @cons _ _ r _ tail hRow hRest =>
      have bytes : (TransactionView.modern v).original.cursor.bytes = v.bytes := by cases v <;> rfl
      have check : Recovery.check (out.materialize v.bytes) r.calls = .ok r.note := by
        let input := OutputView.input (TransactionView.modern v).original.cursor.bytes (.modern out)
        have trace : (Recovery.plan input).ExactTrace Recovery.localPrimitives r.note r.calls := hRow.trace
        have replay := Recovery.Local.exactTrace_replays (program := Recovery.plan input) trace
        change Recovery.check input r.calls = .ok r.note at replay
        simpa only [input, OutputView.input, bytes] using replay
      have row : SaplingRecovery.RowAssociated v digest start out (Row.trace ⟨.modern v, .v2, v.branch⟩ digest r) := by
        exact ⟨rfl, rfl, rfl, hRow.index_eq, by simp [Row.trace, hRow.output_eq, OutputView.span],
          by simp [Row.trace, hRow.output_eq, OutputView.span, bytes]⟩
      have first : SaplingRecovery.checkRow v digest start out
          (r.trace ⟨.modern v, .v2, v.branch⟩ digest) r.project = .ok () := by
        have summary : r.project = r.note.project start := congrArg r.note.project hRow.index_eq
        rw [SaplingRecovery.checkRow, ite_eq_left row]
        simp only [Row.trace, check, eq_self, ite_true, ite_eq_left summary]
      simpa only [List.map_cons, SaplingRecovery.checkRows, first, bind, Except.bind] using ih hRest

/-- The old comparison path is unchanged. For owned modern replies it can
consume the local conversation; for V4 only the recovery summaries enter the
legacy fold and full plaintext remains in the locally produced rows. -/
theorem SourceProduced.check_compatibility {projection : MixedBlockProjection.Projection}
    {prepared : Prepared} {job : Job} {p : Produced} {receipts : List Receipt}
    (h : SourceProduced projection prepared job p)
    (responses : SaplingRecovery.responses receipts = [p.receipt])
    (other : ∀ r ∈ receipts, r.job.kind ≠ .coinbaseRecovery → r.saplingRecovery = []) :
    SaplingRecovery.check projection prepared receipts p.outputs = .ok () := by
  obtain ⟨tx, _, bound⟩ := h.selected.projected
  obtain ⟨exactJob, scheduled, _, _, _, _, _, enabled, version, branch, allowed, _, _, _, _, _, commitments, nonempty⟩ := bound
  have expected : p.job = SaplingRecovery.expected prepared := h.job_eq.trans exactJob
  have raw : p.job.rawSha256 = prepared.block.rawSha256 := by rw [expected]; rfl
  have sameKind : (JobKind.coinbaseRecovery == JobKind.coinbaseRecovery) = true := rfl
  have notForeignKind : (JobKind.coinbaseRecovery != JobKind.coinbaseRecovery) = false := rfl
  have noForeign : receipts.any (fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) = false := by
    simp only [List.any_eq_false]
    intro r mem
    by_cases k : r.job.kind = .coinbaseRecovery
    · simp [k, notForeignKind]
    · simp [other r mem k]
  cases p with
  | mk pj source rows =>
    cases source with
    | mk transaction sv sb =>
      cases transaction with
      | v4 v =>
        have old : SaplingRecovery.selected projection = none := by
          simp [SaplingRecovery.selected, h.selected.original, TransactionView.original]
        apply (SaplingRecovery.legacy old).mpr
        intro r mem
        by_cases k : r.job.kind = .coinbaseRecovery
        · have inResponses : r ∈ SaplingRecovery.responses receipts := by
            exact List.mem_filter.mpr ⟨mem, by simpa only [k] using sameKind⟩
          rw [responses, List.mem_singleton] at inResponses
          subst r
          rfl
        · exact other r mem k
      | modern v =>
        have supported : (TransactionView.modern v).original = v.supported := by cases v <;> rfl
        have modern := SaplingRecovery.selected_iff.mpr (supported ▸ h.selected.original)
        have policy : v.branch = sb ∧ sv = .v2 := allowed
        obtain ⟨branch_eq, rfl⟩ := policy
        subst sb
        have version : prepared.effective.sapling.plaintextVersion = 2 := version
        have nonempty : (componentOf v).outputs ≠ [] := by
          intro no
          apply nonempty
          simpa [TransactionView.outputs, no] using commitments.symm
        have compat := checkRows_modern v prepared.block.rawSha256 h.rows
        change v.branch = Zcash.Upgrades.Historical.branchId prepared.era at branch
        change pj = SaplingRecovery.expected prepared at expected
        change pj.rawSha256 = prepared.block.rawSha256 at raw
        have scheduled' : SaplingRecovery.jobs prepared = [pj] :=
          scheduled.trans (congrArg (fun j => [j]) h.job_eq.symm)
        have expectedRaw : (SaplingRecovery.expected prepared).rawSha256 = prepared.block.rawSha256 := rfl
        simpa [SaplingRecovery.check, noForeign, modern, nonempty, responses, enabled, version,
          branch, scheduled', expected, expectedRaw, Produced.receipt, Produced.outputs] using compat

end Zcash.Validation.Historical.LocalSaplingRecovery
