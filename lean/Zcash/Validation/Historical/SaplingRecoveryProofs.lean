module

public import Zcash.Validation.Historical.SaplingRecoveryExec
public import Zcash.Pools.Sapling.Recovery.ReplayProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Types Zcash.Upgrades.Historical
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

/-- Readback includes the actual replay at this ordinal, not merely existence
of some authenticated note with the same recipient and value. -/
def Replayed (p : Recovery.Primitives) (v : TxView) (digest : Hash32) (start : Nat)
    (views : List WireV5.Output.View) (traces : List Recovery.Trace) (outputs : List RecoveredOutput) : Prop :=
  ∀ {i : Nat} {a}, views[i]? = some a →
    ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧
      Entry p v digest (start + i) a t o n ∧ Recovery.check (a.materialize v.bytes) t.calls = .ok n

private theorem checkRow_sound {p : Recovery.Primitives} {v : TxView} {digest : Hash32}
    {i : Nat} {a : WireV5.Output.View} {t : Recovery.Trace} {o : RecoveredOutput}
    (truth : Recovery.Truthful p t.calls) (ok : checkRow v digest i a t o = .ok ()) :
    ∃ n, Entry p v digest i a t o n ∧ Recovery.check (a.materialize v.bytes) t.calls = .ok n := by
  unfold checkRow at ok
  generalize ran : Recovery.check (a.materialize v.bytes) t.calls = recovered at ok
  split at ok
  · next bound =>
    cases recovered with
    | error => cases ok
    | ok n =>
      simp only at ok
      split at ok
      · next sdk =>
        split at ok
        · next summary =>
          obtain ⟨block, branch, version, ordinal, offset, bytes⟩ := bound
          exact ⟨n, ⟨block, branch, version, ordinal, offset, bytes, Recovery.check_sound truth ran,
            sdk, summary⟩, rfl⟩
        · cases ok
      · cases ok
  · cases ok

theorem checkRows_sound {p : Recovery.Primitives} {v : TxView} {digest : Hash32}
    {start : Nat} {views : List WireV5.Output.View} {traces : List Recovery.Trace}
    {outputs : List RecoveredOutput} (truth : ∀ t ∈ traces, Recovery.Truthful p t.calls)
    (ok : checkRows v digest start views traces outputs = .ok ()) :
    traces.length = views.length ∧ outputs.length = views.length ∧
      Replayed p v digest start views traces outputs := by
  induction views generalizing start traces outputs with
  | nil => cases traces <;> cases outputs <;> simp [checkRows, Replayed] at ok ⊢
  | cons a rest ih =>
    cases traces with
    | nil => cases outputs <;> simp [checkRows] at ok
    | cons t traces =>
      cases outputs with
      | nil => simp [checkRows] at ok
      | cons o outputs =>
        rw [checkRows] at ok
        cases one : checkRow v digest start a t o with
        | error e => rw [one] at ok; contradiction
        | ok u =>
          cases u
          rw [one] at ok
          obtain ⟨lenT, lenO, atIndex⟩ := ih (fun u mem => truth u (List.mem_cons_of_mem _ mem))
            (start := start + 1) (outputs := outputs) ok
          refine ⟨by simp [lenT], by simp [lenO], ?_⟩
          intro i output found
          cases i with
          | zero =>
            have eq : a = output := Option.some.inj found
            subst output
            obtain ⟨n, entry, ran⟩ := checkRow_sound (truth t (by simp)) one
            exact ⟨t, o, n, rfl, rfl, entry, ran⟩
          | succ i =>
            obtain ⟨u, w, note, atU, atW, entry, run⟩ := atIndex (i := i) found
            exact ⟨u, w, note, atU, atW, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using entry, run⟩

theorem selected_iff {projection : MixedBlockProjection.Projection} {v : TxView} :
    selected projection = some v ↔ projection.view.transactions.head? = some v.supported := by
  unfold selected
  cases projection.view.transactions.head? with
  | none => simp
  | some tx => cases tx <;> cases v <;> simp [TxView.supported]

variable {p : Recovery.Primitives} {projection : MixedBlockProjection.Projection}
  {prepared : Prepared} {receipts : List Receipt} {outputs : List RecoveredOutput} {v : TxView}

theorem present (truth : Truthful p receipts) (ok : check projection prepared receipts outputs = .ok ())
    (active : selected projection = some v) (nonempty : (componentOf v).outputs ≠ []) :
    prepared.effective.sapling.coinbaseNotes = true ∧ prepared.effective.sapling.plaintextVersion = 2 ∧
    v.branch = branchId prepared.era ∧ ∃ r : Receipt, jobs prepared = [r.job] ∧
      responses receipts = [r] ∧ r.job = expected prepared ∧ r.ok = true ∧ r.recoveredOutputs = outputs ∧
      Inventory p v prepared.block.rawSha256 r.saplingRecovery outputs ∧
      Replayed p v prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery outputs := by
  simp only [check, active, ite_eq_right nonempty] at ok
  split at ok
  · contradiction
  · cases replies : responses receipts with
    | nil => simp [replies] at ok
    | cons r rs =>
      cases rs with
      | cons s rest => simp [replies] at ok
      | nil =>
        rw [replies] at ok
        simp only at ok
        split at ok
        · next bound =>
          obtain ⟨enabled, version, branch, scheduled, same, success, summary⟩ := bound
          have mem : r ∈ receipts := (List.mem_filter.mp (show r ∈ responses receipts by simp [replies])).1
          have kind : r.job.kind = .coinbaseRecovery := by rw [same]; rfl
          obtain ⟨lenT, lenO, aligned⟩ := checkRows_sound (truth r mem kind) ok
          refine ⟨enabled, version, branch, r, scheduled, rfl, same, success, summary, ⟨lenT, lenO, ?_⟩, aligned⟩
          intro i a found
          obtain ⟨t, o, n, row, dto, entry, _⟩ := aligned found
          exact ⟨t, o, n, row, dto, by simpa only [Nat.zero_add] using entry⟩
        · contradiction

theorem absent (ok : check projection prepared receipts outputs = .ok ())
    (active : selected projection = some v) (empty : (componentOf v).outputs = []) :
    jobs prepared = [] ∧ responses receipts = [] ∧ outputs = [] := by
  simp only [check, active, ite_eq_left empty] at ok
  split at ok
  · contradiction
  · split at ok <;> first | assumption | contradiction

theorem legacy (old : selected projection = none) :
    check projection prepared receipts outputs = .ok () ↔ ∀ r ∈ receipts, r.saplingRecovery = [] := by
  simp only [check, old]
  constructor
  · intro ok
    split at ok
    · contradiction
    · split at ok
      · next h => simpa using h
      · contradiction
  · intro empty
    have noForeign : receipts.any (fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) = false := by
      simp only [List.any_eq_false]
      intro r mem
      simp [empty r mem]
    simpa [noForeign] using empty

end Zcash.Validation.Historical.SaplingRecovery
