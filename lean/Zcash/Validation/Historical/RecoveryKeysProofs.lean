module

public import Zcash.Validation.Historical.RecoveryKeys
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.SaplingRecoveryProofs
public import Zcash.Pools.Sapling.Recovery.KeysProofs
public import Zcash.Pools.Orchard.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Types Zcash.Primitives.Historical Zcash.Upgrades.Historical
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

abbrev silent : Observe Id := fun _ _ _ _ _ => ()

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

open Zcash.Pools.Sapling.Recovery in
/-- The selected note is the actual successful replay on the selected row.
    Raw replay remains valid on that same row and identifies the same note. -/
def SaplingEntries (p : Primitives) (v : TxView) (digest : Hash32) (start : Nat)
    (views : List Sapling) (traces : List Trace) (outputs : List RecoveredOutput)
    (more : Answers := fun _ => none) : Prop :=
  ∀ {i a}, views[i]? = some a → ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧
    SaplingRecovery.Entry (keyPrimitives p) v digest (start + i) a t o n ∧
    Zcash.Pools.Sapling.Recovery.check (a.materialize v.bytes) t.calls = .ok n ∧
    checkKeys (a.materialize v.bytes) t.calls more = .ok n

open Zcash.Pools.Sapling.Recovery in
private theorem sapling_cons (job : Job) (v : TxView) (digest : Hash32) (start : Nat)
    (a : Sapling) (t : Trace) (o : RecoveredOutput) (as : List Sapling) (ts : List Trace) (os : List RecoveredOutput)
    (more : Answers) :
    saplingRowsM silent job v digest start (a :: as) (t :: ts) (o :: os) more =
      if SaplingRecovery.RowAssociated v digest start a t then
        match checkKeys (a.materialize v.bytes) t.calls more with
        | .error e => .error (.primitive e)
        | .ok n =>
          if t.sdkPlaintext ≠ n.plaintext then .error .plaintext
          else if o ≠ n.project start then .error .summary
          else saplingRowsM silent job v digest (start + 1) as ts os more
      else .error .association := by
  by_cases associated : SaplingRecovery.RowAssociated v digest start a t
  · rw [saplingRowsM, ite_eq_left associated, ite_eq_left associated]
    simp only [checkKeys, bind, pure]
    have observers : (fun (op : Operation) => silent ⟨job, t.branchId, t.format, start, t.start, t.output⟩
        op.role op.input) = (fun _ _ _ => ()) := rfl
    rw [observers]
    cases checkKeysM (m := Id) (fun _ _ _ => ()) (a.materialize v.bytes) t.calls more <;> rfl
  · rw [saplingRowsM, ite_eq_right associated, ite_eq_right associated]
    rfl

open Zcash.Pools.Sapling.Recovery in
theorem saplingRows_exact {p : Primitives} {more : Answers} {v digest start as ts os job}
    (covered : ∀ t ∈ ts, Covers more p t.calls)
    (ok : saplingRowsM silent job v digest start as ts os more = .ok ()) :
    ts.length = as.length ∧ os.length = as.length ∧ SaplingEntries p v digest start as ts os more := by
  induction as generalizing start ts os with
  | nil => cases ts <;> cases os <;> simp [saplingRowsM, SaplingEntries] at ok ⊢
  | cons a as ih =>
    match ts, os with
    | [], _ => simp [saplingRowsM] at ok
    | _ :: _, [] => simp [saplingRowsM] at ok
    | t :: ts, o :: os =>
      rw [sapling_cons] at ok
      split at ok
      · next bound =>
        cases replayed : checkKeys (a.materialize v.bytes) t.calls more with
        | error e => rw [replayed] at ok; cases ok
        | ok n =>
          rw [replayed] at ok
          simp only at ok
          split at ok
          · cases ok
          · next sdk =>
            split at ok
            · cases ok
            · next summary =>
              have related := checkSelected_sound (covered t (by simp)) replayed
              obtain ⟨lenT, lenO, aligned⟩ := ih (fun u mem => covered u (List.mem_cons_of_mem _ mem)) ok
              refine ⟨by simp [lenT], by simp [lenO], ?_⟩
              intro i output found
              cases i with
              | zero =>
                cases Option.some.inj found
                obtain ⟨block, branch, version, ordinal, offset, raw⟩ := bound
                exact ⟨t, o, n, rfl, rfl, ⟨block, branch, version, by simpa using ordinal, offset, raw,
                  related.1, Decidable.not_not.mp sdk, Decidable.not_not.mp summary⟩,
                  related.2, replayed⟩
              | succ i =>
                obtain ⟨u, w, note, atU, atW, entry, plain, keyed⟩ := aligned (i := i) found
                exact ⟨u, w, note, atU, atW, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using entry, plain, keyed⟩
      · contradiction

open Zcash.Pools.Orchard.Recovery in
def IronwoodEntries (p : Primitives) (v : Zcash.Transaction.V6.View) (digest : Hash32) (start : Nat)
    (views : List Action) (traces : List Trace) (outputs : List RecoveredOutput)
    (more : Answers := fun _ => none) : Prop :=
  ∀ {i a}, views[i]? = some a → ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧
    IronwoodRecovery.Entry (keyPrimitives p) v.bytes digest v.branchId.toNat (start + i) a t o n ∧
    checkKeys (a.materialize v.bytes) t.calls more = .ok n

open Zcash.Pools.Orchard.Recovery in
theorem ironwoodRows_exact {p : Primitives} {more : Answers} {v digest start as ts os job}
    (covered : ∀ t ∈ ts, Covers more p t.calls)
    (ok : ironwoodRowsM silent job v digest start as ts os more = .ok ()) :
    ts.length = as.length ∧ os.length = as.length ∧ IronwoodEntries p v digest start as ts os more := by
  induction as generalizing start ts os with
  | nil => cases ts <;> cases os <;> simp [ironwoodRowsM, IronwoodEntries] at ok ⊢
  | cons a as ih =>
    match ts, os with
    | [], _ => simp [ironwoodRowsM] at ok
    | _ :: _, [] => simp [ironwoodRowsM] at ok
    | t :: ts, o :: os =>
      rw [ironwoodRowsM] at ok
      split at ok
      · next bound =>
        change (match checkKeys (a.materialize v.bytes) t.calls more with
          | .error e => .error (IronwoodRecovery.Error.primitive e)
          | .ok n => if t.sdkPlaintext ≠ n.plaintext then .error .plaintext
            else if o ≠ n.project start then .error .summary
            else ironwoodRowsM silent job v digest (start + 1) as ts os more : Except IronwoodRecovery.Error Unit) = .ok () at ok
        split at ok
        · contradiction
        · next n replayed =>
          split at ok
          · contradiction
          · next sdk =>
            split at ok
            · contradiction
            · next summary =>
              have related := checkSelected_sound (covered t (by simp)) replayed
              obtain ⟨lenT, lenO, aligned⟩ := ih (fun u mem => covered u (List.mem_cons_of_mem _ mem)) ok
              refine ⟨by simp [lenT], by simp [lenO], ?_⟩
              intro i action found
              cases i with
              | zero =>
                cases Option.some.inj found
                obtain ⟨block, branch, ordinal, raw⟩ := bound
                exact ⟨t, o, n, rfl, rfl, ⟨block, branch, by simpa using ordinal, raw,
                  related, Decidable.not_not.mp sdk,
                    Decidable.not_not.mp summary⟩, replayed⟩
              | succ i =>
                obtain ⟨u, w, note, atU, atW, entry, keyed⟩ := aligned (i := i) found
                exact ⟨u, w, note, atU, atW, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using entry, keyed⟩
      · contradiction

private theorem positiveShape {p : Prepared} {jobs : List Job} {receipts : List Receipt}
    (shaped : ExactNativeReceiptShapes p jobs receipts) : receipts.map (·.job) = jobs ∧ receipts.all (·.ok) = true := by
  induction jobs generalizing receipts with
  | nil => cases receipts <;> simp_all [ExactNativeReceiptShapes]
  | cons job jobs ih =>
    cases receipts with
    | nil => simp [ExactNativeReceiptShapes] at shaped
    | cons r rs =>
      obtain ⟨head, tail⟩ := shaped
      obtain ⟨binding, success, _⟩ := head.1
      obtain ⟨next, successes⟩ := ih tail
      exact ⟨by simp [binding, next], by simp [success, successes]⟩

open Zcash.Commitments.Historical

local instance : ReflBEq Output where
  rfl := fun {x} => by
    cases x
    change instBEqOutput.beq _ _ = true
    simp [instBEqOutput.beq]

local instance : ReflBEq SproutAnchorTree where
  rfl := fun {x} => by
    cases x
    change instBEqSproutAnchorTree.beq _ _ = true
    simp [instBEqSproutAnchorTree.beq]

local instance : ReflBEq HistoryPeak where
  rfl := fun {x} => by
    cases x
    change instBEqHistoryPeak.beq _ _ = true
    simp [instBEqHistoryPeak.beq]

local instance : ReflBEq History where
  rfl := fun {x} => by
    cases x
    change instBEqHistory.beq _ _ = true
    simp [instBEqHistory.beq]

private theorem job_refl (job : Job) : (job == job) = true := by
  cases job with
  | mk kind =>
    change instBEqJob.beq _ _ = true
    simp [instBEqJob.beq]
    cases kind <;> rfl

private theorem jobs_refl (jobs : List Job) : (jobs == jobs) = true := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    change ((j == j) && (js == js)) = true
    simp [job_refl, ih]

/-- Check the reached pools before the failed job's summary association. -/
theorem failedPrefix {scope : MixedBlockValidation.Prepared} {receipts}
    (bound : exactFailedPrefix scope.prepared scope.prepared.jobs receipts = true) (profile : Profile := {}) :
    check scope receipts profile =
      match checkSaplingM silent scope receipts profile with
      | .error e => .error (.saplingRecovery e)
      | .ok () => checkTerminal receipts (checkIronwoodM silent scope receipts profile) := by
  simp only [check, checkM, MixedBlockValidation.ReceiptMode.jobs, bound, Bool.or_true, ite_true, bind, pure]
  rfl

/-- A foreign summary is a provider fault, not the native job's negative verdict. -/
theorem failedSummary {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {r : Receipt} {profile : Profile}
    (bound : exactFailedPrefix scope.prepared scope.prepared.jobs receipts = true)
    (last : receipts.getLast? = some r) (negative : r.ok = false) (summary : r.recoveredOutputs ≠ [])
    (sapling : checkSaplingM silent scope receipts profile = .ok ())
    (ironwood : checkIronwoodM silent scope receipts profile = .ok ()) :
    check scope receipts profile = .error (.completion .receipt) := by
  rw [failedPrefix bound profile, sapling]
  simp [checkTerminal, ironwood, last, negative, summary]

/-- The selected successful receipt sequence cannot skip either replay. -/
theorem checkedPools {scope : MixedBlockValidation.Prepared} {receipts profile mode}
    (shape : ExactNativeReceiptShapes scope.prepared (mode.jobs scope) receipts)
    (ok : check scope receipts profile mode = .ok ()) :
    checkSaplingM silent scope receipts profile mode = .ok () ∧
      checkIronwoodM silent scope receipts profile mode = .ok () := by
  obtain ⟨binding, success⟩ := positiveShape shape
  cases s : checkSaplingM silent scope receipts profile mode with
  | error e => simp [check, checkM, binding, success, jobs_refl, s] at ok
  | ok u =>
    cases u
    cases i : checkIronwoodM silent scope receipts profile mode with
    | error e =>
      simp [check, checkM, checkTerminal, binding, success, jobs_refl, s, i] at ok
    | ok u => cases u; exact ⟨rfl, rfl⟩

open Zcash.Pools.Sapling.Recovery in
/-- The concrete gate authenticates the same rows as the completion check.
    The latter establishes scheduling and installation, not operation truth. -/
theorem saplingSelectedRows {scope : MixedBlockValidation.Prepared} {receipts profile mode v r outputs}
    {p : Primitives}
    (gate : checkSaplingM silent scope receipts profile mode = .ok ())
    (ordinary : SaplingRecovery.check scope.commitments.projection scope.prepared receipts outputs = .ok ())
    (selected : SaplingRecovery.selected scope.commitments.projection = some v)
    (nonempty : (componentOf v).outputs ≠ []) (response : SaplingRecovery.responses receipts = [r])
    (covered : ∀ t ∈ r.saplingRecovery, Covers profile.sapling p t.calls) :
    scope.prepared.effective.sapling.coinbaseNotes = true ∧
    scope.prepared.effective.sapling.plaintextVersion = 2 ∧ v.branch = branchId scope.prepared.era ∧
    SaplingRecovery.jobs scope.prepared = [r.job] ∧ r.job = SaplingRecovery.expected scope.prepared ∧
    r.ok = true ∧ r.recoveredOutputs = outputs ∧
    SaplingRecovery.Inventory (keyPrimitives p) v scope.prepared.block.rawSha256 r.saplingRecovery outputs ∧
    SaplingRecovery.Replayed (keyPrimitives p) v scope.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery outputs ∧
    SaplingEntries p v scope.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery outputs profile.sapling := by
  unfold SaplingRecovery.check at ordinary
  split at ordinary
  · contradiction
  · rename_i absent
    have foreign : (receipts.any fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) = false := by
      simpa using absent
    simp only [selected, ite_eq_right nonempty, response] at ordinary
    split at ordinary
    · next bound =>
      obtain ⟨enabled, version, branch, scheduled, boundJob, success, summary⟩ := bound
      have notEmpty := List.isEmpty_eq_false_iff.mpr nonempty
      have rows : saplingRowsM silent r.job v scope.prepared.block.rawSha256 0 (componentOf v).outputs
          r.saplingRecovery r.recoveredOutputs profile.sapling = .ok () := by
        simpa [checkSaplingM, foreign, selected, notEmpty, response, success, enabled, version, branch, scheduled,
          boundJob] using gate
      obtain ⟨count, outputCount, entries⟩ := saplingRows_exact covered rows
      rw [summary] at outputCount entries
      refine ⟨enabled, version, branch, scheduled, boundJob, success, summary, ⟨count, outputCount, ?_⟩, ?_, entries⟩
      · intro i a found
        obtain ⟨t, o, n, trace, output, entry, _, _⟩ := entries found
        exact ⟨t, o, n, trace, output, by simpa only [Nat.zero_add] using entry⟩
      · intro i a found
        obtain ⟨t, o, n, trace, output, entry, plain, _⟩ := entries found
        exact ⟨t, o, n, trace, output, entry, plain⟩
    · contradiction

/-- The normal finisher is not bypassed by the key profile. -/
theorem finish_checked {hash sinsemilla pedersen scope receipts result profile}
    (ok : finish hash sinsemilla pedersen scope receipts profile = .ok result) :
    check scope receipts profile = .ok () ∧ MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
  cases checked : check scope receipts profile with
  | error e => simp [finish, checked] at ok
  | ok u => cases u; exact ⟨rfl, by simpa [finish, checked] using ok⟩

theorem finishM_checked {blake history note sapling job noteJob scope receipts result profile}
    (ok : finishM (m := Id) blake history note sapling job noteJob scope receipts profile = .ok result) :
    check scope receipts profile = .ok () ∧
      MixedBlockValidation.finishM (m := Id) blake history note sapling job noteJob scope receipts = .ok result := by
  cases checked : check scope receipts profile with
  | error e => simp [finishM, checked] at ok
  | ok u => cases u; exact ⟨rfl, by simpa [finishM, checked] using ok⟩

open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful) in
open Zcash.Commitments.History (HashCall) in
theorem staged_success_pure (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (blake : List Request → List Reply) (truth : ∀ requests, Truthful hash requests (blake requests))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, history call request = .ok replies → Truthful hash [request] replies)
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    {job noteJob scope receipts result profile}
    (ok : finishM (m := Id) blake history note sapling job noteJob scope receipts profile = .ok result) :
    finish hash sinsemilla pedersen scope receipts profile = .ok result := by
  obtain ⟨checked, staged⟩ := finishM_checked ok
  have installed := MixedBlockValidation.finishM_success_truthful hash blake truth history historyTruth
    note noteTruth sapling saplingTruth job noteJob scope receipts result staged
  simpa [finish, checked] using installed

theorem refusal_retains {scope receipts error profile} (no : check scope receipts profile = .error error)
    (before : State) (hash sinsemilla pedersen blake history note sapling job noteJob) :
    MixedBlockValidation.publishState before (finish hash sinsemilla pedersen scope receipts profile) = before ∧
      MixedBlockValidation.publishState before (finishM (m := Id) blake history note sapling job noteJob scope receipts profile) = before := by
  simp [finish, finishM, no, MixedBlockValidation.publishState]

end Zcash.Validation.Historical.RecoveryKeys
