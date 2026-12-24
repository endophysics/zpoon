module

public import Zcash.Experimental.NU8.Resources.PreflightProjection

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PreflightWork

/-- Logical units at the preflight entry boundary. `decode` counts entries to
    the complete block decoder, including a failed entry; it does not price
    work inside that decoder. `callbacks` counts entries to the four policy
    list owners, including the callback returning an error. `elements` counts
    elements produced by the two successful prefixes of `mapM`. Neither unit
    by themselves price work inside the callback. `oldAdmission` and `v7Decode` count the
    corresponding preparation-owner entries, including a failed one; they
    do not price their internals. `planFragments` and `planFragmentBytes`
    count logical literal occurrences and their sizes in constructed digest
    plans, not physical allocation, intermediate buffers, or Fits traversal.
    `admissionBytes` and `unlockingBytes` count SourceWalk's specified
    projection payloads; `sigopEntries` counts instruction-decoder entries. -/
inductive Unit where
  | decode | callbacks | elements | oldAdmission | v7Decode
  | planFragments | planFragmentBytes | admissionBytes | unlockingBytes | sigopEntries
  deriving DecidableEq, Repr

abbrev Cost := Unit → Nat

def Below (a b : Cost) : Prop := ∀ i, a i ≤ b i

structure Run where
  result : Except Policy.Failure Policy.Flight
  spent : Cost

/-- The decoder is called exactly when the initial raw-size guard passes.
    The remaining coordinates are the structurally metered SourceWalk
    execution, including the last failing callback. -/
def run (d : Policy.Deployment) (q : Block.Input) : Run :=
  let r := SourceWalk.run d q
  ⟨r.result, fun i => match i with
    | .decode => if q.cursor.remaining > 2_000_000 then 0 else 1
    | .callbacks => r.work.calls
    | .elements => r.work.elements
    | .oldAdmission => PreflightSchedule.spent d q PreflightSchedule.oldAdmissionEntry
    | .v7Decode => PreflightSchedule.spent d q PreflightSchedule.decodeEntry
    | .planFragments => PreflightSchedule.spent d q
        (PreflightSchedule.fragments false (fun _ => 1) q.budget)
    | .planFragmentBytes => PreflightSchedule.spent d q
        (PreflightSchedule.fragments false ByteArray.size q.budget)
    | .admissionBytes => PreflightProjection.admissionSpent d q
    | .unlockingBytes => PreflightProjection.unlockingSpent d q
    | .sigopEntries => PreflightProjection.sigopEntries d q⟩

/-- The count budget bounds each of the four policy-owned list passes.
    Fragment envelopes use the decoded inputs before Fits; projection and
    sigop envelopes use all projected transactions before admission and
    limits inspection, without requiring final preflight success. -/
def budget (d : Policy.Deployment) (q : Block.Input) : Cost
  | .decode => 1
  | .callbacks => 4 * q.countBudget
  | .elements => 4 * q.countBudget
  | .oldAdmission => PreflightSchedule.envelope q PreflightSchedule.oldAdmissionEntry
  | .v7Decode => PreflightSchedule.envelope q PreflightSchedule.decodeEntry
  | .planFragments => PreflightSchedule.envelope q
      (PreflightSchedule.fragments true (fun _ => 1) q.budget)
  | .planFragmentBytes => PreflightSchedule.envelope q
      (PreflightSchedule.fragments true ByteArray.size q.budget)
  | .admissionBytes => PreflightProjection.admissionBudget d q
  | .unlockingBytes => PreflightProjection.unlockingBudget d q
  | .sigopEntries => PreflightProjection.sigopBudget d q

theorem bound (d : Policy.Deployment) (q : Block.Input) :
    (run d q).result = Policy.preflight d q ∧
      Below (run d q).spent (budget d q) := by
  constructor
  · exact SourceWalk.run_result d q
  · intro i
    cases i with
    | decode => simp only [run, budget]; split <;> omega
    | callbacks => exact SourceWalk.run_call_bound d q
    | elements => exact SourceWalk.run_element_bound d q
    | oldAdmission => exact PreflightSchedule.spent_bound d q _
    | v7Decode => exact PreflightSchedule.spent_bound d q _
    | planFragments => exact PreflightSchedule.fragment_spent_bound d q _
    | planFragmentBytes => exact PreflightSchedule.fragment_spent_bound d q _
    | admissionBytes => exact PreflightProjection.admission_bound d q
    | unlockingBytes => exact PreflightProjection.unlocking_bound d q
    | sigopEntries => exact PreflightProjection.sigop_bound d q

/-- Conservative complete schedules for every plan built by an entered
    preparation call. Their lengths represent prospective digest inputs, not
    primitive calls, byte copies, or exact Fits node visits. On an old
    transaction the authorization tree may not be entered if the identity
    check fails; the complete schedule remains a reservation. These are
    distinct from the fragment occurrences in `run.spent`. -/
def scheduleNodesReserved (d : Policy.Deployment) (q : Block.Input) : Nat :=
  PreflightSchedule.spent d q (fun x => (PreflightSchedule.lengths q.budget x).length)

def scheduleBytesReserved (d : Policy.Deployment) (q : Block.Input) : Nat :=
  PreflightSchedule.spent d q (fun x => (PreflightSchedule.lengths q.budget x).sum)

theorem scheduleNodes_bound (d : Policy.Deployment) (q : Block.Input) :
    scheduleNodesReserved d q ≤ PreflightSchedule.envelope q
      (fun x => (PreflightSchedule.lengths q.budget x).length) :=
  PreflightSchedule.spent_bound d q _

theorem scheduleBytes_bound (d : Policy.Deployment) (q : Block.Input) :
    scheduleBytesReserved d q ≤ PreflightSchedule.envelope q
      (fun x => (PreflightSchedule.lengths q.budget x).sum) :=
  PreflightSchedule.spent_bound d q _

/-- The specific SourceWalk projection payload observations; these do not
    include all source extraction or physical allocation. -/
abbrev admissionBytes := PreflightProjection.admissionSpent
abbrev unlockingBytes := PreflightProjection.unlockingSpent

theorem admissionBytes_bound (d : Policy.Deployment) (q : Block.Input) :
    admissionBytes d q ≤ PreflightProjection.admissionBudget d q :=
  PreflightProjection.admission_bound d q

theorem unlockingBytes_bound (d : Policy.Deployment) (q : Block.Input) :
    unlockingBytes d q ≤ PreflightProjection.unlockingBudget d q :=
  PreflightProjection.unlocking_bound d q

abbrev sigopsInput := PreflightProjection.sigopsInput
abbrev sigopsScripts := PreflightProjection.sigopsScripts
abbrev sigopsSteps := PreflightProjection.sigopsSteps
abbrev sigopsBytes := PreflightProjection.sigopsBytes

def sigopsValue (scripts : List ByteArray) : Nat :=
  (scripts.map fun s =>
    (SourceWalk.sigopsFrom .legacy s s.size 0 0 0).1).sum

theorem sigopsValue_eq (scripts : List ByteArray) :
    sigopsValue scripts =
      (scripts.map (Zcash.Pools.Transparent.Script.count .legacy)).sum := by
  induction scripts with
  | nil => rfl
  | cons s scripts ih =>
    simp only [sigopsValue, List.map_cons, List.sum_cons] at *
    rw [(SourceWalk.sigops_refines .legacy s).1, ih]

theorem staticLegacy_eq (xs : List Policy.Tx) :
    (xs.map (fun x => sigopsValue (sigopsScripts x))).sum =
      Policy.staticLegacy xs := by
  simp only [sigopsValue_eq, sigopsScripts, PreflightProjection.sigopsScripts,
    List.map_append, List.sum_append, Policy.staticLegacy]
  rfl

theorem sigopsSteps_bound (scripts : List ByteArray) :
    sigopsSteps scripts ≤ sigopsBytes scripts :=
  PreflightProjection.sigopsSteps_bound scripts

/-- Instruction-decoder entries in the actual static-sigop scan, including
    a final malformed instruction. This count excludes script extraction and
    the per-instruction work of the decoder. -/
abbrev sigopEntries := PreflightProjection.sigopEntries

/-- Selected from all projected scripts before admission and limits checks;
    this is not a bound for all source materialization. -/
abbrev sigopAllowance := PreflightProjection.sigopBudget

theorem sigopEntries_bound (d : Policy.Deployment) (q : Block.Input) :
    sigopEntries d q ≤ sigopAllowance d q :=
  PreflightProjection.sigop_bound d q

private def payload (r : SourceWalk.Meter α) := (r.work.admissionBytes,r.work.unlockingBytes)

private def joinBytes (x y : Nat × Nat) := (x.1 + y.1,x.2 + y.2)

private theorem payload_chain (x : SourceWalk.Meter α) (next : α → SourceWalk.Meter β) :
    payload (SourceWalk.chain x next) =
      match x.result with
      | .error _ => payload x
      | .ok v => joinBytes (payload x) (payload (next v)) := by
  cases h : x.result <;> simp only [SourceWalk.chain,h] <;> rfl

set_option maxHeartbeats 900000 in
/-- The extra prefix selectors are not free witnesses. Both payloads use
exactly the lists reached by the original execution, including a failure
inside admission, a limits failure and a rejecting final sigop check. -/
theorem payload_eq (d : Policy.Deployment) (q : Block.Input) :
    ((run d q).spent .admissionBytes, (run d q).spent .unlockingBytes) =
      ((SourceWalk.run d q).work.admissionBytes, (SourceWalk.run d q).work.unlockingBytes) := by
  change (PreflightProjection.admissionSpent d q,PreflightProjection.unlockingSpent d q) =
    payload (SourceWalk.run d q)
  simp only [SourceWalk.run,payload_chain,SourceWalk.inspectStage_result,
    SourceWalk.mapStage_result,SourceWalk.admissionStage_result]
  simp only [PreflightProjection.admissionSpent,PreflightProjection.unlockingSpent,
    PreflightProjection.sigopsInput,PreflightProjection.projected,PreflightSchedule.entered,
    payload,SourceWalk.admissionStage,SourceWalk.mapStage,SourceWalk.inspectStage,
    SourceWalk.pureStage,SourceWalk.sigopsStage]
  by_cases size : q.cursor.remaining > 2_000_000
  · simp [size]
  simp only [size,↓reduceIte]
  cases decode : Block.Wire.decodeExactWithBudget q.countBudget q.cursor with
  | error => rfl
  | ok view =>
    simp only [Except.mapError,Except.toOption,bind,Option.bind]
    obtain ⟨selected,sel⟩ := show ∃ r, Policy.select d q.cursor view.header = r from ⟨_,rfl⟩
    cases selected with
    | error => simp [sel,joinBytes]
    | ok c =>
      simp only [sel]
      by_cases empty : view.transactions.isEmpty = true
      · simp [empty,joinBytes]
      by_cases many : view.transactions.length.nextPowerOfTwo >
          Zcash.Validation.Historical.MixedBlockCommitments.maxPaddedLeaves
      · simp [empty,many,joinBytes]
      simp only [empty,many,↓reduceIte]
      obtain ⟨fmt,format⟩ := show ∃ r, Policy.inspectAll (Policy.checkFormat c) view.transactions = r from ⟨_,rfl⟩
      cases fmt with
      | error => simp [format,joinBytes]
      | ok =>
        simp only [format,Bool.not_true,Bool.false_eq_true,↓reduceIte]
        obtain ⟨items,prep⟩ := show ∃ r, view.transactions.zipIdx.mapM (Block.prepare q.budget) = r from ⟨_,rfl⟩
        cases items with
        | error => simp [prep,joinBytes]
        | ok items =>
          simp only [prep]
          obtain ⟨txs,proj⟩ := show ∃ r, items.mapM Policy.project = r from ⟨_,rfl⟩
          cases txs with
          | error => simp [proj,joinBytes]
          | ok xs =>
            simp only [proj]
            cases Policy.inspectAll (Policy.inspectTx c) xs.zipIdx <;> cases Policy.checkLimits xs <;>
              simp [joinBytes] <;> split <;> simp

end Zcash.Experimental.NU8.Resources.PreflightWork
