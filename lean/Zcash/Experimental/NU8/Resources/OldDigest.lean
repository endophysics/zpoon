module

public import Zcash.Experimental.NU8.Resources.OldScript
public import Zcash.Experimental.NU8.Resources.Hash
public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.Identity.V5.Exec
public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Transaction.AuthorizationCommitment.V5.Exec
public import Zcash.Transaction.AuthorizationCommitment.V6.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.OldDigest

open Zcash.Transaction.Digest.V5
open Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical
open Zcash.Experimental.NU8.Resources

/- The ZIP-244 tree has one BLAKE invocation per node. Each child is a
32-byte digest, regardless of the primitive interpretation. -/
mutual
  def lengths (node : Node) : List Nat :=
    match node with
    | .hash _ _ leading children suffix =>
      childrenLengths children ++ [leading.size + 32 * children.length + suffix.size]
  termination_by structural node

  def childrenLengths (nodes : List Node) : List Nat :=
    match nodes with
    | [] => []
    | head :: tail => lengths head ++ childrenLengths tail
  termination_by structural nodes
end

def calls (node : Node) : Nat := (lengths node).length
def bytes (node : Node) : Nat := (lengths node).sum
def blocks (node : Node) : Nat := ((lengths node).map Hash.blakeBlocks).sum
theorem evaluated_children_length (hash : Interpretation) (nodes : List Node) :
    (Node.evalChildren hash nodes).length = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons head tail ih => simp [Node.evalChildren, ih]

/-- Every evaluated node's actual BLAKE preimage has the size recorded by
the selector, independent of the digests returned by the interpretation. -/
theorem node_message_size (hash : Interpretation) (leading suffix : ByteArray)
    (children : List Node) :
    (message leading (Node.evalChildren hash children) suffix).size =
      leading.size + 32 * children.length + suffix.size := by
  rw [Staged.message_size, evaluated_children_length]


/- Trace the inputs of the owner's pure Node.eval in the same child-first
order, retaining actual message lengths rather than assuming digest widths. -/
mutual
  def actualLengths (hash : Interpretation) (node : Node) : List Nat :=
    match node with
    | .hash _ _ leading children suffix =>
      actualChildrenLengths hash children ++
        [(message leading (Node.evalChildren hash children) suffix).size]
  termination_by structural node

  def actualChildrenLengths (hash : Interpretation) (nodes : List Node) : List Nat :=
    match nodes with
    | [] => []
    | head :: tail => actualLengths hash head ++ actualChildrenLengths hash tail
  termination_by structural nodes
end

mutual
  theorem actualLengths_eq (hash : Interpretation) (node : Node) :
      actualLengths hash node = lengths node := by
    cases node with
    | hash stage person leading children suffix =>
      simp [actualLengths, lengths, actualChildrenLengths_eq hash children,
        node_message_size]
  termination_by structural node

  theorem actualChildrenLengths_eq (hash : Interpretation) (nodes : List Node) :
      actualChildrenLengths hash nodes = childrenLengths nodes := by
    cases nodes with
    | nil => rfl
    | cons head tail =>
      simp [actualChildrenLengths, childrenLengths, actualLengths_eq hash head,
        actualChildrenLengths_eq hash tail]
  termination_by structural nodes
end

mutual
  theorem calls_eq_weight (node : Node) : calls node = (Staged.compile node).weight := by
    cases node with
    | hash stage person leading children suffix =>
      simp [calls, lengths, Staged.compile, Staged.Work.weight,
        children_length_eq_weight children, Nat.add_comm]
  termination_by structural node

  theorem children_length_eq_weight (nodes : List Node) :
      (childrenLengths nodes).length = Staged.Work.weightChildren (Staged.compileChildren nodes) := by
    cases nodes with
    | nil => rfl
    | cons head tail =>
      simp [childrenLengths, Staged.compileChildren, Staged.Work.weightChildren,
        ← calls_eq_weight head, calls, children_length_eq_weight tail]
  termination_by structural nodes
end

theorem actual_work (hash : Interpretation) (node : Node) :
    (actualLengths hash node).length = calls node ∧
    (actualLengths hash node).sum = bytes node ∧
    ((actualLengths hash node).map Hash.blakeBlocks).sum = blocks node := by
  simp [actualLengths_eq, calls, bytes, blocks]

/-- Original transaction roots, selected by the decoded source version.
Identity and authorization are separate trees and are not silently shared. -/
def identityTree (tx : ActionAuthorization.TxView) : Node :=
  match tx with
  | .v5 view => Zcash.Transaction.Identity.V5.tree view
  | .v6 view => Zcash.Transaction.Identity.V6.tree view

def authorizationTree (tx : ActionAuthorization.TxView) : Node :=
  match tx with
  | .v5 view => Zcash.Transaction.AuthorizationCommitment.V5.tree view
  | .v6 view => Zcash.Transaction.AuthorizationCommitment.V6.tree view

def transactionLengths (tx : ActionAuthorization.TxView) : List Nat :=
  lengths (identityTree tx) ++ lengths (authorizationTree tx)

theorem transaction_calls (tx : ActionAuthorization.TxView) :
    (transactionLengths tx).length =
      (Staged.compile (identityTree tx)).weight +
      (Staged.compile (authorizationTree tx)).weight := by
  simp only [transactionLengths, List.length_append]
  have a := calls_eq_weight (identityTree tx)
  have b := calls_eq_weight (authorizationTree tx)
  simp only [calls] at a b
  omega

/-- These trees are the exact inputs of the original transaction digest
owners; whether both roots are reached is a property of the calling route. -/
theorem identity_digest (hash : Interpretation) (tx : ActionAuthorization.TxView) :
    (identityTree tx).eval hash =
      match tx with
      | .v5 view => (Zcash.Transaction.Identity.V5.digest hash view).raw
      | .v6 view => (Zcash.Transaction.Identity.V6.digest hash view).raw := by
  cases tx <;> rfl

theorem authorization_digest (hash : Interpretation) (tx : ActionAuthorization.TxView) :
    (authorizationTree tx).eval hash =
      match tx with
      | .v5 view => (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view).raw
      | .v6 view => (Zcash.Transaction.AuthorizationCommitment.V6.digest hash view).raw := by
  cases tx <;> rfl

/-- The construction is selected for each original trial, not shared with a
modern V7 root or with a different signature in the same transaction. -/
def trialPlan (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) : Except ScriptDigest.Error ScriptDigest.Plan :=
  ScriptDigest.plan j.signing j.previous j.input trial

/-- Successful old-format signing plans can only be ZIP-244 trees. -/
theorem trialPlan_modern (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {plan}
    (h : trialPlan j trial = .ok plan) : ∃ node, plan = .modern node := by
  cases tx : j.tx with
  | v5 view =>
    simp only [trialPlan, ScriptDigest.plan, Zcash.Experimental.NU8.Acceptance.OldScript.Job.signing, tx] at h
    split at h
    · contradiction
    · cases tree : Zcash.Transaction.SignatureDigest.V5.tree view (ScriptDigest.context j.previous j.input trial) <;>
        simp [tree, Except.map, Except.mapError] at h
      exact ⟨_, h.symm⟩
  | v6 view =>
    simp only [trialPlan, ScriptDigest.plan, Zcash.Experimental.NU8.Acceptance.OldScript.Job.signing, tx] at h
    split at h
    · contradiction
    · cases tree : Zcash.Transaction.SignatureDigest.V6.tree view (ScriptDigest.context j.previous j.input trial) <;>
        simp [tree, Except.map, Except.mapError] at h
      exact ⟨_, h.symm⟩

/-- Production pure checker evaluates this exact per-trial tree. -/
theorem message_tree (hash : Interpretation)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    ScriptDigest.message hash j.signing j.previous j.input trial =
      .ok (.ready (node.eval hash)) := by
  change ScriptDigest.plan j.signing j.previous j.input trial = _ at plan
  simp [ScriptDigest.message, plan, bind, Except.bind, pure, Except.pure]

/-- The native collector dispatches that same tree with the original
occurrence, input and reached event ordinal in its signing scope. -/
theorem messageM_tree [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job ordinal : Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    ScriptDigest.messageM exchange job j.occurrence j.signing j.previous j.input ordinal trial true =
      (do
        let answer ← Staged.runSelectedM exchange
          (ScriptDigest.signingScope job j.occurrence j.input ordinal j.signing) node
        pure ((answer.map ScriptDigest.Demand.ready).mapError ScriptDigest.Error.schedule)) := by
  change ScriptDigest.plan j.signing j.previous j.input trial = _ at plan
  simp [ScriptDigest.messageM, Staged.runSelectedM, plan]

theorem messageM_tree_complete (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ reqs, Batch.Truthful hash reqs (exchange reqs)) (job ordinal : Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    ScriptDigest.messageM (m := Id) exchange job j.occurrence j.signing j.previous j.input ordinal trial true =
      .ok (.ready (node.eval hash)) := by
  have ran := Staged.run_truthful hash exchange truth
    (ScriptDigest.signingScope job j.occurrence j.input ordinal j.signing) node (Staged.within_required node)
  simp [messageM_tree (m := Id) exchange job ordinal j trial plan, Staged.runSelectedM_eq,
    ran, bind, Except.map, Except.mapError, pure]

/-- A source-only enumeration of all byte tags. The signing context depends
on the reached trial only through its tag; it does not depend on the DER,
key, operand, or script site. Failed context checks contribute zero. -/
def tagTree (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job) (tag : Nat) :
    Option Node :=
  let ctx := V5SignatureDigest.signingContext (.transparent j.input (Int.ofNat tag)) j.previous
  match j.tx with
  | .v5 view => (Zcash.Transaction.SignatureDigest.V5.tree view ctx).toOption
  | .v6 view => (Zcash.Transaction.SignatureDigest.V6.tree view ctx).toOption

/-- Summation (rather than a maximum) gives a conservative finite envelope
without relying on hash-type admissibility or choosing a transcript. -/
def tagBudget (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job) : Nat :=
  ((List.range 256).map fun tag =>
    match tagTree j tag with | none => 0 | some node => measure node).sum

private theorem member_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have bound := ih h
      omega

/-- A successfully constructed actual trial tree is one member of the
source-only finite tag inventory, including rejected cryptographic trials. -/
theorem trial_tree_bound (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    measure node ≤ tagBudget measure j := by
  have tag : trial.tag.toNat ∈ List.range 256 := by
    apply List.mem_range.mpr
    simpa using trial.tag.toNat_lt
  have built : tagTree j trial.tag.toNat = some node := by
    cases tx : j.tx with
    | v5 view =>
      simp only [trialPlan, ScriptDigest.plan,
        Zcash.Experimental.NU8.Acceptance.OldScript.Job.signing, tx] at plan
      split at plan
      · contradiction
      · cases tree : Zcash.Transaction.SignatureDigest.V5.tree view
            (ScriptDigest.context j.previous j.input trial) with
        | error e => simp [tree, Except.map, Except.mapError] at plan
        | ok value =>
          simp [tree, Except.map, Except.mapError] at plan
          subst node
          simp only [ScriptDigest.context] at tree
          simp only [tagTree, tx]
          change (Zcash.Transaction.SignatureDigest.V5.tree view
            (V5SignatureDigest.signingContext (.transparent j.input (Int.ofNat trial.tag.toNat)) j.previous)).toOption = _
          rw [tree]
          rfl
    | v6 view =>
      simp only [trialPlan, ScriptDigest.plan,
        Zcash.Experimental.NU8.Acceptance.OldScript.Job.signing, tx] at plan
      split at plan
      · contradiction
      · cases tree : Zcash.Transaction.SignatureDigest.V6.tree view
            (ScriptDigest.context j.previous j.input trial) with
        | error e => simp [tree, Except.map, Except.mapError] at plan
        | ok value =>
          simp [tree, Except.map, Except.mapError] at plan
          subst node
          simp only [ScriptDigest.context] at tree
          simp only [tagTree, tx]
          change (Zcash.Transaction.SignatureDigest.V6.tree view
            (V5SignatureDigest.signingContext (.transparent j.input (Int.ofNat trial.tag.toNat)) j.previous)).toOption = _
          rw [tree]
          rfl
  apply member_le_sum
  apply List.mem_map.mpr
  exact ⟨trial.tag.toNat, tag, by simp [built]⟩

theorem trial_calls_bound
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    (Staged.compile node).weight ≤ tagBudget calls j := by
  rw [← calls_eq_weight]
  exact trial_tree_bound calls j trial plan

theorem trial_bytes_bound
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    bytes node ≤ tagBudget bytes j :=
  trial_tree_bound bytes j trial plan

theorem trial_blocks_bound
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (trial : Zcash.Pools.Transparent.Script.VM.Trial) {node}
    (plan : trialPlan j trial = .ok (.modern node)) :
    blocks node ≤ tagBudget blocks j :=
  trial_tree_bound blocks j trial plan

/-- Digest construction charged at every verify event, even when the
verification outcome is false. A rejected digest plan issues no tree work. -/
def eventWork (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (event : Zcash.Pools.Transparent.Script.VM.Event) : Nat :=
  match event with
  | .verify trial _ _ =>
    match trialPlan j trial with
    | .ok (.modern node) => measure node
    | _ => 0
  | _ => 0

def eventsWork (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (events : List Zcash.Pools.Transparent.Script.VM.Event) : Nat :=
  (events.map (eventWork measure j)).sum

theorem eventWork_le (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (event : Zcash.Pools.Transparent.Script.VM.Event) :
    eventWork measure j event ≤ tagBudget measure j := by
  cases event with
  | attempt candidate => simp [eventWork]
  | hash site kind input output => simp [eventWork]
  | verify trial digest result =>
    cases plan : trialPlan j trial with
    | error e => simp [eventWork, plan]
    | ok value =>
      obtain ⟨node, same⟩ := trialPlan_modern j trial plan
      subst value
      simpa [eventWork, plan] using trial_tree_bound measure j trial plan

theorem eventsWork_le (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (events : List Zcash.Pools.Transparent.Script.VM.Event) :
    eventsWork measure j events ≤ events.length * tagBudget measure j := by
  induction events with
  | nil => simp [eventsWork]
  | cons event rest ih =>
    have head := eventWork_le measure j event
    simp only [eventsWork, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Per-pass source-selected bound, valid for successful or failed replay. -/
theorem replay_work_bound (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {events result}
    (replay : Zcash.Pools.Transparent.Script.VM.replay
      (Zcash.Experimental.NU8.Acceptance.OldScript.program j) events = .ok result) :
    eventsWork measure j events ≤
      Zcash.Experimental.NU8.Resources.OldScript.jobEventBudget j * tagBudget measure j := by
  have work := eventsWork_le measure j events
  have count := Zcash.Experimental.NU8.Resources.OldScript.replay_length j digest replay
  exact Nat.le_trans work (Nat.mul_le_mul_right _ count)

/-- The same envelope applies to any suspended, continuable collection prefix. -/
theorem prefix_work_bound (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {pre suffix rest result}
    (cut : Zcash.Experimental.NU8.Authorization.Legacy.Consumed
      (Zcash.Experimental.NU8.Acceptance.OldScript.program j) pre rest)
    (tail : Zcash.Pools.Transparent.Script.VM.Runs rest suffix result) :
    eventsWork measure j pre ≤
      Zcash.Experimental.NU8.Resources.OldScript.jobEventBudget j * tagBudget measure j := by
  have work := eventsWork_le measure j pre
  have count := Zcash.Experimental.NU8.Resources.OldScript.prefix_length j digest cut tail
  exact Nat.le_trans work (Nat.mul_le_mul_right _ count)

def jobBudget (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job) : Nat :=
  Zcash.Experimental.NU8.Resources.OldScript.jobEventBudget j * tagBudget measure j

def jobsBudget (measure : Node → Nat)
    (jobs : List Zcash.Experimental.NU8.Acceptance.OldScript.Job) : Nat :=
  (jobs.map (jobBudget measure)).sum

def matchedWork (measure : Node → Nat) :
    List Zcash.Experimental.NU8.Acceptance.OldScript.Job →
    List Zcash.Experimental.NU8.Acceptance.OldScript.Record → Nat
  | j :: jobs, r :: records => eventsWork measure j r.events + matchedWork measure jobs records
  | _, _ => 0

/-- Prefix alignment is established by actual replay, not by equating
transaction identities or treating a signing root as shared. -/
inductive ReplayedPrefix :
    List Zcash.Experimental.NU8.Acceptance.OldScript.Job →
    List Zcash.Experimental.NU8.Acceptance.OldScript.Record → Prop where
  | nil : ReplayedPrefix jobs []
  | cons (run : Zcash.Pools.Transparent.Script.VM.replay
        (Zcash.Experimental.NU8.Acceptance.OldScript.program j) r.events = .ok result)
      (rest : ReplayedPrefix jobs records) :
      ReplayedPrefix (j :: jobs) (r :: records)

theorem replayedPrefix_bound (measure : Node → Nat)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs records} (runs : ReplayedPrefix jobs records) :
    matchedWork measure jobs records ≤ jobsBudget measure jobs := by
  induction runs with
  | nil => simp [matchedWork]
  | @cons j r result jobs records run rest ih =>
    have head := replay_work_bound measure j digest run
    simp only [matchedWork, jobsBudget, jobBudget, List.map_cons, List.sum_cons] at *
    omega

attribute [local simp] bind Except.bind pure Except.pure throw Except.mapError

theorem scan_replayed_prefix
    (hash : Interpretation) {jobs records outcome}
    (scan : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash jobs records = outcome)
    (admitted : outcome = .ok () ∨
      ∃ occurrence input cause, outcome = .error (.script occurrence input cause)) :
    ReplayedPrefix jobs records := by
  induction jobs generalizing records outcome with
  | nil =>
    cases records with
    | nil => exact .nil
    | cons r rs =>
      simp [Zcash.Experimental.NU8.Acceptance.OldScript.scan] at scan
      subst outcome
      rcases admitted with h | ⟨_, _, _, h⟩ <;> cases h
  | cons j js ih =>
    cases records with
    | nil => exact .nil
    | cons r rs =>
      simp only [Zcash.Experimental.NU8.Acceptance.OldScript.scan] at scan
      split at scan
      · change Except.error Zcash.Experimental.NU8.Acceptance.OldScript.Error.association = outcome at scan
        subst outcome
        rcases admitted with h | ⟨_, _, _, h⟩ <;> cases h
      · cases replayed : Zcash.Pools.Transparent.Script.VM.replay
            (Zcash.Experimental.NU8.Acceptance.OldScript.program j) r.events with
        | error e =>
          simp [replayed] at scan
          subst outcome
          rcases admitted with h | ⟨_, _, _, h⟩ <;> cases h
        | ok verdict =>
          cases checked : ScriptDigest.check hash j.signing j.previous j.input r.events [] with
          | error e =>
            simp [replayed, checked] at scan
            subst outcome
            rcases admitted with h | ⟨_, _, _, h⟩ <;> cases h
          | ok checkedUnit =>
            cases checkedUnit
            cases verdict with
            | error e =>
              cases rs with
              | nil => exact .cons replayed .nil
              | cons r rs =>
                simp only [replayed, checked, Except.mapError, bind, Except.bind] at scan
                change Except.error Zcash.Experimental.NU8.Acceptance.OldScript.Error.association = outcome at scan
                subst outcome
                rcases admitted with h | ⟨_, _, _, h⟩ <;> cases h
            | ok verdictUnit =>
              cases verdictUnit
              have tail : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash js rs = outcome := by
                simpa [replayed, checked] using scan
              exact .cons replayed (ih tail admitted)

/-- Whole scan: both successful completion and the final failed Script record
are charged against the same source-selected per-job digest budgets. -/
theorem scan_work_bound (measure : Node → Nat)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (hash : Interpretation) {jobs records outcome}
    (scan : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash jobs records = outcome)
    (admitted : outcome = .ok () ∨
      ∃ occurrence input cause, outcome = .error (.script occurrence input cause)) :
    matchedWork measure jobs records ≤ jobsBudget measure jobs :=
  replayedPrefix_bound measure digest (scan_replayed_prefix hash scan admitted)

/-- Select before execution from original resolved source rows. Planning
errors cannot produce any collector jobs. -/
def sourceBudget (measure : Node → Nat) (epoch : Nat)
    (rows : List Zcash.Experimental.NU8.Coins.Resolved) : Nat :=
  (rows.map fun row =>
    match Zcash.Experimental.NU8.Acceptance.OldScript.jobsFor epoch row with
    | .ok jobs => jobsBudget measure jobs
    | .error _ => 0).sum

theorem planRows_sourceBudget (measure : Node → Nat) {epoch rows jobs}
    (plan : Zcash.Experimental.NU8.Acceptance.OldScript.planRows epoch rows = .ok jobs) :
    jobsBudget measure jobs = sourceBudget measure epoch rows := by
  induction rows generalizing jobs with
  | nil =>
    simp [Zcash.Experimental.NU8.Acceptance.OldScript.planRows] at plan
    subst jobs
    rfl
  | cons row rows ih =>
    cases first : Zcash.Experimental.NU8.Acceptance.OldScript.jobsFor epoch row with
    | error e => simp [Zcash.Experimental.NU8.Acceptance.OldScript.planRows, first] at plan
    | ok front =>
      cases rest : Zcash.Experimental.NU8.Acceptance.OldScript.planRows epoch rows with
      | error e => simp [Zcash.Experimental.NU8.Acceptance.OldScript.planRows, first, rest] at plan
      | ok back =>
        simp [Zcash.Experimental.NU8.Acceptance.OldScript.planRows, first, rest] at plan
        subst jobs
        have tail := ih rest
        simp [sourceBudget, jobsBudget] at tail
        simp [sourceBudget, jobsBudget, List.map_append, first, tail]

theorem planned_scan_work_bound (measure : Node → Nat)
    (p : Zcash.Experimental.NU8.Policy.Prepared)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (hash : Interpretation) {jobs records outcome}
    (plan : Zcash.Experimental.NU8.Acceptance.OldScript.plan p = .ok jobs)
    (scan : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash jobs records = outcome)
    (admitted : outcome = .ok () ∨
      ∃ occurrence input cause, outcome = .error (.script occurrence input cause)) :
    matchedWork measure jobs records ≤
      sourceBudget measure p.request.parameters.epoch p.proposal.rows := by
  rw [← planRows_sourceBudget measure plan]
  exact scan_work_bound measure digest hash scan admitted

/-- If collection stops while answering the next verification, the current
tree may already have been constructed even though its event is not retained.
Charge it in addition to the complete suspended prefix. -/
theorem prefix_with_pending_bound (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {pre suffix rest result}
    (cut : Zcash.Experimental.NU8.Authorization.Legacy.Consumed
      (Zcash.Experimental.NU8.Acceptance.OldScript.program j) pre rest)
    (tail : Zcash.Pools.Transparent.Script.VM.Runs rest suffix result)
    (pending : Zcash.Pools.Transparent.Script.VM.Event) :
    eventsWork measure j pre + eventWork measure j pending ≤
      (Zcash.Experimental.NU8.Resources.OldScript.jobEventBudget j + 1) * tagBudget measure j := by
  have before := prefix_work_bound measure j digest cut tail
  have last := eventWork_le measure j pending
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The suffix needed by the generic prefix theorem is constructible for
every suspended VM state. No successful future validator run is assumed. -/
theorem prefix_with_pending_unconditional (measure : Node → Nat)
    (j : Zcash.Experimental.NU8.Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : Zcash.Pools.Transparent.Script.VM.Primitives)
    {pre rest}
    (cut : Zcash.Experimental.NU8.Authorization.Legacy.Consumed
      (Zcash.Experimental.NU8.Acceptance.OldScript.program j) pre rest)
    (pending : Zcash.Pools.Transparent.Script.VM.Event) :
    eventsWork measure j pre + eventWork measure j pending ≤
      (Zcash.Experimental.NU8.Resources.OldScript.jobEventBudget j + 1) * tagBudget measure j := by
  obtain ⟨suffix, result, replay, _, _⟩ :=
    Zcash.Pools.Transparent.Script.VM.realize prim (fun _ => digest) rest
  have tail := (Zcash.Pools.Transparent.Script.VM.replay_iff rest suffix result).mp replay
  exact prefix_with_pending_bound measure j digest cut tail pending

/-- Two complete visits to the original verification events are charged
separately. VM replay consumes retained verification results and does not
itself add a third signing-message construction. -/
theorem two_pass_scan_bound (measure : Node → Nat)
    (p : Zcash.Experimental.NU8.Policy.Prepared)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (hash : Interpretation) {jobs records outcome}
    (plan : Zcash.Experimental.NU8.Acceptance.OldScript.plan p = .ok jobs)
    (scan : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash jobs records = outcome)
    (admitted : outcome = .ok () ∨
      ∃ occurrence input cause, outcome = .error (.script occurrence input cause)) :
    matchedWork measure jobs records + matchedWork measure jobs records ≤
      2 * sourceBudget measure p.request.parameters.epoch p.proposal.rows := by
  have bound := planned_scan_work_bound measure p digest hash plan scan admitted
  omega

/-- Arithmetic envelope for three equal visits to the retained events.
The runtime has collection, precheck, and authorization visits; relating
their IO observations to this accounting is a separate obligation. -/
theorem three_pass_scan_bound (measure : Node → Nat)
    (p : Zcash.Experimental.NU8.Policy.Prepared)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (hash : Interpretation) {jobs records outcome}
    (plan : Zcash.Experimental.NU8.Acceptance.OldScript.plan p = .ok jobs)
    (scan : Zcash.Experimental.NU8.Acceptance.OldScript.scan hash jobs records = outcome)
    (admitted : outcome = .ok () ∨
      ∃ occurrence input cause, outcome = .error (.script occurrence input cause)) :
    matchedWork measure jobs records + matchedWork measure jobs records +
      matchedWork measure jobs records ≤
      3 * sourceBudget measure p.request.parameters.epoch p.proposal.rows := by
  have bound := planned_scan_work_bound measure p digest hash plan scan admitted
  omega

end Zcash.Experimental.NU8.Resources.OldDigest
