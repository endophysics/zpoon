module

public import Zcash.Experimental.NU8.Policy.Preflight
public import Zcash.Experimental.NU8.Resources.Wire
public import Zcash.Experimental.NU8.Block.ProjectionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.SourceWalk

/-- Count callback entries, including the entry that returns an error. This
counts outer list traversal only: the callbacks themselves are not metered. -/
def mapM (f : α → Except ε β) : List α → Except ε (List β) × Nat
  | [] => (.ok [], 0)
  | x :: xs =>
    match f x with
    | .error e => (.error e, 1)
    | .ok y =>
      let r := mapM f xs
      (r.1.map (y :: ·), r.2 + 1)

/-- Erasure and the prefix bound hold even when the last entered callback
fails. This says nothing about work inside the callback. -/
theorem mapM_refines (f : α → Except ε β) (xs : List α) :
    (mapM f xs).1 = xs.mapM f ∧ (mapM f xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl 0⟩
  | cons x xs ih =>
    cases h : f x with
    | error e => simp [mapM, List.mapM_cons, h, bind, Except.bind]
    | ok y =>
      simp only [mapM, h, List.length_cons]
      constructor
      · simp only [List.mapM_cons, h, bind, Except.bind]
        rw [← ih.1]
        cases (mapM f xs).1 <;> rfl
      · omega

/-- The policy inspector stops at the first rejection, and charges that
entry. As above, nested work performed by `f` remains outside this meter. -/
def inspect (f : α → Except String Unit) : List α → Except String Unit × Nat
  | [] => (.ok (), 0)
  | x :: xs =>
    match f x with
    | .error e => (.error e, 1)
    | .ok _ =>
      let r := inspect f xs
      (r.1, r.2 + 1)

theorem inspect_refines (f : α → Except String Unit) (xs : List α) :
    (inspect f xs).1 = Policy.inspectAll f xs ∧
      (inspect f xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [inspect, Policy.inspectAll]
  | cons x xs ih =>
    cases h : f x with
    | error e => simp [inspect, Policy.inspectAll, h, bind, Except.bind]
    | ok y =>
      cases y
      simp only [inspect, Policy.inspectAll, h, bind, Except.bind, List.length_cons]
      exact ⟨ih.1, by omega⟩

/-- Instantiations correspond to the actual policy list owners. They count
outer callback entries, not byte extraction or internal digest-plan work. -/
theorem format_prefix (c : Policy.Context) (xs : List Block.Wire.Tx) :
    (inspect (Policy.checkFormat c) xs).1 = Policy.inspectAll (Policy.checkFormat c) xs ∧
      (inspect (Policy.checkFormat c) xs).2 ≤ xs.length :=
  inspect_refines _ _

theorem prepare_prefix (budget : Nat) (xs : List (Block.Wire.Tx × Nat)) :
    (mapM (Block.prepare budget) xs).1 = xs.mapM (Block.prepare budget) ∧
      (mapM (Block.prepare budget) xs).2 ≤ xs.length :=
  mapM_refines _ _

theorem project_prefix (xs : List Block.Item) :
    (mapM Policy.project xs).1 = xs.mapM Policy.project ∧
      (mapM Policy.project xs).2 ≤ xs.length :=
  mapM_refines _ _

theorem admission_prefix (c : Policy.Context) (xs : List (Policy.Tx × Nat)) :
    (inspect (Policy.inspectTx c) xs).1 = Policy.inspectAll (Policy.inspectTx c) xs ∧
      (inspect (Policy.inspectTx c) xs).2 ≤ xs.length :=
  inspect_refines _ _

/-- The sigop counter performs one `step` per entered fuel slot, including a
malformed final instruction. It does not construct an instruction list. -/
def sigopsFrom (mode : Zcash.Pools.Transparent.Script.Mode) (s : ByteArray) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, total => (total, 0)
  | fuel + 1, pos, prev, total =>
    match Zcash.Pools.Transparent.Script.step s pos with
    | none => (total, 1)
    | some ins =>
      let r := sigopsFrom mode s fuel ins.stop ins.opcode
        (total + Zcash.Pools.Transparent.Script.contribution mode prev ins.opcode)
      (r.1, r.2 + 1)

theorem sigopsFrom_refines (mode : Zcash.Pools.Transparent.Script.Mode)
    (s : ByteArray) (fuel pos prev total : Nat) :
    (sigopsFrom mode s fuel pos prev total).1 =
      Zcash.Pools.Transparent.Script.countFrom mode s fuel pos prev total ∧
    (sigopsFrom mode s fuel pos prev total).2 ≤ fuel := by
  induction fuel generalizing pos prev total with
  | zero => simp [sigopsFrom, Zcash.Pools.Transparent.Script.countFrom]
  | succ fuel ih =>
    cases h : Zcash.Pools.Transparent.Script.step s pos with
    | none => simp [sigopsFrom, Zcash.Pools.Transparent.Script.countFrom, h]
    | some ins =>
      simp only [sigopsFrom, Zcash.Pools.Transparent.Script.countFrom, h]
      have r := ih ins.stop ins.opcode
        (total + Zcash.Pools.Transparent.Script.contribution mode prev ins.opcode)
      exact ⟨r.1, by omega⟩

/-- A script contributes at most one instruction-decoder entry per source
byte, including a malformed suffix. This is not a bound on physical copies. -/
theorem sigops_refines (mode : Zcash.Pools.Transparent.Script.Mode) (s : ByteArray) :
    (sigopsFrom mode s s.size 0 0 0).1 = Zcash.Pools.Transparent.Script.count mode s ∧
    (sigopsFrom mode s s.size 0 0 0).2 ≤ s.size := by
  exact sigopsFrom_refines mode s s.size 0 0 0

/-- Outer policy-list callback entries and successful `mapM` element
productions. A produced element is a logical list element, not a byte or
physical allocation count. Callback-internal work is deliberately excluded. -/
structure Work where
  calls : Nat
  elements : Nat
  unlockingBytes : Nat
  admissionBytes : Nat
  deriving Repr

def Work.add (a b : Work) : Work :=
  ⟨a.calls + b.calls, a.elements + b.elements, a.unlockingBytes + b.unlockingBytes,
    a.admissionBytes + b.admissionBytes⟩

def Work.Below (a b : Work) : Prop :=
  a.calls ≤ b.calls ∧ a.elements ≤ b.elements ∧ a.unlockingBytes ≤ b.unlockingBytes ∧
    a.admissionBytes ≤ b.admissionBytes

structure Meter (α : Type) where
  result : Except Policy.Failure α
  work : Work
  allowance : Work

def pureStage (r : Except Policy.Failure α) : Meter α :=
  ⟨r, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def chain (m : Meter α) (next : α → Meter β) : Meter β :=
  match m.result with
  | .error e => ⟨.error e, m.work, m.allowance⟩
  | .ok x =>
    let n := next x
    ⟨n.result, m.work.add n.work, m.allowance.add n.allowance⟩

theorem chain_result (m : Meter α) (next : α → Meter β) :
    (chain m next).result = m.result.bind (fun x => (next x).result) := by
  cases h : m.result <;> simp [chain, h, Except.bind]

theorem chain_bound (m : Meter α) (next : α → Meter β)
    (h : m.work.Below m.allowance)
    (k : ∀ x, m.result = .ok x → (next x).work.Below (next x).allowance) :
    (chain m next).work.Below (chain m next).allowance := by
  cases r : m.result with
  | error e => simpa [chain, r] using h
  | ok x =>
    have t := k x r
    simp only [chain, r, Work.Below, Work.add] at *
    exact ⟨Nat.add_le_add h.1 t.1, Nat.add_le_add h.2.1 t.2.1,
      Nat.add_le_add h.2.2.1 t.2.2.1, Nat.add_le_add h.2.2.2 t.2.2.2⟩

def inspectStage (f : α → Except String Unit) (xs : List α) : Meter Unit :=
  let r := inspect f xs
  ⟨r.1.mapError Policy.Failure.preflight, ⟨r.2, 0, 0, 0⟩, ⟨xs.length, 0, 0, 0⟩⟩

def mapStage (f : α → Except ε β) (error : ε → Policy.Failure) (xs : List α) :
    Meter (List β) :=
  let r := mapM f xs
  let produced := match r.1 with | .error _ => r.2 - 1 | .ok _ => r.2
  ⟨r.1.mapError error, ⟨r.2, produced, 0, 0⟩, ⟨xs.length, xs.length, 0, 0⟩⟩

theorem inspectStage_result (f : α → Except String Unit) (xs : List α) :
    (inspectStage f xs).result = (Policy.inspectAll f xs).mapError Policy.Failure.preflight := by
  simp only [inspectStage, (inspect_refines f xs).1]

theorem inspectStage_bound (f : α → Except String Unit) (xs : List α) :
    (inspectStage f xs).work.Below (inspectStage f xs).allowance := by
  exact ⟨(inspect_refines f xs).2, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩

theorem mapStage_result (f : α → Except ε β) (error : ε → Policy.Failure) (xs : List α) :
    (mapStage f error xs).result = (xs.mapM f).mapError error := by
  simp only [mapStage, (mapM_refines f xs).1]

theorem mapStage_bound (f : α → Except ε β) (error : ε → Policy.Failure) (xs : List α) :
    (mapStage f error xs).work.Below (mapStage f error xs).allowance := by
  have h := (mapM_refines f xs).2
  refine ⟨h, ?_, Nat.le_refl 0, Nat.le_refl 0⟩
  change (match (mapM f xs).1 with
    | .error _ => (mapM f xs).2 - 1
    | .ok _ => (mapM f xs).2) ≤ xs.length
  split
  · exact Nat.le_trans (Nat.sub_le _ _) h
  · exact h

/-- Sum a weight for every callback entered, including the callback returning
the first error. No weight is charged for the unvisited suffix. -/
def prefixWeight (f : α → Except String Unit) (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => weight x + match f x with
    | .error _ => 0
    | .ok _ => prefixWeight f weight xs

theorem prefixWeight_first_error (f : α → Except String Unit) (weight : α → Nat)
    (x : α) (xs : List α) (e : String) (h : f x = .error e) :
    prefixWeight f weight (x :: xs) = weight x := by
  simp [prefixWeight, h]

theorem prefixWeight_failed_after (f : α → Except String Unit) (weight : α → Nat)
    (xs : List α) (x : α) (rest : List α) (e : String)
    (prior : ∀ y ∈ xs, f y = .ok ()) (failed : f x = .error e) :
    prefixWeight f weight (xs ++ x :: rest) = (xs.map weight).sum + weight x := by
  induction xs with
  | nil => simp [prefixWeight, failed]
  | cons y ys ih =>
    have hy : f y = .ok () := prior y (by simp)
    have ht : ∀ z ∈ ys, f z = .ok () := by
      intro z hz
      exact prior z (by simp [hz])
    simp [prefixWeight, hy, ih ht, Nat.add_assoc]

theorem prefixWeight_bound (f : α → Except String Unit) (weight : α → Nat)
    (xs : List α) : prefixWeight f weight xs ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp [prefixWeight]
  | cons x xs ih =>
    cases h : f x with
    | error e => simp [prefixWeight, h]
    | ok v => simp only [prefixWeight, h, List.map_cons, List.sum_cons]; omega

/-- The first old-admission check reads `b.coinbase`, whose owner constructs
`b.inputs` and extracts each input script. This is the payload size of that
one input projection. V7 admission and the other old-admission projections
are deliberately not counted. -/
def admissionInputBytes (p : Policy.Tx × Nat) : Nat :=
  match p.1 with
  | .old b => (b.inputs.map fun i => i.scriptSig.size).sum
  | .v7 _ => 0

theorem admissionInputBytes_v5 (b : Zcash.Validation.Historical.V5Projection.Body) (i : Nat) :
    admissionInputBytes (.old (.v5 b), i) =
      (b.inputs.map (fun x => (x.scriptSig.extract b.bytes).size)).sum := by
  simp [admissionInputBytes, Fees.LegacyBody.inputs,
    Zcash.Validation.Historical.V5Projection.Body.transparentInputs, List.map_map, Function.comp_def]

theorem admissionInputBytes_v6 (b : Zcash.Validation.Historical.V6Projection.Body) (i : Nat) :
    admissionInputBytes (.old (.v6 b), i) =
      (b.inputs.map (fun x => (x.scriptSig.extract b.bytes).size)).sum := by
  simp [admissionInputBytes, Fees.LegacyBody.inputs,
    Zcash.Validation.Historical.V6Projection.Body.transparentInputs, List.map_map, Function.comp_def]

def admissionStage (c : Policy.Context) (xs : List (Policy.Tx × Nat)) : Meter Unit :=
  let f := Policy.inspectTx c
  let r := inspect f xs
  ⟨r.1.mapError Policy.Failure.preflight,
    ⟨r.2, 0, 0, prefixWeight f admissionInputBytes xs⟩,
    ⟨xs.length, 0, 0, (xs.map admissionInputBytes).sum⟩⟩

theorem admissionStage_result (c : Policy.Context) (xs : List (Policy.Tx × Nat)) :
    (admissionStage c xs).result =
      (Policy.inspectAll (Policy.inspectTx c) xs).mapError .preflight := by
  simp only [admissionStage, (inspect_refines _ _).1]

/-- In particular, even a rejection by the first inspection keeps that
callback's old-source payload charge. -/
theorem admissionStage_first_error (c : Policy.Context) (x : Policy.Tx × Nat)
    (xs : List (Policy.Tx × Nat)) (e : String)
    (failed : Policy.inspectTx c x = .error e) :
    (admissionStage c (x :: xs)).result = .error (.preflight e) ∧
    (admissionStage c (x :: xs)).work.calls = 1 ∧
    (admissionStage c (x :: xs)).work.admissionBytes = admissionInputBytes x := by
  simp [admissionStage, inspect, prefixWeight, failed, Except.mapError]

theorem admissionStage_bound (c : Policy.Context) (xs : List (Policy.Tx × Nat)) :
    (admissionStage c xs).work.Below (admissionStage c xs).allowance := by
  exact ⟨(inspect_refines _ _).2, Nat.le_refl 0, Nat.le_refl 0,
    prefixWeight_bound _ _ _⟩

/-- Bytes in the unlocking-script payloads constructed by `unlocking`.
For old transactions these are the scripts extracted by the old body's
transparent-input projection; for V7 they are the individual auth spans
extracted by `Policy.unlocking`. This counts payload bytes in that one
projection, not the additional projections performed by `Policy.scripts`,
other callbacks, the allocator, or cryptographic work. -/
def unlockingBytes (xs : List Policy.Tx) : Nat :=
  (xs.map fun x => ((Policy.unlocking x).map ByteArray.size).sum).sum

/-- This stage is entered after `checkLimits` and before the sigop guard. In
particular, the bytes are retained in the observation even when that guard
rejects the block. The equality allowance is a post-materialization
observation, not a source-derived capacity estimate. -/
def sigopsStage (xs : List Policy.Tx) : Meter Nat :=
  let n := unlockingBytes xs
  ⟨.ok (Policy.staticLegacy xs), ⟨0, 0, n, 0⟩, ⟨0, 0, n, 0⟩⟩

theorem sigopsStage_bound (xs : List Policy.Tx) :
    (sigopsStage xs).work.Below (sigopsStage xs).allowance := by
  simp [sigopsStage, Work.Below]

/-- Hash boundary: `Block.prepare` calls `MixedBlockProjection.planTransaction`
(which constructs an identity-free plan) and `oldFits` checks staged tree
sizes; V7 constructs `Build.plan` and checks `Fits`. These are plan/size
operations, not the digest evaluations in `Block.project` and
`Block.construct`, which take hash interpretations. The sigop owner scans
script instructions via `Script.count`; it is not a hash evaluator.
This is an owner-level boundary description, not a proof that every other
preflight callback performs no hashing or no materialization. -/
/- Run the real preflight decisions in their original order, counting the
four policy list traversals. `allowance` is the sum of lengths of lists
actually reached, so it is a post-decode logical envelope, not yet an
independently selected source-byte bound. -/
def run (d : Policy.Deployment) (q : Block.Input) : Meter Policy.Flight :=
  chain (pureStage (if q.cursor.remaining > 2_000_000 then
      .error (.preflight "blockSize") else .ok ())) fun _ =>
  chain (pureStage ((Block.Wire.decodeExactWithBudget q.countBudget q.cursor).mapError
      (.preflight ∘ Policy.wireError))) fun view =>
  chain (pureStage ((Policy.select d q.cursor view.header).mapError .selection)) fun c =>
  chain (pureStage (if view.transactions.isEmpty then .error (.preflight "empty") else .ok ())) fun _ =>
  chain (pureStage (if view.transactions.length.nextPowerOfTwo >
      Zcash.Validation.Historical.MixedBlockCommitments.maxPaddedLeaves then
      .error (.preflight "treeBudget") else .ok ())) fun _ =>
  chain (inspectStage (Policy.checkFormat c) view.transactions) fun _ =>
  chain (mapStage (Block.prepare q.budget) (.preflight ∘ Policy.payloadError)
      view.transactions.zipIdx) fun items =>
  chain (mapStage Policy.project .preflight items) fun xs =>
  chain (admissionStage c xs.zipIdx) fun _ =>
  chain (pureStage ((Policy.checkLimits xs).mapError .preflight)) fun _ =>
  chain (sigopsStage xs) fun cost =>
  chain (pureStage (if cost > c.maxSigops then .error (.preflight "sigops") else .ok ())) fun _ =>
  pureStage (.ok ⟨c, ⟨view, items⟩, xs, cost⟩)

def budget (d : Policy.Deployment) (q : Block.Input) : Work :=
  (run d q).allowance

private theorem guard_bind {ε α : Type} (p : Prop) [Decidable p] (e : ε)
    (k : Unit → Except ε α) :
    (if p then Except.error e else Except.ok () : Except ε Unit).bind k =
      if p then Except.error e else k () := by
  split <;> rfl

theorem run_result (d : Policy.Deployment) (q : Block.Input) :
    (run d q).result = Policy.preflight d q := by
  simp only [run, chain_result, pureStage, sigopsStage, admissionStage_result,
    inspectStage_result, mapStage_result, Policy.preflight]
  simp only [guard_bind, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Pure.pure, Except.pure]
  repeat' (split <;> try simp_all [throw, throwThe, MonadExceptOf.throw, Except.pure] <;> try omega)

theorem run_bound (d : Policy.Deployment) (q : Block.Input) :
    (run d q).work.Below (budget d q) := by
  unfold budget run
  repeat' (apply chain_bound <;> try intros)
  all_goals first
    | exact inspectStage_bound _ _
    | exact mapStage_bound _ _ _
    | exact admissionStage_bound _ _
    | exact sigopsStage_bound _
    | simp [pureStage, Work.Below]

/-- Erasure and both outer-loop inequalities, for success and every failure. -/
theorem run_refines (d : Policy.Deployment) (q : Block.Input) :
    (run d q).result = Policy.preflight d q ∧
    (run d q).work.calls ≤ (budget d q).calls ∧
    (run d q).work.elements ≤ (budget d q).elements :=
  ⟨run_result d q, (run_bound d q).1, (run_bound d q).2.1⟩

/-- This coordinate counts only the `unlocking` projection reached by static
sigop counting; it is not the whole preflight byte materialization. -/
theorem run_unlocking_bytes (d : Policy.Deployment) (q : Block.Input) :
    (run d q).work.unlockingBytes ≤ (budget d q).unlockingBytes :=
  (run_bound d q).2.2.1

/-- The old input-projection payload charge includes the first admission
callback that rejects; the unvisited suffix is not charged. -/
theorem run_admission_bytes (d : Policy.Deployment) (q : Block.Input) :
    (run d q).work.admissionBytes ≤ (budget d q).admissionBytes :=
  (run_bound d q).2.2.2

private def countBound (m : Meter α) (n : Nat) : Prop :=
  m.work.calls ≤ n ∧ m.work.elements ≤ n

private theorem chain_countBound (m : Meter α) (next : α → Meter β) (a b : Nat)
    (h : countBound m a) (k : ∀ x, m.result = .ok x → countBound (next x) b) :
    countBound (chain m next) (a + b) := by
  cases r : m.result with
  | error e =>
    simp only [chain, r, countBound]
    exact ⟨Nat.le_trans h.1 (Nat.le_add_right ..), Nat.le_trans h.2 (Nat.le_add_right ..)⟩
  | ok x =>
    have t := k x r
    simp only [chain, r, countBound, Work.add]
    exact ⟨Nat.add_le_add h.1 t.1, Nat.add_le_add h.2 t.2⟩

private theorem mapStage_length {α β ε : Type} (f : α → Except ε β) (error : ε → Policy.Failure)
    (xs : List α) (ys : List β) (h : (mapStage f error xs).result = .ok ys) :
    ys.length = xs.length := by
  rw [mapStage_result] at h
  cases r : xs.mapM f with
  | error e => simp [r, Except.mapError] at h
  | ok y =>
    have eq : y = ys := by simpa [r, Except.mapError] using h
    subst y
    exact (Block.traversal r).1

private theorem wire_count (q : Block.Input) (view : Block.Wire.View)
    (h : Block.Wire.decodeExactWithBudget q.countBudget q.cursor = .ok view) :
    view.transactions.length ≤ q.countBudget :=
  ((Block.Wire.decodeExactWithBudget_iff _ _ _).1 h).2

private theorem chain_pure_count (r : Except Policy.Failure α) (next : α → Meter β) (n : Nat)
    (h : ∀ x, r = .ok x → countBound (next x) n) :
    countBound (chain (pureStage r) next) n := by
  have b := chain_countBound (pureStage r) next 0 n (by simp [countBound, pureStage]) h
  simpa using b

private theorem chain_map_count {α β ε : Type} (f : α → Except ε β)
    (error : ε → Policy.Failure) (xs : List α) (next : List β → Meter γ) (n b : Nat)
    (size : xs.length ≤ n)
    (h : ∀ ys, ys.length = xs.length → countBound (next ys) b) :
    countBound (chain (mapStage f error xs) next) (n + b) := by
  apply chain_countBound
  · have t := mapStage_bound f error xs
    exact ⟨Nat.le_trans t.1 size, Nat.le_trans t.2.1 size⟩
  · intro ys hy
    exact h ys (mapStage_length f error xs ys hy)

private theorem chain_inspect_count (f : α → Except String Unit) (xs : List α)
    (next : Unit → Meter β) (n b : Nat) (size : xs.length ≤ n)
    (h : ∀ x, countBound (next x) b) :
    countBound (chain (inspectStage f xs) next) (n + b) := by
  apply chain_countBound
  · have t := inspectStage_bound f xs
    exact ⟨Nat.le_trans t.1 size, by simp [inspectStage]⟩
  · intro x _
    exact h x

private theorem chain_admission_count (c : Policy.Context) (xs : List (Policy.Tx × Nat))
    (next : Unit → Meter β) (n b : Nat) (size : xs.length ≤ n)
    (h : ∀ x, countBound (next x) b) :
    countBound (chain (admissionStage c xs) next) (n + b) := by
  apply chain_countBound
  · have t := admissionStage_bound c xs
    exact ⟨Nat.le_trans t.1 size, by simp [admissionStage]⟩
  · intro x _
    exact h x

private theorem run_countBound (d : Policy.Deployment) (q : Block.Input) :
    countBound (run d q) (4 * q.countBudget) := by
  unfold run
  apply chain_pure_count
  intro _ _
  apply chain_pure_count
  intro view decoded
  have wire : Block.Wire.decodeExactWithBudget q.countBudget q.cursor = .ok view := by
    cases h : Block.Wire.decodeExactWithBudget q.countBudget q.cursor with
    | error e => simp [h, Except.mapError] at decoded
    | ok v =>
      have : v = view := by simpa [h, Except.mapError] using decoded
      subst v
      rfl
  have size := wire_count q view wire
  apply chain_pure_count
  intro c _
  apply chain_pure_count
  intro _ _
  apply chain_pure_count
  intro _ _
  have hformat : view.transactions.length ≤ q.countBudget := size
  have : 4 * q.countBudget = q.countBudget + (q.countBudget + (q.countBudget + (q.countBudget + 0))) := by omega
  rw [this]
  apply chain_inspect_count _ _ _ _ _ hformat
  intro _
  apply chain_map_count
  · simpa using size
  · intro items hi
    simp only [List.length_zipIdx] at hi
    apply chain_map_count
    · omega
    · intro xs hx
      apply chain_admission_count
      · simpa [hx, hi] using size
      · intro _
        apply chain_pure_count
        intro _ _
        simp [chain, sigopsStage, pureStage, countBound, Work.add]
        split <;> simp

/-- Every counted outer callback belongs to one of four policy passes. The
decoder's actual count guard supplies the input-selected bound, including on
all failed prefixes. This does not price nested callbacks or wire decoding. -/
theorem run_call_bound (d : Policy.Deployment) (q : Block.Input) :
    (run d q).work.calls ≤ 4 * q.countBudget :=
  (run_countBound d q).1

theorem run_element_bound (d : Policy.Deployment) (q : Block.Input) :
    (run d q).work.elements ≤ 4 * q.countBudget :=
  (run_countBound d q).2

end Zcash.Experimental.NU8.Resources.SourceWalk
