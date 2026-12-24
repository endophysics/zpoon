module

public import Zcash.Experimental.NU8.Resources.PQ

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PQWalk

open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent

/-- A plan whose terminal value retains the number of calls to `VM.advance`,
including the instruction that fails or suspends. It does not count parsing,
primitive implementation work, allocation, or instruction decoding. -/
inductive Plan where
  | done (result : Except PQ.VM.Failure Nat) (advances : Nat)
  | hash (advances : Nat) (site : PQ.VM.Site) (double : Bool) (input : ByteArray) (resume : ByteArray → Plan)
  | verify (advances : Nat) (site : PQ.VM.Site) (key signature : ByteArray) (resume : Bool → Plan)

def erase : Plan → PQ.VM.Plan
  | .done result _ => .done result
  | .hash _ site double input resume => .hash site double input (fun x => erase (resume x))
  | .verify _ site key sig resume => .verify site key sig (fun x => erase (resume x))

inductive Runs : Plan → List PQ.VM.Event → Except PQ.VM.Failure Nat → Nat → Prop where
  | done : Runs (.done result count) [] result count
  | hash : output.size = 32 → Runs (k output) tail result count →
      Runs (.hash n site double input k) (.hash site double input output :: tail) result count
  | verify : Runs (k answer) tail result count →
      Runs (.verify n site key sig k) (.verify site key sig answer :: tail) result count

def proceed (next : Nat → PQ.VM.State → Plan) (count advances : Nat) :
    Except PQ.VM.Failure PQ.VM.State → Plan
  | .error e => .done (.error e) advances
  | .ok s => match PQ.VM.stackFailure s with
    | some e => .done (.error e) advances
    | none => next count s

def dispatch (next : Nat → PQ.VM.State → Plan) (limit count pc op advances : Nat) : PQ.VM.Step → Plan
  | .done result => proceed next count advances result
  | .hash double input resume => .hash advances ⟨pc, op, count⟩ double input (fun output =>
    if output.size != 32 then .done (.error .invalid) advances
    else proceed next count advances (.ok (resume output)))
  | .check key sig resume =>
    let complete (ok : Bool) (n : Nat) := proceed next n advances (resume ok)
    if sig.isEmpty then
      if key.size != 40 then .done (.error .keySize) advances else complete false count
    else if count ≥ limit then .done (.error .budget) advances
    else if key.size != 40 then .done (.error .keySize) advances
    else if sig.size != 7812 then .done (.error .signatureSize) advances
    else .verify advances ⟨pc, op, count⟩ key sig (fun accepted =>
      if !accepted then .done (.error .verify) advances
      else complete true (count + 1))

def finish (count advances : Nat) (s : PQ.VM.State) : Plan :=
  if !s.branches.isEmpty then .done (.error .conditional) advances
  else match s.stack with
    | [x] => if Script.VM.truth x then .done (.ok count) advances else .done (.error .falseTop) advances
    | _ => .done (.error .falseTop) advances

def loop (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray) : Nat → Nat → Nat → PQ.VM.State → Plan
  | 0, count, advances, s =>
    if s.pc == body.size then finish count advances s else .done (.error .malformed) advances
  | fuel + 1, count, advances, s =>
    if s.pc == body.size then finish count advances s
    else match Script.step body s.pc with
      | none => .done (.error .malformed) advances
      | some ins => dispatch (loop ctx limit body fuel · (advances + 1) ·) limit count
          ins.start ins.opcode (advances + 1) (PQ.VM.advance ctx body s ins)

def execute (ctx : PQ.VM.Context) (length : Nat) (input : PQ.VM.Input) : Plan :=
  let initial : PQ.VM.State := { stack := (input.arguments.map PQ.VM.Push.data).reverse }
  if input.body.data.size > 10000 then .done (.error .bodySize) 0
  else match PQ.VM.stackFailure initial with
    | some e => .done (.error e) 0
    | none => loop ctx (PQ.VM.budget length) input.body.data input.body.data.size 0 0 initial

def program (job : PQ.Job) (opened : PQ.VM.Input) : Plan :=
  execute ⟨job.lockTime, job.sequence⟩ job.span.length opened

private theorem erase_proceed (next count advances result) :
    erase (proceed next count advances result) =
      PQ.VM.proceed (fun n s => erase (next n s)) count result := by
  cases result with
  | error => rfl
  | ok s => cases h : PQ.VM.stackFailure s <;> simp [proceed, PQ.VM.proceed, h, erase]

private theorem erase_dispatch (next limit count pc op advances step) :
    erase (dispatch next limit count pc op advances step) =
      PQ.VM.dispatch (fun n s => erase (next n s)) limit count pc op step := by
  cases step with
  | done result => exact erase_proceed ..
  | hash d input resume =>
    simp only [dispatch, PQ.VM.dispatch, erase]
    congr 1; funext output; split <;> simp [erase, erase_proceed]
  | check key sig resume =>
    simp only [dispatch, PQ.VM.dispatch]
    split <;> try (split <;> simp [erase, erase_proceed])
    split <;> try rfl
    split <;> try rfl
    all_goals simp only [erase]; congr 1; funext b; split <;> simp [erase, erase_proceed]

private theorem erase_finish (count advances s) : erase (finish count advances s) = PQ.VM.finish count s := by
  unfold finish PQ.VM.finish
  cases h : s.branches.isEmpty with
  | false => simp [h, erase]
  | true =>
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hs : s.stack with
    | nil => simp [hs, erase]
    | cons x xs =>
      cases xs with
      | nil => simp [hs, erase]; split <;> rfl
      | cons y ys => simp [hs, erase]

private theorem erase_loop (ctx limit body fuel count advances s) :
    erase (loop ctx limit body fuel count advances s) = PQ.VM.loop ctx limit body fuel count s := by
  induction fuel generalizing count advances s with
  | zero => simp only [loop, PQ.VM.loop]; split <;> simp [erase, erase_finish]
  | succ fuel ih =>
    simp only [loop, PQ.VM.loop]
    split
    · exact erase_finish ..
    · cases h : Script.step body s.pc with
      | none => simp [h, erase]
      | some ins =>
        simp only [h]
        rw [erase_dispatch]
        congr 1
        funext n t
        exact ih n _ t

theorem erase_execute (ctx length opened) : erase (execute ctx length opened) = PQ.VM.execute ctx length opened := by
  simp only [execute, PQ.VM.execute]
  split <;> try rfl
  cases h : PQ.VM.stackFailure { stack := (opened.arguments.map PQ.VM.Push.data).reverse } with
  | some e => simp [h, erase]
  | none => simp only [h]; exact erase_loop ..

theorem runs_erases {plan events result advances} (run : Runs plan events result advances) :
    PQ.VM.Runs (erase plan) events result := by
  induction run with
  | done => exact .done
  | hash width _ ih => exact .hash width ih
  | verify _ ih => exact .verify ih

/-- Every maintained run has a counted counterpart, including failures. -/
theorem runs_lift {plan events result} (run : PQ.VM.Runs (erase plan) events result) :
    ∃ advances, Runs plan events result advances := by
  induction plan generalizing events result with
  | done r n => cases run; exact ⟨n, .done⟩
  | hash advances site double input resume ih =>
    cases run with
    | hash width tail =>
      obtain ⟨n, path⟩ := ih _ tail
      exact ⟨n, .hash width path⟩
  | verify advances site key sig resume ih =>
    cases run with
    | verify tail =>
      obtain ⟨n, path⟩ := ih _ tail
      exact ⟨n, .verify path⟩

private def Bounded (cap : Nat) (p : Plan) : Prop :=
  ∀ es result n, Runs p es result n → n ≤ cap

private theorem done_bound {cap n result} (h : n ≤ cap) : Bounded cap (.done result n) := by
  intro es result count run
  cases run
  exact h

private theorem proceed_bound {cap n next count} (h : n ≤ cap)
    (tail : ∀ s, Bounded cap (next count s)) (result) :
    Bounded cap (proceed next count n result) := by
  cases result with
  | error => exact done_bound h
  | ok s =>
    simp only [proceed]
    split
    · exact done_bound h
    · exact tail _

private theorem dispatch_bound {cap n next limit count} (h : n ≤ cap)
    (tail : ∀ count s, Bounded cap (next count s)) (pc op step) :
    Bounded cap (dispatch next limit count pc op n step) := by
  cases step with
  | done result => exact proceed_bound h (tail count) result
  | hash d input resume =>
    intro es result advances run
    cases run with
    | hash width after =>
      simp only [width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at after
      exact proceed_bound h (tail count) _ _ _ _ after
  | check key sig resume =>
    simp only [dispatch]
    split
    · split
      · exact done_bound h
      · exact proceed_bound h (tail count) _
    split
    · exact done_bound h
    split
    · exact done_bound h
    split
    · exact done_bound h
    intro es result advances run
    cases run with
    | verify after =>
      rename_i accepted
      cases accepted with
      | false => cases after; exact h
      | true => exact proceed_bound h (tail (count + 1)) _ _ _ _ after

private theorem finish_bound {cap count n} (h : n ≤ cap) (s) :
    Bounded cap (finish count n s) := by
  unfold finish
  split
  · exact done_bound h
  split
  · split <;> exact done_bound h
  · exact done_bound h

private theorem loop_bound (ctx limit body fuel count n s) :
    Bounded (n + fuel) (loop ctx limit body fuel count n s) := by
  induction fuel generalizing count n s with
  | zero =>
    simp only [loop, Nat.add_zero]
    split
    · exact finish_bound (Nat.le_refl _) _
    · exact done_bound (Nat.le_refl _)
  | succ fuel ih =>
    simp only [loop]
    split
    · exact finish_bound (by omega) _
    split
    · exact done_bound (by omega)
    · apply dispatch_bound (by omega)
      intro count s
      have bound := ih count (n + 1) s
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound

/-- Counted advances include silent and failing instructions; malformed decode,
entry refusal, and finish themselves do not call `advance`. -/
theorem execute_bound {ctx length opened events result n}
    (run : Runs (execute ctx length opened) events result n) :
    n ≤ opened.body.data.size := by
  simp only [execute] at run
  split at run
  · cases run; simp
  split at run
  · cases run; simp
  simpa using loop_bound ctx (PQ.VM.budget length) opened.body.data
    opened.body.data.size 0 0 _ _ _ _ run

/-- A stop at an unanswered dispatch includes the instruction that created
that dispatch, but not a primitive response. -/
inductive Stops : Plan → List PQ.VM.Event → Nat → Prop where
  | hashHere : Stops (.hash n site double input k) [] n
  | verifyHere : Stops (.verify n site key sig k) [] n
  | hash : output.size = 32 → Stops (k output) tail n →
      Stops (.hash prior site double input k) (.hash site double input output :: tail) n
  | verify : Stops (k answer) tail n →
      Stops (.verify prior site key sig k) (.verify site key sig answer :: tail) n

inductive Consumed : Plan → List PQ.VM.Event → Plan → Prop where
  | nil : Consumed plan [] plan
  | hash : output.size = 32 → Consumed (k output) tail next →
      Consumed (.hash n site double input k) (.hash site double input output :: tail) next
  | verify : Consumed (k answer) tail next →
      Consumed (.verify n site key sig k) (.verify site key sig answer :: tail) next

theorem consumed_erases {plan events next} (walked : Consumed plan events next) :
    PQ.Consumed (erase plan) events (erase next) := by
  induction walked with
  | nil => exact .nil
  | hash width _ ih => exact .hash width ih
  | verify _ ih => exact .verify ih

theorem consumed_lift {plan events next} (walked : PQ.Consumed (erase plan) events next) :
    ∃ annotated, Consumed plan events annotated ∧ erase annotated = next := by
  induction plan generalizing events next with
  | done result n =>
    cases walked
    exact ⟨_, .nil, rfl⟩
  | hash n site double input resume ih =>
    cases walked with
    | nil => exact ⟨_, .nil, rfl⟩
    | hash width rest =>
      obtain ⟨annotated, path, eq⟩ := ih _ rest
      exact ⟨annotated, .hash width path, eq⟩
  | verify n site key sig resume ih =>
    cases walked with
    | nil => exact ⟨_, .nil, rfl⟩
    | verify rest =>
      obtain ⟨annotated, path, eq⟩ := ih _ rest
      exact ⟨annotated, .verify path, eq⟩

theorem consumed_pending {plan events next} (walked : Consumed plan events next)
    (pending : (∃ n site double input k, next = .hash n site double input k) ∨
      (∃ n site key sig k, next = .verify n site key sig k)) :
    ∃ n, Stops plan events n := by
  induction walked with
  | nil =>
    rcases pending with ⟨n, site, double, input, k, rfl⟩ | ⟨n, site, key, sig, k, rfl⟩
    · exact ⟨n, .hashHere⟩
    · exact ⟨n, .verifyHere⟩
  | hash width _ ih =>
    obtain ⟨n, stop⟩ := ih pending
    exact ⟨n, .hash width stop⟩
  | verify _ ih =>
    obtain ⟨n, stop⟩ := ih pending
    exact ⟨n, .verify stop⟩

private def StopBounded (cap : Nat) (p : Plan) : Prop :=
  ∀ es n, Stops p es n → n ≤ cap

private theorem stop_done {cap n result} : StopBounded cap (.done result n) := by
  intro es count stop
  cases stop

private theorem stop_proceed {cap n next count}
    (tail : ∀ s, StopBounded cap (next count s)) (result) :
    StopBounded cap (proceed next count n result) := by
  cases result with
  | error => exact stop_done
  | ok s =>
    simp only [proceed]
    split
    · exact stop_done
    · exact tail _

private theorem stop_dispatch {cap n next limit count} (h : n ≤ cap)
    (tail : ∀ count s, StopBounded cap (next count s)) (pc op step) :
    StopBounded cap (dispatch next limit count pc op n step) := by
  cases step with
  | done result => exact stop_proceed (tail count) result
  | hash d input resume =>
    intro es advances stop
    cases stop with
    | hashHere => exact h
    | hash width after =>
      simp only [width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at after
      exact stop_proceed (tail count) _ _ _ after
  | check key sig resume =>
    simp only [dispatch]
    split
    · split
      · exact stop_done
      · exact stop_proceed (tail count) _
    split
    · exact stop_done
    split
    · exact stop_done
    split
    · exact stop_done
    intro es advances stop
    cases stop with
    | verifyHere => exact h
    | verify after =>
      rename_i accepted
      cases accepted with
      | false => cases after
      | true => exact stop_proceed (tail (count + 1)) _ _ _ after

private theorem stop_finish {cap count n} (s) :
    StopBounded cap (finish count n s) := by
  unfold finish
  split
  · exact stop_done
  split
  · split <;> exact stop_done
  · exact stop_done

private theorem stop_loop (ctx limit body fuel count n s) :
    StopBounded (n + fuel) (loop ctx limit body fuel count n s) := by
  induction fuel generalizing count n s with
  | zero =>
    simp only [loop, Nat.add_zero]
    split
    · exact stop_finish _
    · exact stop_done
  | succ fuel ih =>
    simp only [loop]
    split
    · exact stop_finish _
    split
    · exact stop_done
    · apply stop_dispatch (by omega)
      intro count s
      have bound := ih count (n + 1) s
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound

theorem stopped_bound {ctx length opened events n}
    (stop : Stops (execute ctx length opened) events n) :
    n ≤ opened.body.data.size ∧ n ≤ 10000 := by
  have bound : n ≤ opened.body.data.size := by
    simp only [execute] at stop
    split at stop
    · cases stop
    split at stop
    · cases stop
    simpa using stop_loop ctx (PQ.VM.budget length) opened.body.data
      opened.body.data.size 0 0 _ _ _ stop
  constructor
  · exact bound
  · by_cases size : opened.body.data.size > 10000
    · simp only [execute, size, ↓reduceIte] at stop
      cases stop
    · omega

/-- Lift an actual stopped maintained program to a counted prefix. The
pending operation has not returned, but its producing `advance` is counted. -/
theorem program_stopped {job opened events next}
    (walked : PQ.Consumed (PQ.program job opened) events next)
    (pending : ∀ result, next ≠ .done result) :
    ∃ n, Stops (program job opened) events n ∧ n ≤ opened.body.data.size ∧ n ≤ 10000 := by
  have original : PQ.Consumed (erase (program job opened)) events next := by
    simpa [program, PQ.program, erase_execute] using walked
  obtain ⟨annotated, path, eq⟩ := consumed_lift original
  have isPending : (∃ n site double input k, annotated = .hash n site double input k) ∨
      (∃ n site key sig k, annotated = .verify n site key sig k) := by
    cases annotated with
    | done result n => exact False.elim (pending result eq.symm)
    | hash n site double input k => exact Or.inl ⟨n, site, double, input, k, rfl⟩
    | verify n site key sig k => exact Or.inr ⟨n, site, key, sig, k, rfl⟩
  obtain ⟨n, stopped⟩ := consumed_pending path isPending
  exact ⟨n, stopped, stopped_bound stopped⟩

/-- The entry-size guard is part of execution, so the fixed ceiling applies
also to oversized bodies and does not assume a successful parse. -/
theorem execute_cap {ctx length opened events result n}
    (run : Runs (execute ctx length opened) events result n) : n ≤ 10000 := by
  by_cases size : opened.body.data.size > 10000
  · simp only [execute, size, ↓reduceIte] at run
    cases run
    omega
  · have bound := execute_bound run
    omega

/-- Per-job local VM work, starting at the maintained commitment parser.
A parse failure performs no VM advances. The count excludes parser and hash
costs, and excludes any other replay of this job by a caller. -/
inductive JobRun (job : PQ.Job) :
    List PQ.VM.Event → Except PQ.VM.Failure Nat → Nat → Prop where
  | parseError (failed : PQ.VM.parse job.script job.commitment = .error e) :
      JobRun job [] (.error e) 0
  | executed (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
      (run : Runs (program job opened) events result n) :
      JobRun job events result n

/-- Operational interruption during a job; the pending primitive has not
produced an event, but its local dispatch has already been counted. -/
inductive JobStop (job : PQ.Job) : List PQ.VM.Event → Nat → Prop where
  | pending (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
      (stopped : Stops (program job opened) events n) : JobStop job events n

theorem job_stop_cap {job events n} (stop : JobStop job events n) : n ≤ 10000 := by
  cases stop with
  | pending _ stopped => exact (stopped_bound stopped).2

theorem job_stopped {job opened events next}
    (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
    (walked : PQ.Consumed (PQ.program job opened) events next)
    (pending : ∀ result, next ≠ .done result) :
    ∃ n, JobStop job events n ∧ n ≤ 10000 := by
  obtain ⟨n, stop, _, cap⟩ := program_stopped walked pending
  exact ⟨n, .pending parsed stop, cap⟩

theorem job_cap {job events result n} (run : JobRun job events result n) :
    n ≤ 10000 := by
  cases run with
  | parseError => omega
  | executed parsed path => exact execute_cap path

theorem program_run {job opened events result}
    (run : PQ.VM.Runs (PQ.program job opened) events result) :
    ∃ advances, Runs (program job opened) events result advances ∧
      advances ≤ opened.body.data.size := by
  have erased : PQ.VM.Runs (erase (program job opened)) events result := by
    simpa [program, PQ.program, erase_execute] using run
  obtain ⟨n, path⟩ := runs_lift erased
  exact ⟨n, path, execute_bound path⟩

/-- The parser and the original program determine a counted execution for
each complete VM run; no success or primitive-correctness premise is used. -/
theorem job_run {job opened events result}
    (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
    (run : PQ.VM.Runs (PQ.program job opened) events result) :
    ∃ n, JobRun job events result n ∧ n ≤ 10000 := by
  obtain ⟨n, path, _⟩ := program_run run
  exact ⟨n, .executed parsed path, execute_cap path⟩

/-- Each checker replay that returns a result has its own counted job run;
a caller performing both drive and replay must count both separately. -/
theorem checker_run {session record result}
    (checked : PQ.replay session record = some result) :
    ∃ n, JobRun record.input record.events result n ∧ n ≤ 10000 := by
  unfold PQ.replay at checked
  cases parsed : PQ.VM.parse record.input.script record.input.commitment with
  | error e =>
    simp only [parsed] at checked
    split at checked
    · rename_i fields
      cases checked
      have calls : record.calls = [] := by
        simp only [Bool.and_eq_true] at fields
        cases h : record.calls with
        | nil => rfl
        | cons x xs => simp [h] at fields
      have empty : record.events = [] := by simp [PQ.Record.events, calls]
      rw [empty]
      exact ⟨0, .parseError parsed, by omega⟩
    · cases checked
  | ok opened =>
    simp only [parsed] at checked
    split at checked
    · have run := (PQ.VM.replay_iff ..).mp checked
      exact job_run parsed run
    · cases checked

end Zcash.Experimental.NU8.Resources.PQWalk
