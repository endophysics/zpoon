module

import all Init.Control.Except
import all Init.System.ST
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.NU8PQDrive
public import Zcash.Runtime.NU8PQDrive

@[expose] public section

namespace Zcash.Runtime.NU8PQWork
open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Resources

private abbrev State := Array PQ.Record × Array Json × Nat × Option (Nat × Nat × PQ.VM.Failure)
private abbrev World := ST.Internal.Void IO.RealWorld
private abbrev Output (α : Type) := EST.Out IO.Error IO.RealWorld (Except String α)

private def step (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (input : PQ.Job) (st : State) : V7PQ.Driver (ForInStep State) := do
  let records := st.1
  let observations := st.2.1
  let size := st.2.2.1
  let failure := st.2.2.2
  let (body, calls, result, detail) ← match PQ.VM.parse input.script input.commitment with
    | .error e =>
      let phase := if e == .commitment then "commitment" else "parse"
      pure (none, [], Except.error e, some (V7PQ.Diagnosis.json ⟨e, phase, none⟩))
    | .ok opened => do
      let body := opened.body.data
      let (calls, result) ← V7PQ.drive backend id (PQ.header s input body) (PQ.program input opened)
      let detail ← match result with
        | .ok _ => pure none
        | .error e =>
          let some d := V7PQ.diagnose input opened (calls.map PQ.Receipt.event) e | throw "driver"
          pure (some d.json)
      pure (some body, calls, result, detail)
  let r : PQ.Record := ⟨input, body, calls⟩
  let observation := V7PQ.render r detail
  let some next := NU8Framing.retain V7PQ.maxBytes size observation
    | do
      throw "limit"
      pure (.yield (records, observations, size, failure))
  let records := records.push r
  let observations := NU8Framing.observe size next observations observation
  if let .error e := result then
    return .done (records, observations, next, some (input.occurrence, input.index, e))
  return .yield (records, observations, next, failure)

/-- Replay visits existing events and never issues a new provider request. -/
private def replayCost (cost : Collector.Cost) : Collector.Cost
  | .issued => 0
  | u => cost u

private theorem replayCost_bound {cost job} (h : Collector.Below cost (Collector.pqLimit job)) :
    Collector.Below (replayCost cost) (Collector.pqLimit job) := by
  intro u
  cases u with
  | issued => exact Nat.zero_le _
  | advances => exact h _
  | events => exact h _
  | sign m => exact h _
  | callbacks => exact h _
  | elements => exact h _
  | admissionBytes => exact h _
  | unlockingBytes => exact h _

private def charge (backend : V7PQ.Backend) (s : PQ.Session) (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (result : Output (List PQ.Receipt × Except PQ.VM.Failure Nat))
    (cost : Collector.Cost) : Collector.Cost :=
  if s.build == backend.identity then
    match result with
    | .ok (.ok (_, .error e)) _ =>
      Collector.add cost (Collector.add (replayCost cost) (NU8PQDrive.diagnosisCost job opened events e))
    | _ => cost
  else replayCost cost

private def ReplayTrace (job : PQ.Job) (events : List PQ.VM.Event)
    (result : Output (List PQ.Receipt × Except PQ.VM.Failure Nat)) (cost : Collector.Cost) : Prop :=
  match result with
  | .ok (.ok (_, verdict)) _ =>
    ∃ n, PQWalk.JobRun job events verdict n ∧
      cost = Collector.charge n events.length events.length
  | _ => True

private inductive Item (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (job : PQ.Job) (st : State) (world : World) : Output (ForInStep State) → Collector.Cost → Prop where
  | parse (h : PQ.VM.parse job.script job.commitment = .error e) :
      Item backend id s job st world ((step backend id s job st).run world) Collector.zero
  | execute (parsed : PQ.VM.parse job.script job.commitment = .ok opened)
      (drive : NU8PQDrive.DriveRun backend id (PQ.header s job opened.body.data)
        (PQ.program job opened) #[] world result events stop)
      (visit : Collector.PQVisit job events waiting cost)
      (replay : ReplayTrace job events result cost) :
      Item backend id s job st world ((step backend id s job st).run world)
        (charge backend s job opened events result cost)

private theorem item_exists (backend id s job st world) :
    ∃ cost, Item backend id s job st world ((step backend id s job st).run world) cost := by
  cases parsed : PQ.VM.parse job.script job.commitment with
  | error e => exact ⟨_, .parse parsed⟩
  | ok opened =>
    obtain ⟨events, stop, run⟩ := NU8PQDrive.driveRun_exists backend id
      (PQ.header s job opened.body.data) (PQ.program job opened) #[] world
    cases actual : (V7PQ.drive backend id (PQ.header s job opened.body.data)
        (PQ.program job opened) #[]).run world with
    | error e after =>
      rw [actual] at run
      obtain ⟨waiting, cost, visit⟩ := NU8PQDrive.driveRun_visit parsed run
      exact ⟨_, .execute parsed run visit trivial⟩
    | ok res after =>
      rw [actual] at run
      cases res with
      | error e =>
        obtain ⟨waiting, cost, visit⟩ := NU8PQDrive.driveRun_visit parsed run
        exact ⟨_, .execute parsed run visit trivial⟩
      | ok pair =>
        obtain ⟨receipts, verdict⟩ := pair
        have ⟨execution, _, _⟩ := NU8PQDrive.driveRun_success run rfl
        obtain ⟨n, path, _⟩ := PQWalk.job_run parsed execution
        exact ⟨_, .execute parsed run (.finished path) ⟨n, path, rfl⟩⟩

private def three (job : PQ.Job) : Collector.Cost :=
  Collector.add (Collector.pqLimit job) (Collector.add (Collector.pqLimit job) (Collector.pqLimit job))

private theorem item_bound {backend id s job st world result cost}
    (item : Item backend id s job st world result cost) : Collector.Below cost (three job) := by
  cases item with
  | parse => intro u; exact Nat.zero_le _
  | execute parsed drive visit replay =>
    have bound := Collector.pqBound visit
    unfold charge
    split
    · split
      · exact Collector.plus bound (Collector.plus (replayCost_bound bound) (NU8PQDrive.diagnosisCost_bound _ _ _ _))
      · intro u; have := bound u; simp only [three, Collector.add] at *; omega
    · intro u; have := replayCost_bound bound u; simp only [three, Collector.add] at *; omega

private inductive Loop (backend : V7PQ.Backend) (id : String) (s : PQ.Session) :
    List PQ.Job → State → World → Output State → Collector.Cost → Prop where
  | nil : Loop backend id s [] st world (.ok (.ok st) world) Collector.zero
  | io (item : Item backend id s job st world (.error e after) c) :
      Loop backend id s (job :: jobs) st world (.error e after) c
  | error (item : Item backend id s job st world (.ok (.error e) after) c) :
      Loop backend id s (job :: jobs) st world (.ok (.error e) after) c
  | done (item : Item backend id s job st world (.ok (.ok (.done st')) after) c) :
      Loop backend id s (job :: jobs) st world (.ok (.ok st') after) c
  | next (item : Item backend id s job st world (.ok (.ok (.yield st')) after) c)
      (tail : Loop backend id s jobs st' after result d) :
      Loop backend id s (job :: jobs) st world result (Collector.add c d)

private def iterate (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (jobs : List PQ.Job) (st : State) : V7PQ.Driver State :=
  forIn jobs st (step backend id s)

private theorem item_result {backend id s job st world result cost}
    (item : Item backend id s job st world result cost) :
    (step backend id s job st).run world = result := by
  cases item <;> rfl

private theorem loop_result {backend id s jobs st world result cost}
    (run : Loop backend id s jobs st world result cost) :
    (iterate backend id s jobs st).run world = result := by
  induction run with
  | nil => rfl
  | io item =>
    unfold iterate
    rw [List.forIn_cons]
    change EST.bind (step _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [item_result item]
  | error item =>
    unfold iterate
    rw [List.forIn_cons]
    change EST.bind (step _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [item_result item]
    rfl
  | done item =>
    unfold iterate
    rw [List.forIn_cons]
    change EST.bind (step _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [item_result item]
    rfl
  | next item tail ih =>
    unfold iterate at *
    rw [List.forIn_cons]
    change EST.bind (step _ _ _ _ _).run _ _ = _
    unfold EST.bind
    rw [item_result item]
    exact ih

private theorem loop_exists (backend id s jobs st world) :
    ∃ cost, Loop backend id s jobs st world ((iterate backend id s jobs st).run world) cost := by
  induction jobs generalizing st world with
  | nil =>
    have path := Loop.nil (backend := backend) (id := id) (s := s) (st := st) (world := world)
    exact ⟨_, by rw [loop_result path]; exact path⟩
  | cons job jobs ih =>
    obtain ⟨c, item⟩ := item_exists backend id s job st world
    cases out : (step backend id s job st).run world with
    | error e after =>
      rw [out] at item
      have path := Loop.io (jobs := jobs) item
      exact ⟨_, by rw [loop_result path]; exact path⟩
    | ok res after =>
      cases res with
      | error e =>
        rw [out] at item
        have path := Loop.error (jobs := jobs) item
        exact ⟨_, by rw [loop_result path]; exact path⟩
      | ok decision =>
        cases decision with
        | done next =>
          rw [out] at item
          have path := Loop.done (jobs := jobs) item
          exact ⟨_, by rw [loop_result path]; exact path⟩
        | yield next =>
          rw [out] at item
          obtain ⟨d, tail⟩ := ih next after
          have path := Loop.next item tail
          exact ⟨_, by rw [loop_result path]; exact path⟩

private def finish : Output State → Output V7PQ.Attempt
  | .error e world => .error e world
  | .ok (.error e) world => .ok (.error e) world
  | .ok (.ok (records, observations, _, failure)) world =>
    .ok (.ok ⟨records.toList, observations, failure⟩) world

private theorem collect_factor (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (out : Coins.Proposal) (world : World) :
    (V7PQ.collect backend id s out).run world =
      finish ((iterate backend id s (PQ.jobs out) (#[], #[], 0, none)).run world) := by
  unfold V7PQ.collect
  change EST.bind (iterate backend id s (PQ.jobs out) (#[], #[], 0, none)).run
    (ExceptT.bindCont (fun st => (pure ⟨st.1.toList, st.2.1, st.2.2.2⟩ : V7PQ.Driver V7PQ.Attempt))) world = _
  unfold EST.bind
  cases (iterate backend id s (PQ.jobs out) (#[], #[], 0, none)).run world with
  | error => rfl
  | ok r => cases r <;> rfl

private theorem loop_bound {backend id s jobs st world result cost}
    (run : Loop backend id s jobs st world result cost) :
    Collector.Below cost (Collector.total three jobs) := by
  induction run with
  | nil => intro u; simp [Collector.zero, Collector.total]
  | io item | error item | done item =>
    intro u
    have bound := item_bound item u
    simp only [Collector.total, List.map_cons, List.sum_cons]
    omega
  | next item tail ih =>
    intro u
    have bound := item_bound item u
    have rest := ih u
    simp only [Collector.total, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add bound rest

private theorem total_three (jobs : List PQ.Job) :
    Collector.total three jobs =
      Collector.add (Collector.total Collector.pqLimit jobs)
        (Collector.add (Collector.total Collector.pqLimit jobs) (Collector.total Collector.pqLimit jobs)) := by
  funext u
  induction jobs with
  | nil => simp [Collector.total, Collector.add]
  | cons job jobs ih =>
    simp only [Collector.total, List.map_cons, List.sum_cons, Collector.add, three] at *
    omega

/-- Three distinct bounded local traversals: the driver, the independent
diagnosis replay, and the diagnostic instruction loop. -/
def limit (out : Coins.Proposal) : Collector.Cost :=
  let total := Collector.total Collector.pqLimit (PQ.jobs out)
  Collector.add total (Collector.add total total)

/-- The retained outcome is the actual IO result, including its post-world.
The cost is indexed by the recursive trace of the maintained collector. -/
@[no_expose] def Run (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (out : Coins.Proposal) (world : ST.Internal.Void IO.RealWorld) (w : Collector.Cost) : Prop :=
  ∃ result, Loop backend id s (PQ.jobs out) (#[], #[], 0, none) world result w ∧
    finish result = (V7PQ.collect backend id s out).run world

theorem bound (backend : V7PQ.Backend) (id : String) (s : PQ.Session)
    (out : Coins.Proposal) (world : ST.Internal.Void IO.RealWorld) :
    ∃ w, Run backend id s out world w ∧ Collector.Below w (limit out) := by
  obtain ⟨cost, run⟩ := loop_exists backend id s (PQ.jobs out) (#[], #[], 0, none) world
  refine ⟨cost, ⟨_, run, ?_⟩, ?_⟩
  · exact (collect_factor backend id s out world).symm
  · have h := loop_bound run
    rw [total_three] at h
    exact h

end Zcash.Runtime.NU8PQWork
