module

public import Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
public import Zcash.Experimental.NU8.Authorization.PQ.Bounded

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PQ

open Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Acceptance.AuthorizationProgress

/-- The two independent per-job ceilings: body instruction attempts, and
nonempty, well-formed signature requests. These are counts, not time bounds. -/
def work (spanLength bodyBytes : Nat) : Nat × Nat :=
  (bodyBytes, PQ.VM.budget spanLength)

/-- Count actual hash requests, including double-hash requests once each.
The latter can invoke the hash provider twice and need separate byte costing. -/
def hashEvents (events : List PQ.VM.Event) : Nat :=
  (events.filter fun e => match e with | .hash .. => true | _ => false).length

theorem hashEvents_le (events : List PQ.VM.Event) :
    hashEvents events ≤ events.length := by
  exact List.length_filter_le _ _

private theorem fold_shift (es : List PQ.VM.Event) (n : Nat) :
    es.foldl (fun k event => match event with | .verify .. => k + 1 | _ => k) (n + 1) =
      es.foldl (fun k event => match event with | .verify .. => k + 1 | _ => k) n + 1 := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih _

private theorem verify_cons (site key sig answer es) :
    PQ.VM.verifyEvents (.verify site key sig answer :: es) = PQ.VM.verifyEvents es + 1 := by
  exact fold_shift es 0

private def Bounded (limit count fuel : Nat) (p : PQ.VM.Plan) : Prop :=
  ∀ es result, PQ.VM.Runs p es result →
    count + PQ.VM.verifyEvents es ≤ limit ∧ es.length ≤ fuel

private theorem done_bound {limit count fuel result} (h : count ≤ limit) :
    Bounded limit count fuel (.done result) := by
  intro es result run
  cases run
  simp [PQ.VM.verifyEvents, h]

private theorem finish_bound {limit count fuel} (h : count ≤ limit) (s) :
    Bounded limit count fuel (PQ.VM.finish count s) := by
  unfold PQ.VM.finish
  split
  · exact done_bound h
  · split
    · split <;> exact done_bound h
    · exact done_bound h

private theorem proceed_bound {limit count fuel next}
    (h : count ≤ limit) (tail : ∀ s, Bounded limit count fuel (next count s)) (result) :
    Bounded limit count fuel (PQ.VM.proceed next count result) := by
  cases result with
  | error => exact done_bound h
  | ok s =>
    simp only [PQ.VM.proceed]
    split
    · exact done_bound h
    · exact tail _

private theorem dispatch_bound {limit count fuel next} (h : count ≤ limit)
    (tail : ∀ n, n ≤ limit → ∀ s, Bounded limit n fuel (next n s)) (pc op step) :
    Bounded limit count (fuel + 1) (PQ.VM.dispatch next limit count pc op step) := by
  cases step with
  | done result =>
    intro es result run
    obtain ⟨a, b⟩ := proceed_bound h (tail count h) _ es result run
    exact ⟨a, by omega⟩
  | hash d input resume =>
    intro es result run
    cases run with
    | hash width after =>
      simp only [width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at after
      obtain ⟨a, b⟩ := proceed_bound h (tail count h) _ _ _ after
      exact ⟨by simpa [PQ.VM.verifyEvents] using a, by simpa using Nat.add_le_add_right b 1⟩
  | check key sig resume =>
    simp only [PQ.VM.dispatch]
    split
    · split
      · exact done_bound h
      · intro es result run
        obtain ⟨a, b⟩ := proceed_bound h (tail count h) _ es result run
        exact ⟨a, by omega⟩
    split
    · exact done_bound h
    next below =>
    split
    · exact done_bound h
    split
    · exact done_bound h
    intro es result run
    cases run with
    | verify after =>
      rename_i rest accepted
      cases accepted with
      | false =>
        cases after
        simp only [PQ.VM.verifyEvents, List.foldl_cons, List.foldl_nil, List.length_cons,
          List.length_nil]
        constructor <;> omega
      | true =>
        have hnext : count + 1 ≤ limit := by omega
        obtain ⟨a, b⟩ := proceed_bound hnext (tail (count + 1) hnext) _ _ _ after
        rw [verify_cons]
        simp only [List.length_cons]
        constructor <;> omega

private theorem loop_bound (ctx limit body fuel count) (h : count ≤ limit) (s) :
    Bounded limit count fuel (PQ.VM.loop ctx limit body fuel count s) := by
  induction fuel generalizing count s with
  | zero =>
    simp only [PQ.VM.loop]
    split
    · exact finish_bound h _
    · exact done_bound h
  | succ fuel ih =>
    simp only [PQ.VM.loop]
    split
    · exact finish_bound h _
    · split
      · exact done_bound h
      · exact dispatch_bound h ih _ _ _

/-- Every terminating VM path, including every failure and a negative
verification reply, is bounded without assuming a successful authorization.
The event count also bounds both hash requests and verification requests;
each body loop iteration emits at most one event. -/
theorem execute_work {ctx length opened events result}
    (run : PQ.VM.Runs (PQ.VM.execute ctx length opened) events result) :
    PQ.VM.verifyEvents events ≤ (work length opened.body.data.size).2 ∧
      events.length ≤ (work length opened.body.data.size).1 := by
  simp only [PQ.VM.execute] at run
  split at run
  · cases run; simp [work, PQ.VM.verifyEvents]
  split at run
  · cases run; simp [work, PQ.VM.verifyEvents]
  simpa [work] using loop_bound ctx (PQ.VM.budget length) opened.body.data
    opened.body.data.size 0 (Nat.zero_le _) _ _ _ run

private theorem fold_ge (es : List PQ.VM.Event) (n : Nat) :
    n ≤ es.foldl (fun k event => match event with | .verify .. => k + 1 | _ => k) n := by
  induction es generalizing n with
  | nil => simp
  | cons e es ih =>
    cases e with
    | hash => exact ih n
    | verify => exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

private theorem verify_prefix (before after : List PQ.VM.Event) :
    PQ.VM.verifyEvents before ≤ PQ.VM.verifyEvents (before ++ after) := by
  simp only [PQ.VM.verifyEvents, List.foldl_append]
  exact fold_ge after _

theorem execute_hash_work {ctx length opened events result}
    (run : PQ.VM.Runs (PQ.VM.execute ctx length opened) events result) :
    hashEvents events ≤ opened.body.data.size :=
  Nat.le_trans (hashEvents_le events) (execute_work run).2

/-- A provider may stop at any prefix of a terminating path. No assumption is
made about the missing replies; availability is not implied by this theorem. -/
theorem prefix_work {ctx length opened events before suffix result}
    (run : PQ.VM.Runs (PQ.VM.execute ctx length opened) events result)
    (prefix_eq : events = before ++ suffix) :
    before.length ≤ opened.body.data.size ∧
      PQ.VM.verifyEvents before ≤ PQ.VM.budget length := by
  have h := execute_work run
  have v := verify_prefix before suffix
  rw [← prefix_eq] at v
  have l := h.2
  rw [prefix_eq, List.length_append] at l
  simp only [work] at h l
  exact ⟨by omega, Nat.le_trans v h.1⟩

/-- Every suspended plan has a finite extension for some replies. This is
a logical extension only: it does not assert that a real provider responds. -/
private theorem plan_extension (plan : PQ.VM.Plan) :
    ∃ events result, PQ.VM.Runs plan events result := by
  induction plan with
  | done result => exact ⟨[], result, .done⟩
  | hash site double input resume ih =>
    let output : ByteArray := ⟨Array.replicate 32 0⟩
    obtain ⟨events, result, tail⟩ := ih output
    exact ⟨.hash site double input output :: events, result,
      .hash (by decide) tail⟩
  | verify site key signature resume ih =>
    obtain ⟨events, result, tail⟩ := ih false
    exact ⟨.verify site key signature false :: events, result, .verify tail⟩

private theorem consumed_extend {plan before next after result}
    (consumed : PQ.Consumed plan before next)
    (tail : PQ.VM.Runs next after result) :
    PQ.VM.Runs plan (before ++ after) result := by
  induction consumed generalizing after result with
  | nil => simpa using tail
  | hash width _ ih => simpa using PQ.VM.Runs.hash width (ih tail)
  | verify _ ih => simpa using PQ.VM.Runs.verify (ih tail)

/-- Direct provider stops need no assumption that the provider ever supplies
another reply: extend the finite suspended plan only as a proof device. -/
theorem stopped_work {ctx length opened before next}
    (stopped : PQ.Consumed (PQ.VM.execute ctx length opened) before next) :
    before.length ≤ opened.body.data.size ∧
      PQ.VM.verifyEvents before ≤ PQ.VM.budget length := by
  obtain ⟨after, result, tail⟩ := plan_extension next
  exact prefix_work (consumed_extend stopped tail) rfl

/-- Independent fixed per-job verification bound; this is not the static
sigop charge, which counts syntactic check instructions in the body. -/
theorem execute_verify_caps {ctx length opened events result}
    (run : PQ.VM.Runs (PQ.VM.execute ctx length opened) events result) :
    PQ.VM.verifyEvents events ≤ length / 7812 ∧ PQ.VM.verifyEvents events ≤ 20 := by
  have h := (execute_work run).1
  simp only [work, PQ.VM.budget] at h
  exact ⟨Nat.le_trans h (Nat.min_le_left ..), Nat.le_trans h (Nat.min_le_right ..)⟩

/-- The executable worst-case selector for one source: the first component
bounds all VM provider events, the second only nonempty signature checks.
A body over 10,000 bytes is refused before the loop. -/
def sourceWork (sourceBytes jobs : Nat) : Nat × Nat :=
  (10000 * jobs, min (sourceBytes / 7812) (20 * jobs))

theorem execute_event_cap {ctx length opened events result}
    (run : PQ.VM.Runs (PQ.VM.execute ctx length opened) events result) :
    events.length ≤ 10000 := by
  have bound := (execute_work run).2
  simp only [work] at bound
  by_cases size : opened.body.data.size > 10000
  · simp only [PQ.VM.execute, size, ↓reduceIte] at run
    cases run
    simp
  · omega

theorem stopped_event_cap {ctx length opened before next}
    (stopped : PQ.Consumed (PQ.VM.execute ctx length opened) before next) :
    before.length ≤ 10000 := by
  obtain ⟨after, result, tail⟩ := plan_extension next
  have bound := execute_event_cap (consumed_extend stopped tail)
  rw [List.length_append] at bound
  omega

/-- Runs may end in success or any failure, including a false signature
reply. The disjointness and same-source fencing are those of the actual
resource records; no successful authorization or trace-length premise is
used. -/
theorem aggregate_runs {lo hi} {records : List PQ.Record}
    (within : PQ.Within lo hi (records.map PQ.Record.resource))
    (runs : ∀ r ∈ records, ∃ opened result,
      PQ.VM.Runs (PQ.program r.input opened) r.events result) :
    (records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤ (hi - lo) / 7812 ∧
    (records.map (fun r => r.events.length)).sum ≤ 10000 * records.length ∧
    (records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤ 20 * records.length := by
  have dynamic : (records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤ (hi - lo) / 7812 := by
    have h := PQ.sum_bound within (by
      intro item member
      obtain ⟨r, mem, rfl⟩ := List.mem_map.mp member
      obtain ⟨opened, result, path⟩ := runs r mem
      exact (execute_verify_caps path).1)
    simpa [PQ.Record.resource, List.map_map, Function.comp_def] using h
  have counts : (records.map (fun r => r.events.length)).sum ≤ 10000 * records.length ∧
      (records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤ 20 * records.length := by
    clear within dynamic
    induction records with
    | nil => simp
    | cons r rs ih =>
      have head := runs r (by simp)
      obtain ⟨opened, result, path⟩ := head
      have tail := ih (fun x mem => runs x (by simp [mem]))
      have a := execute_event_cap path
      have b := (execute_verify_caps path).2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      constructor <;> omega
  exact ⟨dynamic, counts.1, counts.2⟩

/-- Instantiation for the actual source and records in acceptance resources.
The paths need not be successful; their original scripts are the fenced spans
recorded in the resource contract. -/
theorem resources_runs {p a} (resources : Resources p a)
    (runs : ∀ r ∈ a.pq.records, ∃ opened result,
      PQ.VM.Runs (PQ.program r.input opened) r.events result) :
    (a.pq.records.map (fun r => r.events.length)).sum ≤
        (sourceWork p.flight.context.source.remaining a.pq.records.length).1 ∧
    (a.pq.records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤
        (sourceWork p.flight.context.source.remaining a.pq.records.length).2 := by
  obtain ⟨dynamic, events, jobs⟩ := aggregate_runs resources.disjoint runs
  simpa [sourceWork, Zcash.Encoding.Fields.Cursor.remaining] using
    And.intro events (Nat.le_min.mpr ⟨dynamic, jobs⟩)

/-- The fixed consensus charge is a separate syntactic quantity. The
resource contract bounds it together with the legacy and P2SH charges; it
is not substituted for the number of reached verification requests. -/
theorem resources_static_cap {p a} (resources : Resources p a) :
    (a.pq.records.map (fun r => r.resource.sigops)).sum ≤ 20000 := by
  have limit := resources.limit
  omega

/-- The successful authorization interface supplies those actual paths
directly. Failure paths are covered separately by `resources_runs`. -/
theorem resources_authorized {p build a}
    (inputs : ModernInputs p build a) (resources : Resources p a) :
    (a.pq.records.map (fun r => r.events.length)).sum ≤
        (sourceWork p.flight.context.source.remaining a.pq.records.length).1 ∧
    (a.pq.records.map (fun r => PQ.VM.verifyEvents r.events)).sum ≤
        (sourceWork p.flight.context.source.remaining a.pq.records.length).2 := by
  apply resources_runs resources
  intro r member
  obtain ⟨opened, count, _, _, _, run⟩ := inputs.pqRun r member
  exact ⟨opened, .ok count, run⟩

end Zcash.Experimental.NU8.Resources.PQ
