module

public import Zcash.Experimental.NU8.Resources.Collector

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.ReplayWork

open Zcash.Experimental.NU8
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Primitives.Blake2b256 (Interpretation)

/-- The actual old-Script message checker, with the signing-tree work of
only the verification messages reached before its first refusal. The
verification that refuses is included: `message` runs before `consume`. -/
def signing (hash : Interpretation) (j : Acceptance.OldScript.Job) :
    List VM.Event → List VM.Event → Except ScriptDigest.Error Unit × ((Node → Nat) → Nat)
  | [], [] => (.ok (), fun _ => 0)
  | [], _ :: _ => (.error .discrepancy, fun _ => 0)
  | .verify trial digest answer :: rest, supplied =>
    let event := VM.Event.verify trial digest answer
    let here := fun m => OldDigest.eventWork m j event
    match ScriptDigest.message hash j.signing j.previous j.input trial with
    | .error e => (.error e, here)
    | .ok demand =>
      match ScriptDigest.consume trial digest supplied demand with
      | .error e => (.error e, here)
      | .ok remaining =>
        let tail := signing hash j rest remaining
        (tail.1, fun m => here m + tail.2 m)
  | _ :: rest, supplied => signing hash j rest supplied

/-- Erasure is the maintained dynamic checker, including its first failure. -/
theorem signing_erases (hash : Interpretation) (j : Acceptance.OldScript.Job)
    (events supplied : List VM.Event) :
    (signing hash j events supplied).1 =
      ScriptDigest.check hash j.signing j.previous j.input events supplied := by
  induction events generalizing supplied with
  | nil => cases supplied <;> rfl
  | cons event rest ih =>
    cases event with
    | attempt candidate => exact ih supplied
    | hash site alg input output => exact ih supplied
    | verify trial digest answer =>
      simp only [signing, ScriptDigest.check]
      cases h : ScriptDigest.message hash j.signing j.previous j.input trial with
      | error e => simp [bind, Except.bind]
      | ok demand =>
        cases hc : ScriptDigest.consume trial digest supplied demand with
        | error e => simp [hc, bind, Except.bind]
        | ok remaining => simpa [hc, bind, Except.bind] using ih remaining

/-- A failure never charges the unvisited suffix. -/
theorem signing_le (hash : Interpretation) (j : Acceptance.OldScript.Job)
    (events supplied : List VM.Event) (measure : Node → Nat) :
    (signing hash j events supplied).2 measure ≤ OldDigest.eventsWork measure j events := by
  induction events generalizing supplied with
  | nil => cases supplied <;> simp [signing, OldDigest.eventsWork]
  | cons event rest ih =>
    cases event with
    | attempt candidate => simpa [signing, OldDigest.eventsWork, OldDigest.eventWork] using ih supplied
    | hash site alg input output => simpa [signing, OldDigest.eventsWork, OldDigest.eventWork] using ih supplied
    | verify trial digest answer =>
      simp only [signing]
      cases h : ScriptDigest.message hash j.signing j.previous j.input trial with
      | error e => simp [OldDigest.eventsWork]
      | ok demand =>
        cases hc : ScriptDigest.consume trial digest supplied demand with
        | error e => simp [hc, OldDigest.eventsWork]
        | ok remaining =>
          simp only [hc, OldDigest.eventsWork, List.map_cons, List.sum_cons]
          exact Nat.add_le_add_left (ih remaining) _

/-- A completed old replay followed by its actual dynamic signing check.
A failing signing check is charged only through its first refused message. -/
inductive OldRecord (hash : Interpretation) (j : Acceptance.OldScript.Job)
    (events : List VM.Event) :
    Except VM.Failure Unit → Except ScriptDigest.Error Unit → Collector.Cost → Prop where
  | run (execution : VM.Runs (Acceptance.OldScript.program j) events verdict)
      (trace : LegacyWalk.EvaluationTrace (ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey events verdict chunks)
      (checkedEq : (signing hash j events []).1 = checked) :
      OldRecord hash j events verdict checked
        (Collector.charge chunks.length events.length events.length (signing hash j events []).2)

theorem oldRecord_bound (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    {hash j events verdict checked cost} (run : OldRecord hash j events verdict checked cost) :
    Collector.Below cost (Collector.oldLimit j) := by
  cases run with
  | run execution trace checkedEq =>
    have full := Collector.oldBound prim digest (Collector.OldVisit.finished execution trace)
    apply Collector.charge_le
    · exact full Collector.Unit.advances
    · exact full Collector.Unit.issued
    · exact full Collector.Unit.events
    · intro m
      exact Nat.le_trans (signing_le hash j events [] m) (full (Collector.Unit.sign m))

theorem oldRecord_exists (hash : Interpretation) (prim : VM.Primitives)
    (digest : Zcash.Primitives.Blake2b256.Digest) (j : Acceptance.OldScript.Job)
    {events verdict} (execution : VM.Runs (Acceptance.OldScript.program j) events verdict) :
    ∃ checked cost, OldRecord hash j events verdict checked cost ∧
      checked = ScriptDigest.check hash j.signing j.previous j.input events [] ∧
      Collector.Below cost (Collector.oldLimit j) := by
  obtain ⟨chunks, trace, _, _, _⟩ := LegacyWalk.old_complete_trace j digest execution
  let run : OldRecord hash j events verdict (signing hash j events []).1
      (Collector.charge chunks.length events.length events.length (signing hash j events []).2) :=
    .run execution trace rfl
  exact ⟨_, _, run, signing_erases hash j events [], oldRecord_bound prim digest run⟩

/-- This relation follows the maintained scan's guards and recursion. It
admits only replays for which the retained event sequence is a VM run;
the run may return either semantic verdict, and the message check may fail. -/
inductive OldScan (hash : Interpretation) :
    List Acceptance.OldScript.Job → List Acceptance.OldScript.Record →
    Except Acceptance.OldScript.Error Unit → Collector.Cost → Prop where
  | done : OldScan hash [] [] (.ok ()) Collector.zero
  | missing : OldScan hash (j :: js) [] (.error .association) Collector.zero
  | surplus : OldScan hash [] (r :: rs) (.error .association) Collector.zero
  | association (different : r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input) :
      OldScan hash (j :: js) (r :: rs) (.error .association) Collector.zero
  | signingFailure (same : ¬ (r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input))
      (record : OldRecord hash j r.events verdict (.error e) cost) :
      OldScan hash (j :: js) (r :: rs) (.error (.signing e)) cost
  | scriptFailure (same : ¬ (r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input))
      (record : OldRecord hash j r.events (.error e) (.ok ()) cost) :
      OldScan hash (j :: js) [r] (.error (.script j.occurrence j.input e)) cost
  | scriptSurplus (same : ¬ (r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input))
      (record : OldRecord hash j r.events (.error e) (.ok ()) cost) :
      OldScan hash (j :: js) (r :: r' :: rs) (.error .association) cost
  | next (same : ¬ (r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input))
      (record : OldRecord hash j r.events (.ok ()) (.ok ()) cost)
      (tail : OldScan hash js rs result rest) :
      OldScan hash (j :: js) (r :: rs) result (Collector.add cost rest)

theorem oldScan_bound (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    {hash jobs records result cost} (run : OldScan hash jobs records result cost) :
    Collector.Below cost (Collector.total Collector.oldLimit jobs) := by
  induction run with
  | done | missing | surplus | association => exact fun _ => Nat.zero_le _
  | signingFailure _ record | scriptFailure _ record | scriptSurplus _ record =>
    exact fun i => Nat.le_trans (oldRecord_bound prim digest record i) (Nat.le_add_right ..)
  | next _ record _ ih =>
    exact Collector.plus (oldRecord_bound prim digest record) ih

theorem oldScan_erases {hash jobs records result cost} (run : OldScan hash jobs records result cost) :
    Acceptance.OldScript.scan hash jobs records = result := by
  induction run with
  | done | missing | surplus => rfl
  | association different =>
    simp only [Acceptance.OldScript.scan, different, ↓reduceIte]
    rfl
  | signingFailure same record =>
    cases record with
    | run execution trace checkedEq =>
      have replay := (VM.replay_iff ..).mpr execution
      simp_all [Acceptance.OldScript.scan, bind, Except.bind, Except.mapError, ← signing_erases] <;> rfl
  | scriptFailure same record =>
    cases record with
    | run execution trace checkedEq =>
      have replay := (VM.replay_iff ..).mpr execution
      simp_all [Acceptance.OldScript.scan, bind, Except.bind, Except.mapError, ← signing_erases] <;> rfl
  | scriptSurplus same record =>
    cases record with
    | run execution trace checkedEq =>
      have replay := (VM.replay_iff ..).mpr execution
      simp_all [Acceptance.OldScript.scan, bind, Except.bind, Except.mapError, ← signing_erases] <;> rfl
  | next same record tail ih =>
    cases record with
    | run execution trace checkedEq =>
      have replay := (VM.replay_iff ..).mpr execution
      simp_all [Acceptance.OldScript.scan, bind, Except.bind, Except.mapError, ← signing_erases] <;> rfl

/-- Only records actually reached after the association guard require a
complete VM reply. This does not require a successful Script verdict or a
successful signing check, nor constrain records after a semantic stop. -/
def OldReplies (hash : Interpretation) :
    List Acceptance.OldScript.Job → List Acceptance.OldScript.Record → Prop
  | j :: js, r :: rs =>
    if r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input then True
    else ∃ verdict, VM.Runs (Acceptance.OldScript.program j) r.events verdict ∧
      (verdict = .ok () →
        ScriptDigest.check hash j.signing j.previous j.input r.events [] = .ok () →
        OldReplies hash js rs)
  | _, _ => True

theorem oldScan_exists (hash : Interpretation) (prim : VM.Primitives)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (jobs : List Acceptance.OldScript.Job) (records : List Acceptance.OldScript.Record)
    (replies : OldReplies hash jobs records) :
    ∃ cost, OldScan hash jobs records (Acceptance.OldScript.scan hash jobs records) cost ∧
      Collector.Below cost (Collector.total Collector.oldLimit jobs) := by
  induction jobs generalizing records with
  | nil =>
    cases records with
    | nil => exact ⟨_, .done, fun _ => Nat.zero_le _⟩
    | cons r rs => exact ⟨_, .surplus, fun _ => Nat.zero_le _⟩
  | cons j js ih =>
    cases records with
    | nil => exact ⟨_, .missing, fun _ => Nat.zero_le _⟩
    | cons r rs =>
      by_cases same : r.occurrence ≠ j.occurrence ∨ r.input ≠ j.input
      · have walk : OldScan hash (j :: js) (r :: rs) (.error .association) Collector.zero :=
          .association same
        rw [oldScan_erases walk]
        exact ⟨_, walk, oldScan_bound prim digest walk⟩
      · simp only [OldReplies, same, ↓reduceIte] at replies
        obtain ⟨verdict, execution, tailReplies⟩ := replies
        obtain ⟨checked, cost, record, check, bound⟩ :=
          oldRecord_exists hash prim digest j execution
        cases checked with
        | error e =>
          have walk : OldScan hash (j :: js) (r :: rs) (.error (.signing e)) cost :=
            .signingFailure same record
          rw [oldScan_erases walk]
          exact ⟨_, walk, oldScan_bound prim digest walk⟩
        | ok u =>
          cases u
          cases verdict with
          | error e =>
            cases rs with
            | nil =>
              have walk : OldScan hash (j :: js) [r]
                  (.error (.script j.occurrence j.input e)) cost := .scriptFailure same record
              rw [oldScan_erases walk]
              exact ⟨_, walk, oldScan_bound prim digest walk⟩
            | cons r' rs =>
              have walk : OldScan hash (j :: js) (r :: r' :: rs) (.error .association) cost :=
                .scriptSurplus same record
              rw [oldScan_erases walk]
              exact ⟨_, walk, oldScan_bound prim digest walk⟩
          | ok u =>
            cases u
            obtain ⟨tailCost, tail, _⟩ := ih rs (tailReplies rfl check.symm)
            have walk := OldScan.next same record tail
            rw [oldScan_erases walk]
            exact ⟨_, walk, oldScan_bound prim digest walk⟩

def legacyMessages (r : Authorization.Legacy.Record) : Bool :=
  r.events.all (fun e => match e with
    | .verify _ d _ => decide (d = r.input.message.val)
    | _ => true)

theorem legacyReplay (r : Authorization.Legacy.Record) :
    Authorization.Legacy.replay r =
      if legacyMessages r then VM.replay (Authorization.Legacy.program r.input) r.events
      else .error .foreign := rfl

/-- The scan charges a VM visit only after the maintained message guard. -/
inductive LegacyScan :
    List Authorization.Legacy.Job → List Authorization.Legacy.Record →
    Except Authorization.Legacy.Error Unit → Collector.Cost → Prop where
  | done : LegacyScan [] [] (.ok ()) Collector.zero
  | missing : LegacyScan (j :: js) [] (.error .association) Collector.zero
  | surplus : LegacyScan [] (r :: rs) (.error .association) Collector.zero
  | association (different : r.input ≠ j) :
      LegacyScan (j :: js) (r :: rs) (.error .association) Collector.zero
  | foreign (same : r.input = j) (bad : legacyMessages r = false) :
      LegacyScan (j :: js) (r :: rs) (.error (.mismatch .foreign)) Collector.zero
  | scriptFailure (same : r.input = j) (good : legacyMessages r = true)
      (visit : Collector.LegacyVisit j r.events false cost)
      (execution : VM.Runs (Authorization.Legacy.program j) r.events (.error e)) :
      LegacyScan (j :: js) [r] (.error (.script j.occurrence j.context.inputIndex e)) cost
  | scriptSurplus (same : r.input = j) (good : legacyMessages r = true)
      (visit : Collector.LegacyVisit j r.events false cost)
      (execution : VM.Runs (Authorization.Legacy.program j) r.events (.error e)) :
      LegacyScan (j :: js) (r :: r' :: rs) (.error .association) cost
  | next (same : r.input = j) (good : legacyMessages r = true)
      (visit : Collector.LegacyVisit j r.events false cost)
      (execution : VM.Runs (Authorization.Legacy.program j) r.events (.ok ()))
      (tail : LegacyScan js rs result rest) :
      LegacyScan (j :: js) (r :: rs) result (Collector.add cost rest)

theorem legacyScan_bound (prim : VM.Primitives) {jobs records result cost}
    (walk : LegacyScan jobs records result cost) :
    Collector.Below cost (Collector.total Collector.legacyLimit jobs) := by
  induction walk with
  | done | missing | surplus | association | foreign => exact fun _ => Nat.zero_le _
  | scriptFailure _ _ visit _ | scriptSurplus _ _ visit _ =>
    exact fun i => Nat.le_trans (Collector.legacyBound prim visit i) (Nat.le_add_right ..)
  | next _ _ visit _ _ ih => exact Collector.plus (Collector.legacyBound prim visit) ih

theorem legacyScan_erases {jobs records result cost} (walk : LegacyScan jobs records result cost) :
    Authorization.Legacy.scan jobs records = result := by
  induction walk with
  | done | missing | surplus => rfl
  | association different => simp [Authorization.Legacy.scan, different]
  | foreign same bad =>
    simp only [Authorization.Legacy.scan, same, ↓reduceIte, legacyReplay, bad, Bool.false_eq_true]
  | scriptFailure same good visit execution =>
    have replay := (VM.replay_iff ..).mpr execution
    simp only [Authorization.Legacy.scan, legacyReplay, good, ↓reduceIte, same, replay]
    first | rfl | exact ih
  | scriptSurplus same good visit execution =>
    have replay := (VM.replay_iff ..).mpr execution
    simp only [Authorization.Legacy.scan, legacyReplay, good, ↓reduceIte, same, replay]
    first | rfl | exact ih
  | next same good visit execution tail ih =>
    have replay := (VM.replay_iff ..).mpr execution
    simp only [Authorization.Legacy.scan, legacyReplay, good, ↓reduceIte, same, replay]
    first | rfl | exact ih

def LegacyReplies :
    List Authorization.Legacy.Job → List Authorization.Legacy.Record → Prop
  | j :: js, r :: rs =>
    if r.input ≠ j ∨ legacyMessages r = false then True
    else ∃ verdict, VM.Runs (Authorization.Legacy.program j) r.events verdict ∧
      (verdict = .ok () → LegacyReplies js rs)
  | _, _ => True

theorem legacyScan_exists (prim : VM.Primitives)
    (jobs : List Authorization.Legacy.Job) (records : List Authorization.Legacy.Record)
    (replies : LegacyReplies jobs records) :
    ∃ cost, LegacyScan jobs records (Authorization.Legacy.scan jobs records) cost ∧
      Collector.Below cost (Collector.total Collector.legacyLimit jobs) := by
  induction jobs generalizing records with
  | nil =>
    cases records with
    | nil => exact ⟨_, .done, fun _ => Nat.zero_le _⟩
    | cons r rs => exact ⟨_, .surplus, fun _ => Nat.zero_le _⟩
  | cons j js ih =>
    cases records with
    | nil => exact ⟨_, .missing, fun _ => Nat.zero_le _⟩
    | cons r rs =>
      by_cases same : r.input = j
      · cases good : legacyMessages r with
        | false =>
          have walk : LegacyScan (j :: js) (r :: rs) (.error (.mismatch .foreign)) Collector.zero :=
            .foreign same good
          rw [legacyScan_erases walk]
          exact ⟨_, walk, legacyScan_bound prim walk⟩
        | true =>
          simp only [LegacyReplies, same, ne_eq, not_true_eq_false, good, Bool.true_eq_false,
            or_self, ↓reduceIte] at replies
          obtain ⟨verdict, execution, tailReplies⟩ := replies
          obtain ⟨chunks, trace, _, _, _⟩ := LegacyWalk.legacy_complete_trace execution
          let visit : Collector.LegacyVisit j r.events false
              (Collector.charge chunks.length r.events.length r.events.length) := .finished execution trace
          cases verdict with
          | error e =>
            cases rs with
            | nil =>
              have walk : LegacyScan (j :: js) [r]
                  (.error (.script j.occurrence j.context.inputIndex e)) _ :=
                .scriptFailure same good visit execution
              rw [legacyScan_erases walk]
              exact ⟨_, walk, legacyScan_bound prim walk⟩
            | cons r' rs =>
              have walk : LegacyScan (j :: js) (r :: r' :: rs) (.error .association) _ :=
                .scriptSurplus same good visit execution
              rw [legacyScan_erases walk]
              exact ⟨_, walk, legacyScan_bound prim walk⟩
          | ok u =>
            cases u
            obtain ⟨_, tail, _⟩ := ih rs (tailReplies rfl)
            have walk := LegacyScan.next same good visit execution tail
            rw [legacyScan_erases walk]
            exact ⟨_, walk, legacyScan_bound prim walk⟩
      · have walk : LegacyScan (j :: js) (r :: rs) (.error .association) Collector.zero :=
          .association same
        rw [legacyScan_erases walk]
        exact ⟨_, walk, legacyScan_bound prim walk⟩

def PQEntry (s : Authorization.PQ.Session) (r : Authorization.PQ.Record) : Prop :=
  ∃ opened, Authorization.PQ.VM.parse r.input.script r.input.commitment = .ok opened ∧
    r.body = some opened.body.data ∧
    ∀ c ∈ r.calls, c.header = Authorization.PQ.header s r.input opened.body.data

inductive PQScan (s : Authorization.PQ.Session) :
    List Authorization.PQ.Job → List Authorization.PQ.Record →
    Except Authorization.PQ.Error Unit → Collector.Cost → Prop where
  | done : PQScan s [] [] (.ok ()) Collector.zero
  | missing : PQScan s (j :: js) [] (.error .association) Collector.zero
  | surplus : PQScan s [] (r :: rs) (.error .association) Collector.zero
  | association (different : r.input ≠ j) :
      PQScan s (j :: js) (r :: rs) (.error .association) Collector.zero
  | refused (same : r.input = j) (noEntry : ¬ PQEntry s r)
      (replay : Authorization.PQ.replay s r = none) :
      PQScan s (j :: js) (r :: rs) (.error .association) Collector.zero
  | scriptFailure (same : r.input = j) (replay : Authorization.PQ.replay s r = some (.error e))
      (visit : Collector.PQVisit j r.events false cost) :
      PQScan s (j :: js) [r] (.error (.script j.occurrence j.index e)) cost
  | scriptSurplus (same : r.input = j) (replay : Authorization.PQ.replay s r = some (.error e))
      (visit : Collector.PQVisit j r.events false cost) :
      PQScan s (j :: js) (r :: r' :: rs) (.error .association) cost
  | next (same : r.input = j) (replay : Authorization.PQ.replay s r = some (.ok n))
      (visit : Collector.PQVisit j r.events false cost) (tail : PQScan s js rs result rest) :
      PQScan s (j :: js) (r :: rs) result (Collector.add cost rest)

theorem pqScan_bound {s jobs records result cost} (walk : PQScan s jobs records result cost) :
    Collector.Below cost (Collector.total Collector.pqLimit jobs) := by
  induction walk with
  | done | missing | surplus | association | refused => exact fun _ => Nat.zero_le _
  | scriptFailure _ _ visit | scriptSurplus _ _ visit =>
    exact fun i => Nat.le_trans (Collector.pqBound visit i) (Nat.le_add_right ..)
  | next _ _ visit _ ih => exact Collector.plus (Collector.pqBound visit) ih

theorem pqScan_erases {s jobs records result cost} (walk : PQScan s jobs records result cost) :
    Authorization.PQ.scan s jobs records = result := by
  induction walk with
  | done | missing | surplus => rfl
  | association different => simp [Authorization.PQ.scan, different]
  | refused same _ replay => simp [Authorization.PQ.scan, same, replay]
  | scriptFailure same replay visit => simp [Authorization.PQ.scan, same, replay]
  | scriptSurplus same replay visit => simp [Authorization.PQ.scan, same, replay]
  | next same replay visit tail ih => simp [Authorization.PQ.scan, same, replay, ih]

/-- At each entered PQ VM, a replayable reply is required; parse and header
refusals do not require a VM reply. No successful verdict is assumed. -/
def PQReplies (s : Authorization.PQ.Session) :
    List Authorization.PQ.Job → List Authorization.PQ.Record → Prop
  | j :: js, r :: rs =>
    if r.input ≠ j then True
    else (PQEntry s r → ∃ verdict, Authorization.PQ.replay s r = some verdict) ∧
      (∀ n, Authorization.PQ.replay s r = some (.ok n) → PQReplies s js rs)
  | _, _ => True

theorem pqScan_exists (s : Authorization.PQ.Session)
    (jobs : List Authorization.PQ.Job) (records : List Authorization.PQ.Record)
    (replies : PQReplies s jobs records) :
    ∃ cost, PQScan s jobs records (Authorization.PQ.scan s jobs records) cost ∧
      Collector.Below cost (Collector.total Collector.pqLimit jobs) := by
  induction jobs generalizing records with
  | nil =>
    cases records with
    | nil => exact ⟨_, .done, fun _ => Nat.zero_le _⟩
    | cons r rs => exact ⟨_, .surplus, fun _ => Nat.zero_le _⟩
  | cons j js ih =>
    cases records with
    | nil => exact ⟨_, .missing, fun _ => Nat.zero_le _⟩
    | cons r rs =>
      by_cases same : r.input = j
      · simp only [PQReplies, same, ne_eq, not_true_eq_false, ↓reduceIte] at replies
        cases replay : Authorization.PQ.replay s r with
        | none =>
          have noEntry : ¬ PQEntry s r := by
            intro entry
            obtain ⟨result, some⟩ := replies.1 entry
            rw [replay] at some
            cases some
          have walk : PQScan s (j :: js) (r :: rs) (.error .association) Collector.zero :=
            .refused same noEntry replay
          rw [pqScan_erases walk]
          exact ⟨_, walk, pqScan_bound walk⟩
        | some verdict =>
          obtain ⟨n, job, _⟩ := PQWalk.checker_run replay
          rw [same] at job
          let visit : Collector.PQVisit j r.events false (Collector.charge n r.events.length r.events.length) :=
            .finished job
          cases verdict with
          | error e =>
            cases rs with
            | nil =>
              have walk : PQScan s (j :: js) [r] (.error (.script j.occurrence j.index e)) _ :=
                .scriptFailure same replay visit
              rw [pqScan_erases walk]
              exact ⟨_, walk, pqScan_bound walk⟩
            | cons r' rs =>
              have walk : PQScan s (j :: js) (r :: r' :: rs) (.error .association) _ :=
                .scriptSurplus same replay visit
              rw [pqScan_erases walk]
              exact ⟨_, walk, pqScan_bound walk⟩
          | ok k =>
            obtain ⟨_, tail, _⟩ := ih rs (replies.2 k replay)
            have walk := PQScan.next same replay visit tail
            rw [pqScan_erases walk]
            exact ⟨_, walk, pqScan_bound walk⟩
      · have walk : PQScan s (j :: js) (r :: rs) (.error .association) Collector.zero :=
          .association same
        rw [pqScan_erases walk]
        exact ⟨_, walk, pqScan_bound walk⟩

def binding (p : Policy.Prepared) :=
  Authorization.Legacy.binding p.flight.context.profile p.request

def session (p : Policy.Prepared) (build : Authorization.PQ.Build) : Authorization.PQ.Session :=
  ⟨binding p, build⟩

def legacyGate (p : Policy.Prepared) (a : Policy.Answers) : Bool :=
  decide (a.legacy.scope = binding p)

def pqGate (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers) : Bool :=
  (Authorization.Legacy.finish p.flight.context.profile p.request p.proposal a.legacy).isOk &&
    Authorization.PQ.supported p.proposal && decide (a.pq.session = session p build)

def oldGate (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) : Bool :=
  (Policy.finish p build a).isOk && decide (old.scope = binding p) &&
    (Acceptance.OldScript.plan p).isOk

/-- Result projection of the owner recursion. These functions retain the
same guards, errors and coverage payloads as the maintained finalizers. -/
def legacyResult (p : Policy.Prepared) (a : Policy.Answers) :
    Except Authorization.Legacy.Error Authorization.Legacy.Coverage :=
  if legacyGate p a then
    match Authorization.Legacy.scan (Authorization.Legacy.jobs p.proposal) a.legacy.records with
    | .ok () => .ok ⟨p.proposal, a.legacy.records⟩
    | .error e => .error e
  else .error .association

def pqResult (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers) :
    Except Authorization.PQ.Error Authorization.PQ.Coverage :=
  if Authorization.PQ.supported p.proposal then
    if a.pq.session = session p build then
      match Authorization.PQ.scan (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records with
      | .ok () => .ok ⟨p.proposal, a.pq.records⟩
      | .error e => .error e
    else .error .association
  else .error .unsupported

def oldResult (p : Policy.Prepared) (old : Acceptance.OldScript.Transcript) :
    Except Acceptance.OldScript.Error Unit :=
  if old.scope = binding p then
    match Acceptance.OldScript.plan p with
    | .error e => .error e
    | .ok jobs => Acceptance.OldScript.scan Zcash.Primitives.Blake2b256.Model.hash jobs old.records
  else .error .association

def policyResult (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers) :
    Except Policy.Failure Policy.PolicyChecked := do
  let _ ← (legacyResult p a).mapError Policy.legacyError
  let pq ← (pqResult p build a).mapError Policy.pqError
  let cost ← (Policy.charge p.flight.context.source p.flight.transactions p.proposal pq.records).mapError
    Policy.Failure.resource
  return ⟨p.flight.context, p.block.fingerprint, p.block.headerId, cost⟩

def result (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) :
    Except Acceptance.Transparent.Failure Policy.PolicyChecked := do
  let checked ← (policyResult p build a).mapError Acceptance.Transparent.policyFailure
  let _ ← (oldResult p old).mapError Acceptance.Transparent.oldFailure
  return checked

theorem legacyResult_eq (p : Policy.Prepared) (a : Policy.Answers) :
    legacyResult p a =
      Authorization.Legacy.finish p.flight.context.profile p.request p.proposal a.legacy := by
  unfold legacyResult legacyGate Authorization.Legacy.finish binding
  split <;> simp_all
  split <;> simp_all

theorem pqResult_eq (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers) :
    pqResult p build a = Authorization.PQ.finish (session p build) p.proposal a.pq := by
  unfold pqResult Authorization.PQ.finish
  split <;> try rfl
  split <;> try rfl
  split <;> simp_all

theorem oldResult_eq (p : Policy.Prepared) (old : Acceptance.OldScript.Transcript) :
    oldResult p old =
      Acceptance.OldScript.finish Zcash.Primitives.Blake2b256.Model.hash p old := by
  unfold oldResult Acceptance.OldScript.finish binding
  split <;> simp_all [bind, Except.bind] <;> try rfl
  split <;> simp_all

theorem result_eq (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) :
    result p build a old = Acceptance.Transparent.check p build a old := by
  simp only [result, policyResult, Acceptance.Transparent.check, Policy.finish,
    legacyResult_eq, pqResult_eq, oldResult_eq, session, binding]

/-- Only actually entered replay calls need complete event replies. Local
association guards and semantic failures remain part of the checked path. -/
def WellFormed (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) : Prop :=
  (legacyGate p a = true →
    LegacyReplies (Authorization.Legacy.jobs p.proposal) a.legacy.records) ∧
  (pqGate p build a = true →
    PQReplies (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records) ∧
  (oldGate p build a old = true →
    OldReplies Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) old.records)

/-- Source-associated replies are stated per record, independently of the
checker branches or any work estimate. A returned Script error is allowed. -/
def Associated (p : Policy.Prepared) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) : Prop :=
  (∀ r ∈ a.legacy.records, ∃ verdict,
    VM.Runs (Authorization.Legacy.program r.input) r.events verdict) ∧
  (∀ r ∈ a.pq.records, ∀ opened,
    Authorization.PQ.VM.parse r.input.script r.input.commitment = .ok opened →
    ∃ verdict, Authorization.PQ.VM.Runs (Authorization.PQ.program r.input opened) r.events verdict) ∧
  (∀ j ∈ Collector.oldJobs p, ∀ r ∈ old.records,
    r.occurrence = j.occurrence → r.input = j.input →
    ∃ verdict, VM.Runs (Acceptance.OldScript.program j) r.events verdict)

theorem legacyReplies_of_records (jobs : List Authorization.Legacy.Job)
    (records : List Authorization.Legacy.Record)
    (replies : ∀ r ∈ records, ∃ verdict,
      VM.Runs (Authorization.Legacy.program r.input) r.events verdict) :
    LegacyReplies jobs records := by
  induction jobs generalizing records with
  | nil => trivial
  | cons j js ih =>
    cases records with
    | nil => trivial
    | cons r rs =>
      simp only [LegacyReplies]
      split
      · trivial
      · rename_i good
        have same : r.input = j := by
          have := not_or.mp good
          exact Decidable.not_not.mp this.1
        obtain ⟨verdict, run⟩ := replies r List.mem_cons_self
        rw [same] at run
        exact ⟨verdict, run, fun _ => ih rs
          (fun x mem => replies x (List.mem_cons_of_mem _ mem))⟩

theorem pqReplies_of_records (s : Authorization.PQ.Session)
    (jobs : List Authorization.PQ.Job) (records : List Authorization.PQ.Record)
    (replies : ∀ r ∈ records, ∀ opened,
      Authorization.PQ.VM.parse r.input.script r.input.commitment = .ok opened →
      ∃ verdict, Authorization.PQ.VM.Runs (Authorization.PQ.program r.input opened) r.events verdict) :
    PQReplies s jobs records := by
  induction jobs generalizing records with
  | nil => trivial
  | cons j js ih =>
    cases records with
    | nil => trivial
    | cons r rs =>
      simp only [PQReplies]
      split
      · trivial
      · constructor
        · intro entry
          obtain ⟨opened, parsed, body, headers⟩ := entry
          obtain ⟨verdict, run⟩ := replies r List.mem_cons_self opened parsed
          have replay := (Authorization.PQ.VM.replay_iff ..).mpr run
          refine ⟨verdict, ?_⟩
          simp [Authorization.PQ.replay, parsed, body, replay]
          exact headers
        · intro n _
          exact ih rs (fun x mem => replies x (List.mem_cons_of_mem _ mem))

theorem oldReplies_of_records (hash : Interpretation) (jobs : List Acceptance.OldScript.Job)
    (records : List Acceptance.OldScript.Record)
    (replies : ∀ j ∈ jobs, ∀ r ∈ records,
      r.occurrence = j.occurrence → r.input = j.input →
      ∃ verdict, VM.Runs (Acceptance.OldScript.program j) r.events verdict) :
    OldReplies hash jobs records := by
  induction jobs generalizing records with
  | nil => trivial
  | cons j js ih =>
    cases records with
    | nil => trivial
    | cons r rs =>
      simp only [OldReplies]
      split
      · trivial
      · rename_i same
        have ids := not_or.mp same
        obtain ⟨verdict, run⟩ := replies j List.mem_cons_self r List.mem_cons_self
          (Decidable.not_not.mp ids.1) (Decidable.not_not.mp ids.2)
        exact ⟨verdict, run, fun _ _ => ih rs
          (fun x mem y member => replies x (List.mem_cons_of_mem _ mem) y (List.mem_cons_of_mem _ member))⟩

theorem wellFormed_of_associated (p : Policy.Prepared) (build : Authorization.PQ.Build)
    (a : Policy.Answers) (old : Acceptance.OldScript.Transcript)
    (source : Associated p a old) : WellFormed p build a old :=
  ⟨fun _ => legacyReplies_of_records _ _ source.1,
    fun _ => pqReplies_of_records _ _ _ source.2.1,
    fun _ => oldReplies_of_records _ _ _ source.2.2⟩

/-- One actual checker invocation. Each enabled scan is traversed exactly
once and later scans are selected by the maintained preceding results. -/
def Run (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers)
    (old : Acceptance.OldScript.Transcript) (w : Collector.Cost) : Prop :=
  ∃ l q o,
    (if legacyGate p a then LegacyScan (Authorization.Legacy.jobs p.proposal) a.legacy.records
      (Authorization.Legacy.scan (Authorization.Legacy.jobs p.proposal) a.legacy.records) l else l = Collector.zero) ∧
    (if pqGate p build a then PQScan (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records
      (Authorization.PQ.scan (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records) q else q = Collector.zero) ∧
    (if oldGate p build a old then
      OldScan Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) old.records
        (Acceptance.OldScript.scan Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) old.records) o
      else o = Collector.zero) ∧
    w = Collector.add l (Collector.add q o)

theorem bound (prim : VM.Primitives) (p : Policy.Prepared) (build : Authorization.PQ.Build)
    (a : Policy.Answers) (old : Acceptance.OldScript.Transcript)
    (replies : WellFormed p build a old) :
    ∃ w, Run p build a old w ∧ Collector.Below w (Collector.allowance p) := by
  obtain ⟨legacy, pq, historical⟩ := replies
  have l : ∃ c, (if legacyGate p a then LegacyScan (Authorization.Legacy.jobs p.proposal) a.legacy.records
      (Authorization.Legacy.scan (Authorization.Legacy.jobs p.proposal) a.legacy.records) c else c = Collector.zero) ∧
      Collector.Below c (Collector.total Collector.legacyLimit (Authorization.Legacy.jobs p.proposal)) := by
    cases gate : legacyGate p a with
    | false => exact ⟨Collector.zero, by simp, fun _ => Nat.zero_le _⟩
    | true =>
      obtain ⟨c, walk, bound⟩ := legacyScan_exists prim _ _ (legacy gate)
      exact ⟨c, by simpa [gate] using walk, bound⟩
  have q : ∃ c, (if pqGate p build a then PQScan (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records
      (Authorization.PQ.scan (session p build) (Authorization.PQ.jobs p.proposal) a.pq.records) c else c = Collector.zero) ∧
      Collector.Below c (Collector.total Collector.pqLimit (Authorization.PQ.jobs p.proposal)) := by
    cases gate : pqGate p build a with
    | false => exact ⟨Collector.zero, by simp, fun _ => Nat.zero_le _⟩
    | true =>
      obtain ⟨c, walk, bound⟩ := pqScan_exists (session p build) _ _ (pq gate)
      exact ⟨c, by simpa [gate] using walk, bound⟩
  have o : ∃ c, (if oldGate p build a old then
      OldScan Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) old.records
        (Acceptance.OldScript.scan Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) old.records) c
      else c = Collector.zero) ∧
      Collector.Below c (Collector.total Collector.oldLimit (Collector.oldJobs p)) := by
    cases gate : oldGate p build a old with
    | false => exact ⟨Collector.zero, by simp, fun _ => Nat.zero_le _⟩
    | true =>
      obtain ⟨c, walk, bound⟩ := oldScan_exists Zcash.Primitives.Blake2b256.Model.hash prim
        (prim.hash .sha256 ByteArray.empty) _ _ (historical gate)
      exact ⟨c, by simpa [gate] using walk, bound⟩
  obtain ⟨l, wl, bl⟩ := l
  obtain ⟨q, wq, bq⟩ := q
  obtain ⟨o, wo, bo⟩ := o
  exact ⟨_, ⟨l, q, o, wl, wq, wo, rfl⟩, Collector.plus bl (Collector.plus bq bo)⟩

/-- The scan-based result projection is exactly the maintained checker result. -/
theorem Run.erases {p build a old w} (_run : Run p build a old w) :
    result p build a old = Acceptance.Transparent.check p build a old :=
  result_eq p build a old

theorem bound_associated (prim : VM.Primitives) (p : Policy.Prepared)
    (build : Authorization.PQ.Build) (a : Policy.Answers) (old : Acceptance.OldScript.Transcript)
    (source : Associated p a old) :
    ∃ w, Run p build a old w ∧ Collector.Below w (Collector.allowance p) :=
  bound prim p build a old (wellFormed_of_associated p build a old source)

end Zcash.Experimental.NU8.Resources.ReplayWork
