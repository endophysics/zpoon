module

public import Zcash.Experimental.NU8.Acceptance.OldScript
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.OldScript

open Zcash.Experimental.NU8 Zcash.Validation.Historical
open Zcash.Pools.Transparent.Script

attribute [local simp] bind Except.bind pure Except.pure throw Except.mapError

theorem Job.signing_wire (j : Job) (wire : j.tx.Wire) : j.signing.Wire := by
  cases j with
  | mk _ tx => cases tx <;> exact wire

@[simp] theorem Job.signing_bytes (j : Job) : j.signing.bytes = j.tx.bytes := by
  cases j with
  | mk _ tx => cases tx <;> rfl

/-- V5 and V6 already have the complete digest after the BLAKE schedule.
No external double-SHA answer is necessary or allowed in this lane. -/
theorem Job.signing_complete (j : Job) {hash prim events} (wire : j.tx.Wire)
    (legal : ∀ t d b, VM.Event.verify t d b ∈ events →
      ScriptDigest.DigestSpec hash prim j.signing j.previous j.input t d) :
    ScriptDigest.check hash j.signing j.previous j.input events [] = .ok () := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have later := ih fun _ _ _ mem => legal _ _ _ (List.mem_cons_of_mem _ mem)
    cases event with
    | attempt _ | hash _ _ _ _ => exact later
    | verify t d b =>
      obtain ⟨demand, built, same⟩ :=
        (ScriptDigest.message_iff (j.signing_wire wire)).mpr (legal t d b List.mem_cons_self)
      cases demand with
      | ready digest =>
        subst d
        simp [ScriptDigest.check, built, ScriptDigest.consume, ScriptDigest.Demand.value, later]
      | sha256d bytes =>
        have suffix := (legal t d b List.mem_cons_self).1
        cases choice : j.tx with
        | v5 view =>
          cases tree : Zcash.Transaction.SignatureDigest.V5.tree view (ScriptDigest.context j.previous j.input t) <;>
            simp [Job.signing, choice, ScriptDigest.message, ScriptDigest.plan, suffix,
              Except.map, Except.mapError, Functor.map, tree] at built
        | v6 view =>
          cases tree : Zcash.Transaction.SignatureDigest.V6.tree view (ScriptDigest.context j.previous j.input t) <;>
            simp [Job.signing, choice, ScriptDigest.message, ScriptDigest.plan, suffix,
              Except.map, Except.mapError, Functor.map, tree] at built

theorem v5Wire {c v} (h : Zcash.Transaction.V5.decodeExact c = .ok v) :
    (Zcash.Validation.Historical.ActionAuthorization.TxView.v5 v).Wire := by
  have wire := (Zcash.Transaction.V5.decodeExact_view_iff c v).mp h
  simpa [Zcash.Validation.Historical.ActionAuthorization.TxView.Wire, wire.cursor_eq, wire.next_eq] using wire

theorem v6Wire {c v} (h : Zcash.Transaction.V6.decodeExact c = .ok v) :
    (Zcash.Validation.Historical.ActionAuthorization.TxView.v6 v).Wire := by
  have wire := (Zcash.Transaction.V6.decodeExact_view_iff c v).mp h
  simpa [Zcash.Validation.Historical.ActionAuthorization.TxView.Wire, wire.cursor_eq, wire.next_eq] using wire

theorem decode_wire {r d} (decoded : decode r = .ok (some d)) : d.tx.Wire := by
  cases frame : r.frame.body with
  | modern view roots => simp [decode, frame] at decoded
  | old body =>
    cases body with
    | v5 body =>
      cases h : Zcash.Transaction.V5.decodeExact r.frame.request.source with
      | error e => simp [decode, frame, h] at decoded
      | ok v =>
        simp [decode, frame, h] at decoded
        subst d
        exact v5Wire h
    | v6 body =>
      cases h : Zcash.Transaction.V6.decodeExact r.frame.request.source with
      | error e => simp [decode, frame, h] at decoded
      | ok v =>
        simp [decode, frame, h] at decoded
        subst d
        exact v6Wire h

theorem Paired.wire {occurrence tx previous i wires coins outs jobs}
    (paired : Paired occurrence tx previous i wires coins outs jobs) (wire : tx.Wire) :
    ∀ j ∈ jobs, j.tx.Wire := by
  induction paired with
  | nil => simp
  | cons _ _ ih =>
    intro j member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact wire
    · exact ih j member

theorem RowsCoverage.wire {epoch rows jobs} (coverage : RowsCoverage epoch rows jobs) :
    ∀ j ∈ jobs, j.tx.Wire := by
  induction coverage with
  | nil => simp
  | cons first tail ih =>
    intro j member
    simp only [List.mem_append] at member
    rcases member with member | member
    · cases first with
      | modern _ => simp at member
      | coinbase _ _ _ _ _ => simp at member
      | spends d previous jobs decoded branch cb projected paired =>
        exact paired.wire (decode_wire decoded) j member
    · exact ih j member

theorem Paired.lengths {occurrence tx previous i wires coins outs jobs}
    (paired : Paired occurrence tx previous i wires coins outs jobs) :
    jobs.length = wires.length ∧ wires.length = coins.length ∧
      coins.length = outs.length := by
  induction paired with
  | nil => simp
  | cons _ _ ih => simp_all

/-- Only the V7 frame constructor can be omitted from this old-format
consumer. Its execution remains the separate V7 consumer's responsibility. -/
theorem decode_none_modern {r : Coins.Resolved} (decoded : decode r = .ok none) :
    ∃ view roots, r.frame.body = .modern view roots := by
  cases frame : r.frame.body with
  | modern view roots => exact ⟨view, roots, rfl⟩
  | old body =>
    cases body with
    | v5 body =>
      simp only [decode, frame] at decoded
      split at decoded <;> simp at decoded
    | v6 body =>
      simp only [decode, frame] at decoded
      split at decoded <;> simp at decoded

theorem pair_sound (occurrence : Nat) (tx : Zcash.Validation.Historical.ActionAuthorization.TxView)
    (previous : List Zcash.Validation.Historical.Output)
    (i : Nat) (wires : List Zcash.Transaction.Transparent.Wire.InputView)
    (coins : List Coins.Coin) (outputs : List Zcash.Validation.Historical.Output)
    (jobs : List Job)
    (ok : pair occurrence tx previous i wires coins outputs = .ok jobs) :
    Paired occurrence tx previous i wires coins outputs jobs := by
  induction wires generalizing i coins outputs jobs with
  | nil =>
    cases coins <;> cases outputs <;> simp [pair] at ok
    subst jobs
    exact .nil
  | cons wire wires ih =>
    cases coins with
    | nil => cases outputs <;> simp [pair] at ok
    | cons coin coins =>
      cases outputs with
      | nil => simp [pair] at ok
      | cons output outputs =>
        simp only [pair] at ok
        split at ok
        · contradiction
        · rename_i point
          have same : wire.previousOutput = coin.point := by simpa using point
          cases tail : pair occurrence tx previous (i + 1) wires coins outputs with
          | error e => simp [tail] at ok
          | ok later =>
            simp [tail] at ok
            subst jobs
            exact .cons same (ih _ _ _ _ tail)

theorem jobsFor_sound {epoch r jobs} (ok : jobsFor epoch r = .ok jobs) :
    RowCoverage epoch r jobs := by
  cases decoded : decode r with
  | error e => simp [jobsFor, decoded] at ok
  | ok choice =>
    cases choice with
    | none =>
      simp [jobsFor, decoded] at ok
      subst jobs
      exact .modern decoded
    | some d =>
      simp only [jobsFor, decoded, bind, Except.bind] at ok
      split at ok
      · contradiction
      · rename_i branch
        have branch : d.tx.branch = epoch := by simpa using branch
        cases cb : d.coinbase with
        | true =>
          simp only [cb, ↓reduceIte] at ok
          split at ok
          · contradiction
          · rename_i empty
            have empty : r.spent.isEmpty = true := by simpa using empty
            simp at ok
            subst jobs
            exact .coinbase d decoded branch cb empty
        | false =>
          simp only [cb] at ok
          cases projected : outputs r.frame.request.ordinal r.spent with
          | error e => simp [projected] at ok
          | ok previous =>
            have paired : pair r.frame.request.ordinal d.tx previous 0
                d.tx.supported.inputs r.spent previous = .ok jobs := by simpa [projected] using ok
            exact .spends d previous jobs decoded branch cb projected
              (pair_sound _ _ _ _ _ _ _ _ paired)

theorem planRows_sound {epoch rows jobs} (ok : planRows epoch rows = .ok jobs) :
    RowsCoverage epoch rows jobs := by
  induction rows generalizing jobs with
  | nil =>
    simp [planRows] at ok
    subst jobs
    exact .nil
  | cons row rows ih =>
    cases first : jobsFor epoch row with
    | error e => simp [planRows, first] at ok
    | ok front =>
      cases rest : planRows epoch rows with
      | error e => simp [planRows, first, rest] at ok
      | ok back =>
        simp [planRows, first, rest] at ok
        subst jobs
        exact .cons (jobsFor_sound first) (ih rest)

private theorem scan_sound (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (jobs : List Job) (records : List Record)
    (truth : ∀ r ∈ records, ∀ e ∈ r.events, VM.Meaning prim e)
    (wire : ∀ j ∈ jobs, j.tx.Wire)
    (ok : scan hash jobs records = .ok ()) :
    Covered hash prim jobs records := by
  induction jobs generalizing records with
  | nil =>
    cases records with
    | nil => exact .nil
    | cons r rs => simp [scan] at ok
  | cons j js ih =>
    cases records with
    | nil => simp [scan] at ok
    | cons r rs =>
      simp only [scan] at ok
      split at ok
      · contradiction
      · rename_i associated
        have coords : r.occurrence = j.occurrence ∧ r.input = j.input := by simpa using associated
        cases replayed : VM.replay (program j) r.events with
        | error e => simp [replayed] at ok
        | ok verdict =>
          cases checked : ScriptDigest.check hash j.signing j.previous j.input r.events [] with
          | error e => simp [replayed, checked] at ok
          | ok valid =>
            cases valid
            cases verdict with
            | error e => simp [replayed, checked] at ok; split at ok <;> contradiction
            | ok success =>
              cases success
              have tail : scan hash js rs = .ok () := by simpa [replayed, checked] using ok
              apply Covered.cons
              · refine ⟨coords.1, coords.2, ?_, ?_, ?_⟩
                · simpa only [Job.signing_bytes] using (ScriptExecution.replay_exact j.signing j.input j.wire j.coin _ _).mp replayed
                · exact truth r (by simp)
                · intro trial digest result member
                  exact ScriptDigest.check_sound (j.signing_wire (wire j (by simp))) checked (by simp) member
              · apply ih rs
                · intro x member; exact truth x (by simp [member])
                · intro x member; exact wire x (by simp [member])
                · exact tail

/-- A reported Script failure is backed by the reached program, all of its
primitive meanings, and every digest it actually requested. -/
def FailedSource (hash : Zcash.Primitives.Blake2b256.Interpretation) (prim : VM.Primitives)
    (j : Job) (r : Record) (cause : VM.Failure) : Prop :=
  r.occurrence = j.occurrence ∧ r.input = j.input ∧
  VM.Evaluation (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
    (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey r.events (.error cause) ∧
  (∀ e ∈ r.events, VM.Meaning prim e) ∧
  (∀ trial digest result, VM.Event.verify trial digest result ∈ r.events →
    Zcash.Validation.Historical.ScriptDigest.DigestSpec hash prim j.signing j.previous j.input trial digest)

theorem scan_failed (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (jobs : List Job) (records : List Record)
    (truth : ∀ r ∈ records, ∀ e ∈ r.events, VM.Meaning prim e)
    (wire : ∀ j ∈ jobs, j.tx.Wire)
    (occurrence input : Nat) (cause : VM.Failure)
    (failed : scan hash jobs records = .error (.script occurrence input cause)) :
    ∃ j ∈ jobs, ∃ r ∈ records, j.occurrence = occurrence ∧ j.input = input ∧
      FailedSource hash prim j r cause := by
  induction jobs generalizing records with
  | nil => cases records <;> simp [scan] at failed
  | cons j js ih =>
    cases records with
    | nil => simp [scan] at failed
    | cons r rs =>
      simp only [scan] at failed
      split at failed
      · change Except.error Error.association = Except.error (.script occurrence input cause) at failed
        cases failed
      · rename_i associated
        have coords : r.occurrence = j.occurrence ∧ r.input = j.input := by simpa using associated
        cases replayed : VM.replay (program j) r.events with
        | error e => simp [replayed] at failed
        | ok verdict =>
          cases checked : ScriptDigest.check hash j.signing j.previous j.input r.events [] with
          | error e => simp [replayed, checked] at failed
          | ok valid =>
            cases valid
            cases verdict with
            | error e =>
              simp only [replayed, checked, Except.mapError, bind, Except.bind] at failed
              split at failed
              · change Except.error (Error.script j.occurrence j.input e) =
                    Except.error (Error.script occurrence input cause) at failed
                cases failed
                refine ⟨j, by simp, r, by simp, rfl, rfl, coords.1, coords.2, ?_, truth r (by simp), ?_⟩
                · simpa only [Job.signing_bytes] using (ScriptExecution.replay_exact j.signing j.input j.wire j.coin _ _).mp replayed
                · intro trial digest result member
                  exact ScriptDigest.check_sound (j.signing_wire (wire j (by simp))) checked (by simp) member
              · change Except.error Error.association = Except.error (.script occurrence input cause) at failed
                cases failed
            | ok success =>
              cases success
              have tail : scan hash js rs = .error (.script occurrence input cause) := by
                simpa [replayed, checked] using failed
              obtain ⟨found, member, rec, recmem, ho, hi, source⟩ :=
                ih rs (fun x mem => truth x (by simp [mem]))
                  (fun x mem => wire x (by simp [mem])) tail
              exact ⟨found, by simp [member], rec, by simp [recmem], ho, hi, source⟩

/-- Successful replay covers every job, in order, and establishes the real VM
and historical per-trial digest relations under only primitive meanings.
Original wire fidelity is derived from the exact decoder. -/
theorem finish_sound (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (p : Policy.Prepared) (t : Transcript)
    (truth : Truthful prim t)
    (ok : finish hash p t = .ok ()) : Source hash prim p t := by
  simp only [finish] at ok
  split at ok
  · contradiction
  · rename_i scope
    have bound : t.scope = Authorization.Legacy.binding p.flight.context.profile p.request := by simpa using scope
    cases built : plan p with
    | error e => simp [built] at ok
    | ok jobs =>
      refine ⟨bound, jobs, planRows_sound built, ?_⟩
      apply scan_sound hash prim jobs t.records truth (planRows_sound built).wire
      simpa [built] using ok

theorem finish_failed (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (p : Policy.Prepared) (t : Transcript)
    (truth : Truthful prim t) (occurrence input : Nat) (cause : VM.Failure)
    (jobs : List Job) (built : plan p = .ok jobs)
    (failed : finish hash p t = .error (.script occurrence input cause)) :
    ∃ j ∈ jobs, ∃ r ∈ t.records,
      j.occurrence = occurrence ∧ j.input = input ∧ FailedSource hash prim j r cause := by
  simp only [finish] at failed
  split at failed
  · change Except.error Error.association = Except.error (.script occurrence input cause) at failed
    cases failed
  · exact scan_failed hash prim jobs t.records truth (planRows_sound built).wire
      occurrence input cause (by simpa [built] using failed)

/-- Exact row and input coverage, paired with the checked execution of every
record. The row list is the proposal's own list, not a second caller input. -/
theorem finish_coverage (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (prim : VM.Primitives) (p : Policy.Prepared) (t : Transcript)
    (truth : Truthful prim t) (ok : finish hash p t = .ok ()) :
    ∃ jobs, RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
      Covered hash prim jobs t.records := by
  obtain ⟨_, jobs, rows, checked⟩ := finish_sound hash prim p t truth ok
  exact ⟨jobs, rows, checked⟩

end Zcash.Experimental.NU8.Acceptance.OldScript
