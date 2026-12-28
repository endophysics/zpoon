module

public import Zcash.Experimental.NU8.Authorization.ScriptLocalPrimitives
public import Zcash.Experimental.NU8.Acceptance.OldScriptProofs
public import Zcash.Validation.Historical.ScriptHashDomain

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ScriptLocal

open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Pools.Transparent.Script hiding Mode
open Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView)

/-- The selected mixed candidate still uses V5/V6's per-trial digest.
In particular there is no predetermined V7 message in this relation. -/
def OldInput (prim : VM.Primitives) (job : OldScript.Job) (record : OldScript.Record)
    (result : Except VM.Failure Unit) : Prop :=
  record.occurrence = job.occurrence ∧ record.input = job.input ∧
  VM.Evaluation (ScriptExecution.context job.signing job.input job.wire)
    (job.wire.scriptSig.extract job.tx.bytes) job.coin.scriptPubKey record.events result ∧
  (∀ e ∈ record.events, VM.Meaning prim e) ∧
  ∀ trial digest b, VM.Event.verify trial digest b ∈ record.events →
    ScriptDigest.DigestSpec Model.hash prim job.signing job.previous job.input trial digest

theorem OldInput.verification {mode : Mode} {other job record result}
    (input : OldInput (mode.primitives other) job record result) (owned : mode ≠ .hashes)
    {n : Nat} {trial : VM.Trial} {digest : ByteArray} {b : Bool}
    (hit : record.events[n]? = some (.verify trial digest b)) :
    ScriptDigest.DigestSpec Model.hash (mode.primitives other) job.signing job.previous job.input trial digest ∧
    (b = true ↔ ScriptEcdsa.Valid trial.candidate.key trial.der digest) ∧
    (b = false ↔ ¬ ScriptEcdsa.Valid trial.candidate.key trial.der digest) := by
  have atEvent := List.mem_of_getElem? hit
  exact ⟨input.2.2.2.2 _ _ _ atEvent, mode.verification owned (input.2.2.2.1 _ atEvent)⟩

theorem OldInput.hash {mode : Mode} {other job record result}
    (input : OldInput (mode.primitives other) job record result) (owned : mode ≠ .ecdsa)
    {n : Nat} {site : VM.Site} {a : VM.Algorithm} {bytes output : ByteArray}
    (hit : record.events[n]? = some (.hash site a bytes output)) :
    output = ScriptHashes.model a bytes ∧ bytes.size ≤ 520 ∧
      Zcash.Primitives.ScriptHash.Sha1.StandardLength bytes.size :=
  ⟨mode.hash_bytes owned (input.2.2.2.1 _ (List.mem_of_getElem? hit)),
    ScriptHashDomain.evaluation input.2.2.1 hit⟩

private theorem covered_at {prim jobs records} (covered : OldScript.Covered Model.hash prim jobs records)
    {n : Nat} {job} (hit : jobs[n]? = some job) :
    ∃ record, records[n]? = some record ∧ OldInput prim job record (.ok ()) := by
  induction covered generalizing n with
  | nil => simp at hit
  | cons head _ ih =>
    cases n with
    | zero => simp at hit; subst job; exact ⟨_, rfl, head⟩
    | succ n => exact ih hit

private theorem rows_at {epoch rows jobs} (coverage : OldScript.RowsCoverage epoch rows jobs)
    {j : Nat} {row} (hit : rows[j]? = some row) :
    ∃ before here after, jobs = before ++ here ++ after ∧
      OldScript.RowsCoverage epoch (rows.take j) before ∧ OldScript.RowCoverage epoch row here := by
  induction coverage generalizing j with
  | nil => simp at hit
  | cons first tail ih =>
    cases j with
    | zero =>
      simp at hit; subst row
      exact ⟨[], _, _, rfl, .nil, first⟩
    | succ j =>
      obtain ⟨before, here, after, same, front, this⟩ := ih hit
      exact ⟨_ ++ before, here, after, by simp only [same, List.append_assoc], .cons first front, this⟩

private theorem pair_at {ordinal tx previous k wires coins outputs jobs}
    (paired : OldScript.Paired ordinal tx previous k wires coins outputs jobs)
    {i : Nat} {wire : InputView} (hit : wires[i]? = some wire) :
    ∃ coin output, coins[i]? = some coin ∧ outputs[i]? = some output ∧
      wire.previousOutput = coin.point ∧
      jobs[i]? = some ⟨ordinal, tx, previous, k + i, wire, output⟩ := by
  induction paired generalizing i with
  | nil => simp at hit
  | cons point _ ih =>
    cases i with
    | zero =>
      simp at hit; subst wire
      exact ⟨_, _, rfl, rfl, point, by simp⟩
    | succ i =>
      obtain ⟨coin, output, atCoin, atOutput, point, atJob⟩ := ih hit
      exact ⟨coin, output, atCoin, atOutput, point,
        by simpa only [List.getElem?_cons_succ, Nat.add_succ, Nat.succ_add, Nat.add_zero] using atJob⟩

private theorem payload_at {ordinal coins outputs} (projected : OldScript.outputs ordinal coins = .ok outputs)
    {i : Nat} {coin output} (atCoin : coins[i]? = some coin) (atOutput : outputs[i]? = some output) :
    ∃ o, coin.payload = .legacy o ∧ output = (⟨o.value, o.scriptPubKey⟩ : Output) := by
  induction coins generalizing outputs i with
  | nil => simp at atCoin
  | cons head tail ih =>
    cases h : head.payload with
    | pq o => simp [OldScript.outputs, h, bind, Except.bind] at projected
    | legacy o =>
      cases hs : OldScript.outputs ordinal tail with
      | error error => simp [OldScript.outputs, h, hs, bind, Except.bind, pure, Except.pure] at projected
      | ok rest =>
        simp [OldScript.outputs, h, hs, bind, Except.bind, pure, Except.pure] at projected
        subst outputs
        cases i with
        | zero =>
          simp at atCoin atOutput
          subst coin; subst output
          exact ⟨o, h, rfl⟩
        | succ i => exact ih hs atCoin atOutput

/-- All input records are recoverable at their real flattened offsets. The
old-format decoder, paired spent row and VM trace are not parallel inputs to
this theorem. The historical output is projected from the same typed coin. -/
theorem old_input_at {prim p t} (source : OldScript.Source Model.hash prim p t)
    {j i : Nat} {row : Coins.Resolved} {d : OldScript.Decoded} {wire : InputView}
    (atRow : p.proposal.rows[j]? = some row) (decoded : OldScript.decode row = .ok (some d))
    (ordinary : d.coinbase = false) (atInput : d.tx.supported.inputs[i]? = some wire) :
    ∃ before previous coin output record,
      OldScript.RowsCoverage p.request.parameters.epoch (p.proposal.rows.take j) before ∧
      OldScript.outputs row.frame.request.ordinal row.spent = .ok previous ∧
      row.spent[i]? = some coin ∧ previous[i]? = some output ∧ wire.previousOutput = coin.point ∧
      (∃ o, coin.payload = .legacy o ∧ output = (⟨o.value, o.scriptPubKey⟩ : Output)) ∧
      t.records[before.length + i]? = some record ∧
      OldInput prim ⟨row.frame.request.ordinal, d.tx, previous, i, wire, output⟩ record (.ok ()) := by
  obtain ⟨_, jobs, rows, covered⟩ := source
  obtain ⟨before, here, after, same, front, this⟩ := rows_at rows atRow
  cases this with
  | modern no => rw [no] at decoded; cases decoded
  | coinbase found hd _ cb _ =>
    rw [decoded] at hd; cases hd; rw [ordinary] at cb; cases cb
  | spends found previous here hd _ _ projected paired =>
    rw [decoded] at hd; cases hd
    obtain ⟨coin, output, atCoin, atOutput, point, work⟩ := pair_at paired atInput
    rw [Nat.zero_add] at work
    have read : jobs[before.length + i]? = some ⟨row.frame.request.ordinal, d.tx, previous, i, wire, output⟩ := by
      rw [same, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp work).1]
      exact work
    obtain ⟨record, atRecord, executed⟩ := covered_at covered read
    exact ⟨before, previous, coin, output, record, front, projected, atCoin, atOutput, point,
      payload_at projected atCoin atOutput, atRecord, executed⟩

private theorem scan_prefix {prim jobs records j i cause}
    (truth : ∀ r ∈ records, ∀ e ∈ r.events, VM.Meaning prim e)
    (wire : ∀ job ∈ jobs, job.tx.Wire)
    (failure : OldScript.scan Model.hash jobs records = .error (.script j i cause)) :
    ∃ priorJobs prior failed remaining last,
      jobs = priorJobs ++ failed :: remaining ∧ records = prior ++ [last] ∧
      OldScript.Covered Model.hash prim priorJobs prior ∧ failed.occurrence = j ∧ failed.input = i ∧
      OldInput prim failed last (.error cause) := by
  induction jobs generalizing records with
  | nil => cases records <;> simp [OldScript.scan] at failure
  | cons job jobs ih =>
    cases records with
    | nil => simp [OldScript.scan] at failure
    | cons row records =>
      simp only [OldScript.scan] at failure
      split at failure
      · change Except.error OldScript.Error.association = _ at failure
        cases failure
      · rename_i associated
        have coords : row.occurrence = job.occurrence ∧ row.input = job.input := by simpa using associated
        cases replayed : VM.replay (OldScript.program job) row.events with
        | error e => simp [replayed, bind, Except.bind, Except.mapError] at failure
        | ok verdict =>
          cases checked : ScriptDigest.check Model.hash job.signing job.previous job.input row.events [] with
          | error e => simp [replayed, checked, bind, Except.bind, Except.mapError] at failure
          | ok valid =>
            cases valid
            have evaluation := (ScriptExecution.replay_exact job.signing job.input job.wire
              job.coin _ _).mp replayed
            have meanings := truth row List.mem_cons_self
            have digests := fun trial digest b member =>
              ScriptDigest.check_sound (p := prim) (job.signing_wire (wire job List.mem_cons_self)) checked
                (by simp) (trial := trial) (digest := digest) (result := b) member
            cases verdict with
            | error e =>
              cases records with
              | nil =>
                simp [replayed,checked,bind,Except.bind,Except.mapError] at failure
                obtain ⟨rfl,rfl,rfl⟩ := failure
                exact ⟨[],[],job,jobs,row,rfl,rfl,.nil,rfl,rfl,coords.1,coords.2,
                  by simpa only [OldScript.Job.signing_bytes] using evaluation,meanings,digests⟩
              | cons first later =>
                simp [replayed,checked,bind,Except.bind,Except.mapError] at failure
                change Except.error OldScript.Error.association = _ at failure
                cases failure
            | ok valid =>
              cases valid
              have tail : OldScript.scan Model.hash jobs records = .error (.script j i cause) := by
                simpa [replayed,checked,bind,Except.bind,Except.mapError] using failure
              obtain ⟨priorJobs,prior,failed,remaining,last,hjobs,hrows,covered,occ,idx,source⟩ :=
                ih (fun r hr => truth r (List.mem_cons_of_mem _ hr))
                  (fun x hx => wire x (List.mem_cons_of_mem _ hx)) tail
              exact ⟨job :: priorJobs,row :: prior,failed,remaining,last,by simp [hjobs],by simp [hrows],
                .cons ⟨coords.1,coords.2,by simpa only [OldScript.Job.signing_bytes] using evaluation,
                  meanings,digests⟩ covered,occ,idx,source⟩

/-- A late V5/V6 Script error recovers the actual source-ordered successful
prefix and just one terminal record. A mismatched digest or association is
not an inhabitant of this conclusion. -/
theorem old_failed_prefix {prim p t j i cause jobs} (truth : OldScript.Truthful prim t)
    (built : OldScript.plan p = .ok jobs)
    (failure : OldScript.finish Model.hash p t = .error (.script j i cause)) :
    ∃ priorJobs prior failed remaining last,
      t.scope = Authorization.Legacy.binding p.flight.context.profile p.request ∧
      OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
      jobs = priorJobs ++ failed :: remaining ∧ t.records = prior ++ [last] ∧
      OldScript.Covered Model.hash prim priorJobs prior ∧ failed.occurrence = j ∧ failed.input = i ∧
      OldInput prim failed last (.error cause) := by
  simp only [OldScript.finish] at failure
  split at failure
  · change Except.error OldScript.Error.association = _ at failure
    cases failure
  · rename_i associated
    have same : t.scope = Authorization.Legacy.binding p.flight.context.profile p.request := by
      simpa using associated
    have rows := OldScript.planRows_sound built
    obtain ⟨priorJobs,prior,failed,remaining,last,hjobs,hrows,covered,occ,idx,source⟩ :=
      scan_prefix truth rows.wire (by simpa [built,bind,Except.bind] using failure)
    exact ⟨priorJobs,prior,failed,remaining,last,same,rows,hjobs,hrows,covered,occ,idx,source⟩

end Zcash.Experimental.NU8.Acceptance.ScriptLocal
