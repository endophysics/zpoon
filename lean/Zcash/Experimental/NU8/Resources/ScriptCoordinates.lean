module

public import Zcash.Experimental.NU8.Acceptance.Progress
public import Zcash.Experimental.NU8.Resources.Legacy
public import Zcash.Experimental.NU8.Resources.Wire
public import Zcash.Transaction.V7.Transparent.IndexProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.ScriptCoordinates

open Zcash.Experimental.NU8 Acceptance Authorization AuthorizationProgress
open Zcash.Pools.Transparent.Script Zcash.Encoding.Fields
open Zcash.Transaction.V7

/-- Even unsuccessful program runs have at most three bounded phases. An
oversized previous locking script is rejected *before* producing a site. -/
theorem event_count (run : VM.Evaluation ctx unlock lock events result) :
    events.length ≤ 1200000 := by
  have cap : Legacy.signingEventBudget * 10000 ≤ 400000 := by decide
  cases run with
  | unlockFailure u =>
    have first := Nat.le_trans (Legacy.program_length u).2 cap
    omega
  | lockFailure u l | outerFalse u l _ | ordinary u l _ _
  | pushOnlyFailure u l _ _ _ | savedEmpty u l _ _ _ =>
    have first := Nat.le_trans (Legacy.program_length u).2 cap
    have second := Nat.le_trans (Legacy.program_length l).2 cap
    simp only [List.length_append]
    omega
  | redeemFailure u l _ _ _ r | redeemFalse u l _ _ _ r _ | redeemSuccess u l _ _ _ r _ =>
    have first := Nat.le_trans (Legacy.program_length u).2 cap
    have second := Nat.le_trans (Legacy.program_length l).2 cap
    have third := Nat.le_trans (Legacy.program_length r).2 cap
    simp only [List.length_append]
    omega

theorem event_ordinal (run : VM.Evaluation ctx unlock lock events result)
    (site : events[i]? = some e) : i < 2 ^ 64 := by
  have lt := (List.getElem?_eq_some_iff.mp site).1
  have count := event_count run
  omega

private theorem paired {occ tx previous i wires coins outs jobs}
    (source : OldScript.Paired occ tx previous i wires coins outs jobs) {j : OldScript.Job}
    (member : j ∈ jobs) : j.occurrence = occ ∧ j.tx = tx ∧ j.input < i + wires.length := by
  induction source with
  | nil => simp at member
  | cons _ rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨rfl, rfl, by simp⟩
    · obtain ⟨ord, tx, input⟩ := ih later
      exact ⟨ord, tx, by simp only [List.length_cons]; omega⟩

private theorem old_input_count {tx : Zcash.Validation.Historical.ActionAuthorization.TxView}
    (wire : tx.Wire) : tx.supported.inputs.length ≤ maxCompactSize64 := by
  cases tx with
  | v5 v =>
    obtain ⟨_,_,_,_,_,_,body⟩ := wire
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    exact inputs.length_bound
  | v6 v =>
    obtain ⟨_,_,_,front,_,_,_⟩ := wire
    obtain ⟨_,_,_,_,_,body⟩ := front
    obtain ⟨_,_,_,_,_,_,_,_,_,inputs,_,_,_⟩ := body
    exact inputs.length_bound

/-- The selected frame occurrence and input ordinal come from independent
transparent wire and the nontruncating coin alignment. -/
theorem old_job {epoch rows jobs} (source : OldScript.RowsCoverage epoch rows jobs)
    {j : OldScript.Job} (member : j ∈ jobs) :
    (∃ r ∈ rows, j.occurrence = r.frame.request.ordinal) ∧ j.input < 2 ^ 64 := by
  induction source with
  | nil => simp at member
  | cons first tail ih =>
    rcases List.mem_append.mp member with hit | hit
    · cases first with
      | modern _ => simp at hit
      | coinbase _ _ _ _ _ => simp at hit
      | spends _ _ _ decode _ _ _ alignment =>
        obtain ⟨ord, same, index⟩ := paired alignment hit
        have count := old_input_count (OldScript.decode_wire decode)
        refine ⟨⟨_, List.mem_cons_self, ord⟩, ?_⟩
        change _ ≤ maxCompactSize64 at count
        unfold maxCompactSize64 at count
        omega
    · obtain ⟨⟨r, hr, ord⟩, input⟩ := ih hit
      exact ⟨⟨r, List.mem_cons_of_mem _ hr, ord⟩, input⟩

private theorem row_ordinal {m q x r answers} (f : PreparedSource m q x)
    (resources : AuthorizationProgress.Resources (x.view q) answers)
    (member : r ∈ (x.view q).proposal.rows) : r.frame.request.ordinal < 2 ^ 64 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  let rs := (x.view q).proposal.rows
  let ps := (x.view q).flight.transactions
  have hp : i < ps.length := by
    change i < (x.view q).flight.transactions.length
    rw [resources.rowCount]
    exact hi
  have hr : i < rs.length := hi
  have hz : i < ((ps.zip rs).zipIdx).length := by simp [hp, hr]
  have indexed := resources.rowSource ((ps.zip rs).zipIdx)[i] (List.getElem_mem hz)
  simp only [List.getElem_zipIdx, List.getElem_zip, Nat.zero_add] at indexed
  have count := Wire.block_transactions_bound f.framing.policy.wire
  have size := f.framing.policy.bytes
  have same := f.framing.policy.lengths
  change (x.view q).flight.transactions.length = _ at same
  have ordinal := indexed.ordinal
  change (x.view q).proposal.rows[i].frame.request.ordinal = i at ordinal
  have hp' : i < (x.view q).flight.transactions.length := hp
  omega

theorem old_planned {m q x jobs j answers} (f : PreparedSource m q x)
    (resources : AuthorizationProgress.Resources (x.view q) answers)
    (plan : OldScript.plan (x.view q) = .ok jobs) (member : j ∈ jobs) :
    j.occurrence < 2 ^ 64 ∧ j.input < 2 ^ 64 := by
  obtain ⟨⟨r, hit, same⟩, index⟩ := old_job (OldScript.planRows_sound plan) member
  exact ⟨same ▸ row_ordinal f resources hit, index⟩

private theorem resolved_original {m q x r} (f : PreparedSource m q x)
    (member : r ∈ (x.view q).proposal.rows) :
    Coins.Original (x.view q).request.parameters r.frame.request r.frame := by
  obtain ⟨_,_,_,_,_,_,_,walked,_,_⟩ := f.resolution.component
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  let row := (x.view q).proposal.rows[i]
  have atRow : (x.view q).proposal.rows[i]? = some row := List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  have atOccurrence := congrArg (fun xs => xs[i]?) walked.coverage.1
  change ((x.view q).proposal.rows.map _)[i]? =
    (Authorization.normalize (x.view q).request).transactions[i]? at atOccurrence
  rw [List.getElem?_map, atRow] at atOccurrence
  obtain ⟨other, atOther, _, original, _, _⟩ := walked.coverage.2 i row.frame.request atOccurrence.symm
  have eq : other = row := Option.some.inj (atOther.symm.trans atRow)
  subst other
  exact original

private theorem legacy_row {p r signed j}
    (member : j ∈ Authorization.Legacy.jobsFor r signed)
    (original : Coins.Original p r.frame.request r.frame) :
    j.occurrence = r.frame.request.ordinal ∧ j.context.inputIndex < 2 ^ 64 := by
  cases signed with
  | none => cases body : r.frame.body <;> simp [Authorization.Legacy.jobsFor, body] at member
  | some s =>
    cases body : r.frame.body with
    | old => simp [Authorization.Legacy.jobsFor, body] at member
    | modern view roots =>
      cases tv : view.transparent with
      | none => simp [Authorization.Legacy.jobsFor, body, tv] at member
      | some t =>
        obtain ⟨out, computed, same, _, _⟩ := original.modern body
        have transparent := computed.ready.original.transparent t (by simpa only [same] using tv)
        obtain ⟨_,_,_,_,inputs,_,_,_,_⟩ := transparent.2.1
        simp only [Authorization.Legacy.jobsFor, body, tv, List.mem_map] at member
        obtain ⟨⟨site, coin, digest⟩, paired, rfl⟩ := member
        have hit := (List.of_mem_zip paired).1
        obtain ⟨i, _, _, fromInput, _, rfl⟩ := (Transparent.sites_iff _ _ _).mp hit
        have idx := (List.getElem?_eq_some_iff.mp fromInput).1
        change i < t.body.effects.inputs.length at idx
        have bound := inputs.length_bound
        change _ ≤ maxCompactSize64 at bound
        unfold maxCompactSize64 at bound
        exact ⟨rfl, by simpa [Authorization.Legacy.job] using (show i < 2 ^ 64 by omega)⟩

/-- Modern legacy occurrences come from the same ordered resolved rows;
their input index is recovered from the original V7 effect/auth pair. -/
theorem legacy_planned {m q x j answers} (f : PreparedSource m q x)
    (resources : AuthorizationProgress.Resources (x.view q) answers)
    (member : j ∈ Authorization.Legacy.jobs (x.view q).proposal) :
    j.occurrence < 2 ^ 64 ∧ j.context.inputIndex < 2 ^ 64 := by
  simp only [Authorization.Legacy.jobs, Authorization.Legacy.groups, List.mem_flatten,
    List.mem_map] at member
  obtain ⟨_, ⟨⟨r,d⟩, pair, rfl⟩, demand⟩ := member
  have hit := (List.of_mem_zip pair).1
  obtain ⟨same, input⟩ := legacy_row demand (resolved_original f hit)
  exact ⟨same ▸ row_ordinal f resources hit, input⟩

end Zcash.Experimental.NU8.Resources.ScriptCoordinates
