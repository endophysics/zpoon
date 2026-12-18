module

public import Zcash.Experimental.NU8.Authorization.LegacyProofs

public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Pools.Transparent.Script

private theorem locate {α : Type} {xs : List (List α)} {n : Nat} {item}
    (found : xs.flatten[n]? = some item) :
    ∃ (j i : Nat) (group : List α), xs[j]? = some group ∧ group[i]? = some item ∧
      n = (xs.take j).flatten.length + i := by
  induction xs generalizing n with
  | nil => simp at found
  | cons head tail ih =>
    rw [List.flatten_cons] at found
    by_cases small : n < head.length
    · rw [List.getElem?_append_left small] at found
      exact ⟨0, n, head, rfl, found, by simp⟩
    rw [List.getElem?_append_right (by omega)] at found
    obtain ⟨j, i, group, row, atItem, pos⟩ := ih found
    refine ⟨j + 1, i, group, row, atItem, ?_⟩
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
    omega

/-- Invert a prepared job at its actual flattened position. The caller need
not provide an input, a successful authorization, or a separately resolved row. -/
theorem prepared_job {p q out n work} (submitted : (Authorization.submit p q).2 = .ok out)
    (found : (jobs out)[n]? = some work) :
    ∃ x r v roots s bundle input,
      Bound p q out work.occurrence x r v roots s ∧ v.transparent = some bundle ∧
      bundle.body.effects.inputs[work.context.inputIndex]? = some input ∧
      OriginalJob work.occurrence work.context.inputIndex x r s v bundle input work ∧
      n = offset out work.occurrence + work.context.inputIndex := by
  obtain ⟨j, i, group, row, atWork, pos⟩ := locate (xs := groups out) found
  obtain ⟨_, _, component⟩ := (Authorization.submit_iff ..).mp submitted
  obtain ⟨_, _, _, _, _, _, _, walk, signed, _⟩ := component
  have len := congrArg List.length walk.coverage.1
  simp [normalize] at len
  have lt := (List.getElem?_eq_some_iff.mp row).choose
  simp only [groups, List.length_map, List.length_zip, Nat.lt_min] at lt
  have index : j < q.transactions.length := by omega
  have original := List.getElem?_eq_getElem index
  obtain ⟨r, atRow, _⟩ := walk.coverage.2 _ _ (normalize_at original)
  cases body : r.frame.body with
  | old b =>
    have empty : group = [] := by
      obtain ⟨_, hs, _⟩ := signed.index atRow
      simp [groups, List.zip, List.getElem?_zipWith, atRow, hs, jobsFor, body] at row
      exact row
    simp [empty] at atWork
  | modern v roots =>
    obtain ⟨s, h⟩ := bound submitted original atRow body
    have g : group = jobsFor r (some s) := by
      simp [groups, List.zip, List.getElem?_zipWith, atRow, h.signed] at row
      exact row.symm
    rw [g] at atWork
    cases present : v.transparent with
    | none => simp [jobsFor, body, present] at atWork
    | some bundle =>
      have hi := (List.getElem?_eq_some_iff.mp atWork).choose
      rw [job_count h present] at hi
      have used := List.getElem?_eq_getElem hi
      obtain ⟨other, here, source⟩ := job_at h present used
      have same := Option.some.inj (here.symm.trans atWork)
      subst other
      have origin := source
      obtain ⟨_, _, _, _, _, _, _, _, _, _, exactJob⟩ := origin
      have occurrence : work.occurrence = j := by rw [exactJob]; rfl
      have localIndex : work.context.inputIndex = i := by rw [exactJob]; rfl
      rw [occurrence, localIndex]
      exact ⟨_, _, _, _, _, _, _, h, present, used, source, pos⟩

/-- A Script error identifies the original resolved input and the entire
checked prefix. `Bound` supplies the common signing/accounting row. The
execution facts alone assert no primitive truth or parent authenticity. -/
theorem rejected_input {p q t j i reason}
    (rejected : (check p q t).2 = .error (.script j i reason)) :
    ∃ out before failed remaining x r v roots s bundle input,
      (Authorization.submit p q).2 = .ok out ∧ t.scope = binding p q ∧
      t.records = before ++ [failed] ∧
      jobs out = before.map Record.input ++ failed.input :: remaining ∧
      before.length = offset out j + i ∧ (∀ r ∈ before, Execution r (.ok ())) ∧
      Bound p q out j x r v roots s ∧ v.transparent = some bundle ∧
      bundle.body.effects.inputs[i]? = some input ∧
      OriginalJob j i x r s v bundle input failed.input ∧ Execution failed (.error reason) := by
  obtain ⟨out, submitted, checked⟩ := (check_script_iff ..).mp rejected
  obtain ⟨scope, before, failed, remaining, rows, order, success, rfl, rfl, failure⟩ :=
    (finish_script_iff ..).mp checked
  have found : (jobs out)[before.length]? = some failed.input := by
    rw [order, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨x, r, v, roots, s, bundle, input, h, present, used, source, position⟩ :=
    prepared_job submitted found
  exact ⟨out, before, failed, remaining, x, r, v, roots, s, bundle, input, submitted,
    scope, rows, order, position, success, h, present, used, source, failure⟩

/-- Each verification in the terminal record selects the continuation that
leads to this very failure. Only individual events are assumed truthful. -/
theorem rejected_verification {p q t j i reason}
    (rejected : (check p q t).2 = .error (.script j i reason))
    {primitives} (truth : Truthful primitives t.records) :
    ∃ prior failed, t.records = prior ++ [failed] ∧
      ∀ before after trial digest b,
        failed.events = before ++ VM.Event.verify trial digest b :: after →
        digest = failed.input.message.val ∧ VM.VerifyOrigin (.verify trial digest b) ∧
        b = primitives.verify trial.candidate.key trial.der failed.input.message.val ∧
        ∃ k, Consumed (program failed.input) before (.verify trial k) ∧
          VM.Runs (k b) after (.error reason) := by
  obtain ⟨_, prior, failed, _, _, _, _, _, _, _, _, _, _, records,
    _, _, _, _, _, _, source, execution⟩ := rejected_input rejected
  refine ⟨prior, failed, records, ?_⟩
  intro before after trial digest b event
  exact source.verification execution (truth failed (by simp [records])) event

end Zcash.Experimental.NU8.Authorization.Legacy
