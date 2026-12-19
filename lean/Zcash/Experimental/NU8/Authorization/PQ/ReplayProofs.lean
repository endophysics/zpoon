module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.PQ.Coverage
public import Zcash.Experimental.NU8.Authorization.PQ.VMProofs
public import Zcash.Experimental.NU8.Authorization.ScopeProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Network.Historical

/-- The association and evaluation certificate is independent of the meaning
of either foreign operation. In particular a genuine native positive on a
substituted message cannot witness this execution. -/
structure Execution (s : Session) (r : Record) : Prop where
  ran : ∃ opened n,
    VM.parse r.input.script r.input.commitment = .ok opened ∧
    r.body = some opened.body.data ∧
    (∀ c ∈ r.calls, c.header = header s r.input opened.body.data) ∧
    VM.Runs (program r.input opened) r.events (.ok n)

theorem replay_success (s r) : (∃ n, replay s r = some (.ok n)) ↔ Execution s r := by
  constructor
  · rintro ⟨n, ok⟩
    unfold replay at ok
    split at ok
    · split at ok <;> cases ok
    next opened parsed =>
      dsimp only at ok
      split at ok
      next checked => exact ⟨opened, n, parsed, checked.1, checked.2, (VM.replay_iff ..).mp ok⟩
      · contradiction
  · rintro ⟨opened, n, parsed, body, calls, path⟩
    refine ⟨n, ?_⟩
    simp only [replay, parsed]
    split
    · exact (VM.replay_iff ..).mpr path
    next bad => exact False.elim (bad ⟨body, calls⟩)

theorem scan_success (s js rs) : scan s js rs = .ok () ↔
    rs.map Record.input = js ∧ ∀ r ∈ rs, Execution s r := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [scan]
  | cons j js ih =>
    cases rs with
    | nil => simp [scan]
    | cons r rs =>
      simp only [scan, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
      by_cases eq : r.input = j
      · simp only [eq, ↓reduceIte, true_and, ← replay_success]
        cases hr : replay s r with
        | none => simp
        | some result =>
          cases result with
          | error e => cases rs <;> simp
          | ok n => simp [ih, ← replay_success]
      · simp [eq]

theorem scan_refusal (s js rs occ idx reason) :
    scan s js rs = .error (.script occ idx reason) ↔
    ∃ before failed remaining,
      rs = before ++ [failed] ∧ js = before.map Record.input ++ failed.input :: remaining ∧
      (∀ r ∈ before, Execution s r) ∧ failed.input.occurrence = occ ∧ failed.input.index = idx ∧
      replay s failed = some (.error reason) := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [scan]
  | cons j js ih =>
    cases rs with
    | nil => simp [scan]
    | cons r rs =>
      constructor
      · intro h
        simp only [scan] at h
        split at h
        next eq =>
          cases hr : replay s r with
          | none => simp [hr] at h
          | some result =>
            cases result with
            | error e =>
              cases rs with
              | nil =>
                simp [hr] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨[], r, js, rfl, by simp [eq], by simp, by rw [eq], by rw [eq], hr⟩
              | cons x xs => simp [hr] at h
            | ok n =>
              simp only [hr] at h
              obtain ⟨before, failed, remaining, rows, order, success, ho, hi, failure⟩ := (ih rs).mp h
              refine ⟨r :: before, failed, remaining, by simp [rows], by simp [eq, order], ?_, ho, hi, failure⟩
              exact List.forall_mem_cons.mpr ⟨(replay_success ..).mp ⟨n,hr⟩, success⟩
        · cases h
      · rintro ⟨before, failed, remaining, rows, order, success, ho, hi, failure⟩
        cases before with
        | nil =>
          simp only [List.nil_append, List.map_nil] at rows order
          cases rows
          obtain ⟨rfl,rfl⟩ := List.cons.inj order
          simp [scan, failure, ho, hi]
        | cons a before =>
          simp only [List.cons_append, List.map_cons, List.cons.injEq] at rows order
          obtain ⟨rfl, rows⟩ := rows
          obtain ⟨eq, order⟩ := order
          obtain ⟨head, tail⟩ := List.forall_mem_cons.mp success
          obtain ⟨n,run⟩ := (replay_success ..).mpr head
          have next := (ih _).mpr ⟨before, failed, remaining, rows, order, tail, ho, hi, failure⟩
          simp [scan, ← eq, run, next]

structure Authorized (p : Profile) (q : Coins.Request) (b : Build) (t : Transcript) (c : Coverage) : Prop where
  submitted : (Authorization.submit p q).2 = .ok c.proposal
  domain : supported c.proposal = true
  session : t.session = ⟨Legacy.binding p q, b⟩
  records : c.records = t.records
  order : c.records.map Record.input = jobs c.proposal
  execution : ∀ r ∈ c.records, Execution t.session r

theorem check_iff (p q b t c) : (check p q b t).2 = .ok c ↔ Authorized p q b t c := by
  change (match (Authorization.submit p q).2 with
    | .error e => Except.error (Error.source e)
    | .ok out => finish ⟨Legacy.binding p q, b⟩ out t) = .ok c ↔ _
  constructor
  · intro ok
    cases h : (Authorization.submit p q).2 with
    | error => simp [h] at ok
    | ok out =>
      simp only [h, finish] at ok
      split at ok <;> try contradiction
      rename_i domain
      split at ok <;> try contradiction
      rename_i same
      rw [← same] at ok
      cases hs : scan t.session (jobs out) t.records with
      | error => simp [hs] at ok
      | ok u =>
        cases u
        simp only [hs] at ok
        cases ok
        obtain ⟨order, success⟩ := (scan_success ..).mp hs
        exact ⟨h, domain, same, rfl, order, success⟩
  · intro h
    have success := (scan_success t.session (jobs c.proposal) t.records).mpr
      ⟨by simpa [← h.records] using h.order, by simpa [← h.records] using h.execution⟩
    simp only [h.submitted, finish, h.domain, ← h.session, ite_true, success]
    cases c
    simp only [Except.ok.injEq, Coverage.mk.injEq, true_and]
    exact h.records.symm

theorem check_refusal (p q b t occ idx reason) :
    (check p q b t).2 = .error (.script occ idx reason) ↔
    ∃ out, (Authorization.submit p q).2 = .ok out ∧ supported out = true ∧
      t.session = ⟨Legacy.binding p q, b⟩ ∧
      ∃ before failed remaining,
        t.records = before ++ [failed] ∧ jobs out = before.map Record.input ++ failed.input :: remaining ∧
        (∀ r ∈ before, Execution t.session r) ∧ failed.input.occurrence = occ ∧ failed.input.index = idx ∧
        replay t.session failed = some (.error reason) := by
  unfold check
  cases h : (Authorization.submit p q).2 with
  | error => simp
  | ok out =>
    simp only [Except.ok.injEq, finish, ← scan_refusal]
    split
    next domain =>
      split
      next same =>
        rw [← same]
        cases hs : scan t.session (jobs out) t.records <;> simp [domain, hs]
      next mismatch => simp [mismatch]
    next domain => simp [domain]

theorem retained (p q b t) : (check p q b t).1 = q.parent := rfl

end Zcash.Experimental.NU8.Authorization.PQ
