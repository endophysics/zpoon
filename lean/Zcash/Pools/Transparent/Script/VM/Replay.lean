module

public import Zcash.Pools.Transparent.Script.VM.Meaning

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

inductive Mismatch where
  | missing | surplus | foreign | width
  deriving DecidableEq, Repr

/-- Structural recursion consumes exactly one event per suspension. The final
semantic outcome is *inside* the transport result, including on failure. -/
def replay (plan : Plan α) (events : List Event) : Except Mismatch (Except Failure α) :=
  match plan, events with
  | .done result, [] => .ok result
  | .done _, _ :: _ => .error .surplus
  | .attempt c next, .attempt d :: tail =>
      if c = d then replay next tail else .error .foreign
  | .hash s a input k, .hash site algorithm message output :: tail =>
      if s ≠ site ∨ a ≠ algorithm ∨ input ≠ message then .error .foreign
      else if output.size = a.width then replay (k output) tail else .error .width
  | .verify t k, .verify trial digest valid :: tail =>
      if t ≠ trial then .error .foreign
      else if digest.size = 32 then replay (k valid) tail else .error .width
  | _, [] => .error .missing
  | _, _ => .error .foreign

theorem replay_iff (plan : Plan α) (events : List Event) (result : Except Failure α) :
    replay plan events = .ok result ↔ Runs plan events result := by
  constructor
  · induction events generalizing plan with
    | nil => cases plan <;> simp [replay] <;> rintro rfl <;> constructor
    | cons event tail ih =>
      intro h
      cases plan <;> cases event <;> simp only [replay] at h <;> try contradiction
      · split at h <;> try contradiction
        subst_vars
        exact .attempt (ih _ h)
      · split at h <;> try contradiction
        rename_i eq
        simp [not_or] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        split at h <;> try contradiction
        exact .hash (by assumption) (ih _ h)
      · split at h <;> try contradiction
        rename_i eq
        simp at eq
        subst_vars
        split at h <;> try contradiction
        exact .verify (by assumption) (ih _ h)
  · intro run
    induction run with
    | done => rfl
    | attempt _ ih => simp [replay, ih]
    | hash width _ ih | verify width _ ih => simp [replay, width, ih]

/-- A deterministic interpretation of each demanded message suffices to
construct a complete, replayable path. No assumption of signature success. -/
theorem realize (p : Primitives) (digest : Trial → { b : ByteArray // b.size = 32 })
    (plan : Plan α) : ∃ events result, replay plan events = .ok result ∧
      (∀ e ∈ events, Meaning p e) ∧
      (∀ t d b, Event.verify t d b ∈ events → d = (digest t).val) := by
  simp only [replay_iff]
  induction plan with
  | done r => exact ⟨[], r, .done, by simp, by simp⟩
  | attempt c _ ih =>
    obtain ⟨es,r,h,m,t⟩ := ih
    exact ⟨_,r,.attempt (c := c) h, List.forall_mem_cons.mpr ⟨trivial, m⟩, by simpa using t⟩
  | hash s a input k ih =>
    obtain ⟨es,r,h,m,t⟩ := ih (p.hash a input).val
    exact ⟨.hash s a input _ :: es,r,.hash (p.hash a input).property h,
      List.forall_mem_cons.mpr ⟨rfl, m⟩, by simpa using t⟩
  | verify trial k ih =>
    obtain ⟨es,r,h,m,t⟩ := ih (p.verify trial.candidate.key trial.der (digest trial).val)
    refine ⟨.verify trial _ _ :: es,r,.verify (digest trial).property h, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨rfl, m⟩
    · intro u d b mem
      rcases List.mem_cons.mp mem with eq | later
      · cases eq; rfl
      · exact t _ _ _ later

end Zcash.Pools.Transparent.Script.VM
