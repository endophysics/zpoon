module

@[expose] public section

namespace Zcash.Validation.Historical.SourceFailureOrder

/-- A negative original occurrence reached after exactly the successful prefix.
Neither the suffix nor success of the disputed operation is a premise. -/
def Reached {α ε : Type} (positive : α → Prop) (negative : α → ε → Prop)
    (schedule : List α) (site : α) (cause : ε) : Prop :=
  ∃ before after, schedule = before ++ site :: after ∧
    (∀ x ∈ before, positive x) ∧ negative site cause

theorem mapM_error {α β ε : Type} {check : α → Except ε β} {positive : α → Prop}
    {negative : α → ε → Prop} {schedule site cause}
    (success : ∀ x, positive x → ∃ out, check x = .ok out)
    (failure : ∀ x e, negative x e → check x = .error e)
    (source : Reached positive negative schedule site cause) :
    schedule.mapM check = .error cause := by
  obtain ⟨before, after, rfl, earlier, bad⟩ := source
  induction before with
  | nil => simp [List.mapM_cons, failure site cause bad, bind, Except.bind]
  | cons x rest ih =>
    obtain ⟨out, ran⟩ := success x (earlier x List.mem_cons_self)
    have later := ih (fun y mem => earlier y (List.mem_cons_of_mem _ mem))
    simp [List.mapM_cons, ran, later, bind, Except.bind]

theorem of_mapM_error {α β ε : Type} {check : α → Except ε β} {positive : α → Prop}
    {negative : α → ε → Prop} {schedule cause}
    (success : ∀ x out, check x = .ok out → positive x)
    (failure : ∀ x, check x = .error cause → negative x cause)
    (ran : schedule.mapM check = .error cause) :
    ∃ site, Reached positive negative schedule site cause := by
  induction schedule with
  | nil => simp [List.mapM_nil, pure, Except.pure] at ran
  | cons x rest ih =>
    cases step : check x with
    | error e =>
      have eq : e = cause := by simpa [List.mapM_cons, step, bind, Except.bind] using ran
      subst e
      exact ⟨x, [], rest, rfl, by simp, failure x step⟩
    | ok out =>
      cases later : rest.mapM check with
      | ok outs => simp [List.mapM_cons, step, later, bind, Except.bind, pure, Except.pure] at ran
      | error e =>
        have eq : e = cause := by simpa [List.mapM_cons, step, later, bind, Except.bind] using ran
        subst e
        obtain ⟨site, before, after, split, earlier, bad⟩ := ih later
        exact ⟨site, x :: before, after, congrArg (x :: ·) split,
          fun y mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ success x out step) (earlier y), bad⟩

end Zcash.Validation.Historical.SourceFailureOrder
