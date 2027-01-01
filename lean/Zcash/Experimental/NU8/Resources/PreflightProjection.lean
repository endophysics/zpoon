module

public import Zcash.Experimental.NU8.Resources.PreflightSchedule

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PreflightProjection

/-- The projectable transaction list before either admission inspection or
    limits checking. No final policy or sigop success is required. -/
def projected (d : Policy.Deployment) (q : Block.Input) : Option (Policy.Context × List Policy.Tx) := do
  if !PreflightSchedule.entered d q then none else
  let view ← (Block.Wire.decodeExactWithBudget q.countBudget q.cursor).toOption
  let c ← (Policy.select d q.cursor view.header).toOption
  let items ← (view.transactions.zipIdx.mapM (Policy.prepareTransaction q.budget)).toOption
  let xs ← (items.zipIdx.mapM Policy.projectTransaction).toOption
  some (c, xs)

/-- The scripts are scanned only after the inspection and limits guards. -/
def sigopsInput (d : Policy.Deployment) (q : Block.Input) : Option (List Policy.Tx) := do
  let (c, xs) ← projected d q
  let _ ← (Policy.inspectAll (Policy.inspectTransaction c) xs.zipIdx).toOption
  let _ ← (Policy.checkLimits xs).toOption
  some xs

def admissionSpent (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match projected d q with
  | none => 0
  | some (c, xs) => SourceWalk.prefixWeight (Policy.inspectTransaction c)
      SourceWalk.admissionInputBytes xs.zipIdx

def admissionBudget (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match projected d q with
  | none => 0
  | some (_, xs) => (xs.zipIdx.map SourceWalk.admissionInputBytes).sum

/-- The selected prefix is exactly the existing SourceWalk admission stage,
    including an inspection which rejects its transaction. -/
theorem admission_stage {d : Policy.Deployment} {q : Block.Input}
    {c : Policy.Context} {xs : List Policy.Tx}
    (h : projected d q = some (c, xs)) :
    admissionSpent d q = (SourceWalk.admissionStage c xs.zipIdx).work.admissionBytes := by
  simp [admissionSpent, h, SourceWalk.admissionStage]

theorem admission_bound (d : Policy.Deployment) (q : Block.Input) :
    admissionSpent d q ≤ admissionBudget d q := by
  unfold admissionSpent admissionBudget
  cases h : projected d q with
  | none => simp
  | some p =>
    obtain ⟨c, xs⟩ := p
    exact SourceWalk.prefixWeight_bound _ _ _

def unlockingSpent (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match sigopsInput d q with
  | none => 0
  | some xs => SourceWalk.unlockingBytes xs

def unlockingBudget (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match projected d q with
  | none => 0
  | some (_, xs) => SourceWalk.unlockingBytes xs

/-- At the sigop stage, this is the same unlocking projection metered by
    SourceWalk, including when the subsequent sigop limit rejects. -/
theorem unlocking_stage {d : Policy.Deployment} {q : Block.Input} {xs : List Policy.Tx}
    (h : sigopsInput d q = some xs) :
    unlockingSpent d q = (SourceWalk.sigopsStage xs).work.unlockingBytes := by
  simp [unlockingSpent, h, SourceWalk.sigopsStage]

def sigopsScripts (x : Policy.Tx) : List ByteArray :=
  Policy.unlocking x ++ (Policy.scripts x).outputs

def sigopsSteps (scripts : List ByteArray) : Nat :=
  (scripts.map fun s => (SourceWalk.sigopsFrom .legacy s s.size 0 0 0).2).sum

def sigopsBytes (scripts : List ByteArray) : Nat :=
  (scripts.map ByteArray.size).sum

def sigopEntries (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match sigopsInput d q with
  | none => 0
  | some xs => (xs.map (fun x => sigopsSteps (sigopsScripts x))).sum

def sigopBudget (d : Policy.Deployment) (q : Block.Input) : Nat :=
  match projected d q with
  | none => 0
  | some (_, xs) => (xs.map (fun x => sigopsBytes (sigopsScripts x))).sum

theorem sigopsSteps_bound (scripts : List ByteArray) :
    sigopsSteps scripts ≤ sigopsBytes scripts := by
  induction scripts with
  | nil => simp [sigopsSteps, sigopsBytes]
  | cons s scripts ih =>
    have h := (SourceWalk.sigops_refines .legacy s).2
    simp only [sigopsSteps, sigopsBytes, List.map_cons, List.sum_cons] at *
    omega

theorem allSteps_bound (xs : List Policy.Tx) :
    (xs.map (fun x => sigopsSteps (sigopsScripts x))).sum ≤
      (xs.map (fun x => sigopsBytes (sigopsScripts x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := sigopsSteps_bound (sigopsScripts x)
    omega

theorem sigopsInput_projected {d : Policy.Deployment} {q : Block.Input} {xs : List Policy.Tx}
    (h : sigopsInput d q = some xs) :
    ∃ c, projected d q = some (c, xs) := by
  unfold sigopsInput at h
  cases hp : projected d q with
  | none => simp [hp, bind, Option.bind] at h
  | some p =>
    obtain ⟨c, ys⟩ := p
    cases hi : Policy.inspectAll (Policy.inspectTransaction c) ys.zipIdx with
    | error e => simp [hp, hi, bind, Option.bind, Except.toOption] at h
    | ok u =>
      cases hl : Policy.checkLimits ys with
      | error e => simp [hp, hi, hl, bind, Option.bind, Except.toOption] at h
      | ok u =>
        have e : ys = xs := by simpa [hp, hi, hl, bind, Option.bind, Except.toOption] using h
        subst ys
        exact ⟨c, rfl⟩

theorem unlocking_bound (d : Policy.Deployment) (q : Block.Input) :
    unlockingSpent d q ≤ unlockingBudget d q := by
  unfold unlockingSpent unlockingBudget
  cases h : sigopsInput d q with
  | none => exact Nat.zero_le _
  | some xs =>
    obtain ⟨c, hp⟩ := sigopsInput_projected h
    simp [hp]

theorem sigop_bound (d : Policy.Deployment) (q : Block.Input) :
    sigopEntries d q ≤ sigopBudget d q := by
  unfold sigopEntries sigopBudget
  cases h : sigopsInput d q with
  | none => exact Nat.zero_le _
  | some xs =>
    obtain ⟨c, hp⟩ := sigopsInput_projected h
    simpa [hp] using allSteps_bound xs

end Zcash.Experimental.NU8.Resources.PreflightProjection
