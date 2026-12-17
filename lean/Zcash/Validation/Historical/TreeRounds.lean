module

public import Zcash.Pools.Orchard.NoteTree.Exec

@[expose] public section

namespace Zcash.Validation.Historical.TreeRounds

open Zcash.Pools.Orchard.NoteTree (Plan Call)

/-- One spatially scoped request per round. A failure never evaluates the
continuation. Each pool supplies its own request and reply validation. -/
def run [Monad m] (limit : ε) (resolve : Nat → Call α ρ d → m (Except ε α)) :
    Nat → Nat → Plan α ρ d β → m (Except ε β)
  | _, _, .done result => pure (.ok result)
  | 0, _, .call _ _ => pure (.error limit)
  | fuel + 1, round, .call call resume => do
    match ← resolve round call with
    | .error e => pure (.error e)
    | .ok node => run limit resolve fuel (round + 1) (resume node)

theorem run_sound {merge : Fin d → α → α → α} {resolve : Nat → Call α ρ d → Except ε α}
    (sound : ∀ round call node, resolve round call = .ok node →
      merge call.level call.left call.right = node) {limit : ε} {fuel round : Nat}
    {program : Plan α ρ d β} {result : β}
    (accepted : run (m := Id) limit resolve fuel round program = .ok result) :
    Plan.eval merge program = result := by
  induction fuel generalizing program round with
  | zero =>
    cases program with
    | done => exact Except.ok.inj accepted
    | call => cases accepted
  | succ fuel ih =>
    cases program with
    | done => exact Except.ok.inj accepted
    | call call resume =>
      cases sent : resolve round call with
      | error e => simp [run, sent, bind, pure] at accepted
      | ok node =>
        rw [Plan.eval, sound round call node sent]
        exact ih (round := round + 1) (by simpa only [run, sent, bind] using accepted)

def Bounded (merge : Fin d → α → α → α) (valid : ρ → Prop) : Plan α ρ d β → Prop
  | .done _ => True
  | .call request resume => valid request.role ∧
      Bounded merge valid (resume (merge request.level request.left request.right))

theorem run_complete {merge : Fin d → α → α → α} {resolve : Nat → Call α ρ d → Except ε α}
    {limit : ε} {valid : ρ → Prop} {budget fuel round : Nat} {program : Plan α ρ d β}
    (total : ∀ i call, i < budget → valid call.role →
      resolve i call = .ok (merge call.level call.left call.right))
    (bounded : Bounded merge valid program) (cost : Plan.cost merge program ≤ fuel)
    (rounds : round + fuel ≤ budget) :
    run (m := Id) limit resolve fuel round program = .ok (Plan.eval merge program) := by
  induction fuel generalizing round program with
  | zero =>
    cases program with
    | done => rfl
    | call => simp [Plan.cost] at cost
  | succ fuel ih =>
    cases program with
    | done => rfl
    | call call resume =>
      have sent := total round call (by omega) bounded.1
      simp only [Plan.cost] at cost
      simp only [run, sent, bind, Plan.eval]
      exact ih bounded.2 (by omega) (by omega)

end Zcash.Validation.Historical.TreeRounds
