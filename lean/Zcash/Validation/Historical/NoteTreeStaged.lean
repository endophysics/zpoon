import Zcash.Pools.Orchard.NoteTree.Exec
import Zcash.Validation.Historical.NoteTreeStagedSpec
import Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec

namespace Zcash.Validation.Historical.NoteTreeStaged

open Zcash.Types Zcash.Pools.Orchard.NoteTree
abbrev Program := Plan Node Site depth
/-- Operational envelope. Every retained original Action is 820 bytes. -/
def maxCommitments : Nat := MixedBlockCommitments.Staged.maxRawBytes / 820

def maxRounds : Nat := depth * (5 + maxCommitments)

def checkRequest (context : Context) (round : Nat) (call : CompressionCall) : Except Error Request :=
  if context.job < 2 ^ 64 ∧ round < 2 ^ 32 ∧ call.role.position < capacity depth then
    .ok ⟨context, round, call⟩
  else .error .requestLimit

def checkReply (request : Request) : List Reply → Except Error Node
  | [reply] => if reply.echo = request then .ok (reply.result.getD exceptional) else .error .association
  | _ => .error .cardinality

/-- Schedule only exact, bounded requests. A refusal never evaluates a
continuation, so there is no partially constructed state to install. -/
def runLoop [Monad m] (exchange : Request → m (Except Error (List Reply))) (context : Context) :
    Nat → Nat → Program α → m (Except Error α)
  | _, _, .done result => pure (.ok result)
  | 0, _, .call _ _ => pure (.error .roundLimit)
  | fuel + 1, round, .call call resume =>
    match checkRequest context round call with
    | .error error => pure (.error error)
    | .ok request => do
      match ← exchange request with
      | .error error => pure (.error error)
      | .ok replies =>
        match checkReply request replies with
        | .error error => pure (.error error)
        | .ok result => runLoop exchange context fuel (round + 1) (resume result)

def run [Monad m] (exchange : Request → m (Except Error (List Reply)))
    (context : Context) (program : Program α) : m (Except Error α) :=
  runLoop exchange context maxRounds 0 program

private theorem checkReply_sound {sinsemilla : Sinsemilla} {exchange : Request → Except Error (List Reply)}
    (truth : Truthful sinsemilla exchange) {request : Request} {replies : List Reply} {node : Node}
    (sent : exchange request = .ok replies) (received : checkReply request replies = .ok node) :
    combine sinsemilla request.call.level request.call.left request.call.right = node := by
  cases replies with
  | nil => simp [checkReply] at received
  | cons reply tail =>
    cases tail with
    | cons => simp [checkReply] at received
    | nil =>
      by_cases echo : reply.echo = request
      · have primitive := truth request [reply] sent reply (by simp) echo
        simpa [checkReply, echo, primitive, combine, compress] using received
      · simp [checkReply, echo] at received

theorem runLoop_sound {sinsemilla : Sinsemilla} {exchange : Request → Except Error (List Reply)}
    (truth : Truthful sinsemilla exchange) (context : Context) (fuel round : Nat) {program : Program α}
    (accepted : runLoop (m := Id) exchange context fuel round program = .ok result) :
    Plan.eval (combine sinsemilla) program = result := by
  have bindId {α β : Type} (value : α) (next : α → Id β) : value >>= next = next value := rfl
  have pureId {α : Type} (value : α) : (pure value : Id α) = value := rfl
  induction fuel generalizing program round with
  | zero =>
    cases program with
    | done => exact Except.ok.inj accepted
    | call => cases accepted
  | succ fuel ih =>
    cases program with
    | done => exact Except.ok.inj accepted
    | call call resume =>
      cases checked : checkRequest context round call with
      | error error => simp [runLoop, checked] at accepted
      | ok request =>
        have sentCall : request.call = call := by
          unfold checkRequest at checked
          split at checked
          · cases checked; rfl
          · cases checked
        cases sent : exchange request with
        | error error => simp [runLoop, checked, sent, bindId, pureId] at accepted
        | ok replies =>
          cases received : checkReply request replies with
          | error error =>
            simp [runLoop, checked, sent, received, bindId, pureId] at accepted
          | ok node =>
            have truthful := checkReply_sound truth sent received
            rw [sentCall] at truthful
            rw [Plan.eval, truthful]
            exact ih (round + 1) (by
              simpa [runLoop, checked, sent, received, bindId] using accepted)

theorem run_sound {sinsemilla : Sinsemilla} {exchange : Request → Except Error (List Reply)}
    (truth : Truthful sinsemilla exchange) (context : Context) {program : Program α}
    (accepted : run (m := Id) exchange context program = .ok result) :
    Plan.eval (combine sinsemilla) program = result :=
  runLoop_sound truth context maxRounds 0 accepted

/-- The ideal provider only answers the prescribed primitive. Bounds on
node positions and queue length are independent of provider success. -/
def idealExchange (sinsemilla : Sinsemilla) (request : Request) : Except Error (List Reply) :=
  .ok [⟨request, sinsemilla domain
    (sourceMessage (layer request.call.level) request.call.left request.call.right)⟩]

def PositionsBounded (sinsemilla : Sinsemilla) : Program α → Prop
  | .done _ => True
  | .call request resume => request.role.position < capacity depth ∧
      PositionsBounded sinsemilla (resume (combine sinsemilla request.level request.left request.right))

theorem runLoop_ideal (sinsemilla : Sinsemilla) (context : Context) (job : context.job < 2 ^ 64)
    (fuel round : Nat) (program : Program α)
    (positions : PositionsBounded sinsemilla program)
    (budget : Plan.cost (combine sinsemilla) program ≤ fuel) (rounds : round + fuel ≤ 2 ^ 32) :
    runLoop (m := Id) (idealExchange sinsemilla) context fuel round program =
      .ok (Plan.eval (combine sinsemilla) program) := by
  have bindId {α β : Type} (value : α) (next : α → Id β) : value >>= next = next value := rfl
  induction fuel generalizing round program with
  | zero =>
    cases program with
    | done => rfl
    | call => simp [Plan.cost] at budget
  | succ fuel ih =>
    cases program with
    | done => rfl
    | call call resume =>
      have word : round < 2 ^ 32 := by omega
      have geometry : call.role.position < capacity depth := positions.1
      have nextCost : Plan.cost (combine sinsemilla)
          (resume (combine sinsemilla call.level call.left call.right)) ≤ fuel := by
        simp only [Plan.cost] at budget
        omega
      have next := ih (round + 1) _ positions.2 nextCost (by omega)
      simp [runLoop, checkRequest, job, word, geometry, bindId, idealExchange, checkReply, Plan.eval]
      exact next

/-- Conditional completeness for the bounded runner with an ideal primitive.
This does not assume that a native process is live or delivers truthful replies. -/
theorem run_ideal (sinsemilla : Sinsemilla) (context : Context) (job : context.job < 2 ^ 64)
    (program : Program α) (positions : PositionsBounded sinsemilla program)
    (budget : Plan.cost (combine sinsemilla) program ≤ maxRounds) :
    run (m := Id) (idealExchange sinsemilla) context program = .ok (Plan.eval (combine sinsemilla) program) :=
  runLoop_ideal sinsemilla context job maxRounds 0 program positions budget (by decide)

end Zcash.Validation.Historical.NoteTreeStaged
