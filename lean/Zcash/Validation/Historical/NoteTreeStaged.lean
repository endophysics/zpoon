module

public import Zcash.Validation.Historical.TreeRounds
public import Zcash.Validation.Historical.NoteTreeStagedSpec
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec

@[expose] public section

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

private def resolve [Monad m] (exchange : Request → m (Except Error (List Reply))) (context : Context)
    (round : Nat) (call : CompressionCall) : m (Except Error Node) := do
  match checkRequest context round call with
  | .error e => return .error e
  | .ok request => return (← exchange request).bind (checkReply request)

@[no_expose]
def run [Monad m] (exchange : Request → m (Except Error (List Reply)))
    (context : Context) (program : Program α) : m (Except Error α) :=
  TreeRounds.run .roundLimit (resolve exchange context) maxRounds 0 program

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

theorem run_sound {sinsemilla : Sinsemilla} {exchange : Request → Except Error (List Reply)}
    (truth : Truthful sinsemilla exchange) (context : Context) {program : Program α}
    (accepted : run (m := Id) exchange context program = .ok result) :
    Plan.eval (combine sinsemilla) program = result := by
  refine TreeRounds.run_sound ?_ accepted
  intro round call node sent
  cases check : checkRequest context round call with
  | error => simp [resolve, check, pure] at sent
  | ok request =>
    have site : request.call = call := by
      unfold checkRequest at check
      split at check <;> cases check <;> rfl
    cases reply : exchange request with
    | error => simp [resolve, check, reply, bind, pure, Except.bind] at sent
    | ok replies =>
      have received : checkReply request replies = .ok node := by
        simpa [resolve, check, reply, bind, pure, Except.bind] using sent
      have value := checkReply_sound truth reply received
      rwa [site] at value

/-- The ideal provider only answers the prescribed primitive. Bounds on
node positions and queue length are independent of provider success. -/
def idealExchange (sinsemilla : Sinsemilla) (request : Request) : Except Error (List Reply) :=
  .ok [⟨request, sinsemilla domain
    (sourceMessage (layer request.call.level) request.call.left request.call.right)⟩]

abbrev PositionsBounded (sinsemilla : Sinsemilla) (program : Program α) : Prop :=
  TreeRounds.Bounded (combine sinsemilla) (fun site => site.position < capacity depth) program

/-- Conditional completeness for the bounded runner with an ideal primitive.
This does not assume that a native process is live or delivers truthful replies. -/
theorem run_ideal (sinsemilla : Sinsemilla) (context : Context) (job : context.job < 2 ^ 64)
    (program : Program α) (positions : PositionsBounded sinsemilla program)
    (budget : Plan.cost (combine sinsemilla) program ≤ maxRounds) :
    run (m := Id) (idealExchange sinsemilla) context program = .ok (Plan.eval (combine sinsemilla) program) := by
  refine TreeRounds.run_complete (budget := 2 ^ 32) ?_ positions budget (by decide)
  intro i call word geometry
  simp [resolve, checkRequest, job, word, geometry, bind, pure, idealExchange, Except.bind, checkReply, combine, compress]

end Zcash.Validation.Historical.NoteTreeStaged
