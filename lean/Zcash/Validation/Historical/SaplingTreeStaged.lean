module

public import Zcash.Validation.Historical.TreeRounds
public import Zcash.Validation.Historical.SaplingTreeStagedSpec
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeStaged

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Plan capacity)

abbrev Program := Plan Node Site depth

/-- Even the split V5 output has a 756-byte physical prefix. This bound
is for scheduling, independent of the consensus limit of 2^32 leaves. -/
def maxCommitments : Nat := MixedBlockCommitments.Staged.maxRawBytes / 756
def maxRounds : Nat := depth * (3 + maxCommitments)

def checkRequest (context : Context) (round : Nat) (call : CompressionCall) : Except Error Request :=
  if context.job < 2 ^ 64 ∧ round < 2 ^ 32 ∧ call.role.position < capacity depth then
    .ok ⟨context, round, call⟩
  else .error .requestLimit

def checkReply (request : Request) : List Reply → Except Error Node
  | [reply] => if reply.echo = request then .ok reply.result else .error .association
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

theorem run_sound {pedersen : Pedersen} {exchange : Request → Except Error (List Reply)}
    (truth : Truthful pedersen exchange) (context : Context) {program : Program α}
    (accepted : run (m := Id) exchange context program = .ok result) :
    Plan.eval (combine pedersen) program = result := by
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
      match replies with
      | [r] =>
        by_cases same : r.echo = request
        · have value := truth request [r] reply r (by simp) same
          rw [site] at value
          simpa [checkReply, same, value, combine] using received
        · simp [checkReply, same] at received
      | [] | _ :: _ :: _ => cases received

def idealExchange (pedersen : Pedersen) (request : Request) : Except Error (List Reply) :=
  .ok [⟨request, combine pedersen request.call.level request.call.left request.call.right⟩]

abbrev PositionsBounded (pedersen : Pedersen) (program : Program α) : Prop :=
  TreeRounds.Bounded (combine pedersen) (fun site => site.position < capacity depth) program

theorem run_ideal (pedersen : Pedersen) (context : Context) (job : context.job < 2 ^ 64)
    (program : Program α) (positions : PositionsBounded pedersen program)
    (budget : Plan.cost (combine pedersen) program ≤ maxRounds) :
    run (m := Id) (idealExchange pedersen) context program = .ok (Plan.eval (combine pedersen) program) := by
  refine TreeRounds.run_complete (budget := 2 ^ 32) ?_ positions budget (by decide)
  intro i call word geometry
  simp [resolve, checkRequest, job, word, geometry, bind, pure, idealExchange, Except.bind, checkReply]

end Zcash.Validation.Historical.SaplingTreeStaged
