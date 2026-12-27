module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.NoteTreeStaged
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenProofs
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolPedersen

open Zcash.Validation.Historical ShieldedState
open Zcash.Pools.Orchard.NoteTree (Plan Call)
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- The observer can abort in IO but cannot choose a successful answer. -/
theorem sapling_returned {observe : Observer IO} {req r} (ran : Returned (sapling observe req) r) :
    r = ConcretePedersen.exchange req := by
  obtain ⟨_,_,ran⟩ := ran
  obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ran
  exact (EST.Out.ok.inj done).1.symm

private theorem action_returned {observe : ProtocolSinsemilla.ActionObserver IO} {req r}
    (ran : Returned (ProtocolSinsemilla.action observe req) r) : r = ConcreteSinsemilla.exchange req := by
  obtain ⟨_,_,ran⟩ := ran
  obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ran
  exact (EST.Out.ok.inj done).1.symm

private theorem runIO {merge : Fin d → α → α → α} {resolve : Nat → Call α ρ d → IO (Except ε α)}
    (real : ∀ round call node, Returned (resolve round call) (.ok node) → merge call.level call.left call.right = node)
    {limit : ε} {fuel round : Nat} {program : Plan α ρ d β} {result : β}
    (ran : Returned (TreeRounds.run limit resolve fuel round program) (.ok result)) :
    Plan.eval merge program = result := by
  induction fuel generalizing round program with
  | zero =>
    obtain ⟨_,_,ran⟩ := ran
    cases program with
    | done => exact Except.ok.inj (EST.Out.ok.inj ran).1
    | call => cases ran
  | succ fuel ih =>
    obtain ⟨s,t,ran⟩ := ran
    cases program with
    | done => exact Except.ok.inj (EST.Out.ok.inj ran).1
    | call call resume =>
      obtain ⟨reply,u,sent,next⟩ := returned_bind ran
      cases reply with
      | error => cases next
      | ok node =>
        rw [Plan.eval, real round call node ⟨s,u,sent⟩]
        exact ih (round := round+1) ⟨u,t,next⟩

private theorem saplingRun {observe : Observer IO} {context : SaplingTreeStaged.Context}
    {program : SaplingTreeStaged.Program α} {result : α}
    (ran : Returned (SaplingTreeStaged.run (sapling observe) context program) (.ok result)) :
    Plan.eval (Zcash.Pools.Sapling.NoteTree.combine tree) program = result := by
  refine runIO ?_ ran
  intro round call node step
  obtain ⟨s,t,step⟩ := step
  unfold SaplingTreeStaged.resolve at step
  cases check : SaplingTreeStaged.checkRequest context round call with
  | error e => simp only [check] at step; cases step
  | ok request =>
    simp only [check] at step
    obtain ⟨reply,u,sent,tail⟩ := returned_bind step
    have same := sapling_returned ⟨s,u,sent⟩
    have site : request.call = call := by
      unfold SaplingTreeStaged.checkRequest at check
      split at check <;> cases check
      rfl
    simpa [same,ConcretePedersen.exchange_eq,SaplingTreeStaged.idealExchange,
      Except.bind,SaplingTreeStaged.checkReply,site] using (EST.Out.ok.inj tail).1

/-- The optional native Action mode's residual contract is granular; it has
no authority over the validator's whole append, frontier or child. -/
def ActionTruth (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (send : ActionExchange IO) : Prop :=
  ∀ req replies node, Returned (send req) (.ok replies) →
    NoteTreeStaged.checkReply req replies = .ok node →
    Zcash.Pools.Orchard.NoteTree.combine sinsemilla req.call.level req.call.left req.call.right = node

theorem concreteAction (observe : ProtocolSinsemilla.ActionObserver IO) :
    ActionTruth Zcash.Primitives.Sinsemilla.tree (ProtocolSinsemilla.action observe) := by
  intro req replies node returned checked
  have same := action_returned returned
  rw [ConcreteSinsemilla.exchange_eq] at same
  cases same
  simpa [NoteTreeStaged.checkReply,Zcash.Pools.Orchard.NoteTree.combine,
    Zcash.Pools.Orchard.NoteTree.compress] using checked

private theorem actionRun {sinsemilla send context} {program : NoteTreeStaged.Program α} {result : α}
    (truth : ActionTruth sinsemilla send)
    (ran : Returned (NoteTreeStaged.run send context program) (.ok result)) :
    Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) program = result := by
  refine runIO ?_ ran
  intro round call node step
  obtain ⟨s,t,step⟩ := step
  unfold NoteTreeStaged.resolve at step
  cases check : NoteTreeStaged.checkRequest context round call with
  | error e => simp only [check] at step; cases step
  | ok request =>
    simp only [check] at step
    obtain ⟨reply,u,sent,tail⟩ := returned_bind step
    cases reply with
    | error => cases tail
    | ok replies =>
      have success : NoteTreeStaged.checkReply request replies = .ok node := (EST.Out.ok.inj tail).1
      have site : request.call = call := by
        unfold NoteTreeStaged.checkRequest at check
        split at check <;> cases check
        rfl
      rw [← site]
      exact truth request replies node ⟨s,u,sent⟩ success

/-- Successful effectful construction, including observer emissions, follows
both staged folds. Sapling correctness is internal; the Action premise can
likewise be discharged in the local Sinsemilla lane. -/
theorem trees_returned {observe : Observer IO} {sinsemilla send sc mc inputs result}
    (other : ActionTruth sinsemilla send)
    (ran : Returned (Trees.run (sapling observe) send sc mc inputs) (.ok result)) :
    Trees.construct tree sinsemilla inputs = .ok result := by
  obtain ⟨s,t,ran⟩ := ran
  obtain ⟨sr,u,first,tail⟩ := returned_bind ran
  cases sr with
  | error => cases tail
  | ok sr =>
    cases sr with
    | error => cases tail
    | ok sapling =>
      obtain ⟨ar,v,second,tail⟩ := returned_bind tail
      cases ar with
      | error => cases tail
      | ok ar =>
        cases ar with
        | error => cases tail
        | ok pair =>
          obtain ⟨orchard,ironwood⟩ := pair
          have sa := saplingRun (observe := observe) ⟨s,u,first⟩
          have ac := actionRun other ⟨u,v,second⟩
          have eq := Except.ok.inj (EST.Out.ok.inj tail).1
          simp only [Trees.construct,sa,ac,bind,Except.bind,pure,Except.pure,eq]

end Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
