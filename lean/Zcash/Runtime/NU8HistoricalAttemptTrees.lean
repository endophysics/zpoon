module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.Historical.NoteTreeCapacity
public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.NU8ProtocolSinsemilla
public import Zcash.Runtime.NU8ProtocolPedersen

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Pools.Orchard.NoteTree (Plan Call)

/-- Availability for one historical ExceptT action at the actual entry world. -/
abbrev HistoricalAt (live : World → Prop) (s : World) (act : BranchProbe.Transport α) (a : α) : Prop :=
  At act.run s (fun r t => r = .ok a ∧ live t)

theorem HistoricalAt.pure (h : live s) (a : α) : HistoricalAt live s (pure a) a :=
  At.pure ⟨rfl,h⟩

theorem HistoricalAt.bind {act : BranchProbe.Transport α} {next : α → BranchProbe.Transport β}
    {a : α} {b : β} (first : HistoricalAt live s act a)
    (rest : ∀ t, act.run s = .ok (.ok a) t → live t → HistoricalAt live t (next a) b) :
    HistoricalAt live s (act >>= next) b := by
  obtain ⟨r,t,ran,rfl,ht⟩ := first
  obtain ⟨q,u,done,hq⟩ := rest t ran ht
  exact ⟨q,u,bind_run ran done,hq⟩

theorem HistoricalAt.map {act : BranchProbe.Transport α} (f : α → β) {a : α}
    (ran : HistoricalAt live s act a) : HistoricalAt live s (f <$> act) (f a) :=
  ran.bind (fun _ _ h => .pure h _)

def historicalLocalAction (memo : IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo)
    (trace : Option (IO.Ref (Array Lean.Json))) (req : NoteTreeStaged.Request) :
    BranchProbe.Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)) := do
  let reply ← liftM (m := BaseIO) (memo.modifyGet (·.exchange req))
  if let some trace := trace then liftM (NU8ProtocolSinsemilla.observe trace req reply)
  return reply

def historicalLocalSapling (trace : Option (IO.Ref (Array Lean.Json))) (req : SaplingTreeStaged.Request) :
    BranchProbe.Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)) :=
  Zcash.Experimental.NU8.Acceptance.ProtocolPedersen.sapling
    (fun q answer => if let some trace := trace then liftM (NU8ProtocolPedersen.observe trace q answer) else pure ()) req

/-- A native call is supplied as owner read and physical transport, not as a
successful result of the note-tree dispatcher. The alternate local route does
not require a native child. -/
def HistoricalActionTurn (live : World → Prop) (p : BranchProbe.Providers)
    (send : NoteTreeStaged.Request → BranchProbe.Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (meaning : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (w : World)
    (req : NoteTreeStaged.Request) (query : NoteTree.Wire.Query) : Prop :=
  (send req = liftM (p.note.exchange none req) ∧
    ∃ (value : NoteTree.Wire.Result), ∃ read reply node,
      p.note.OwnerAt query.job.val w read ∧ p.note.DeliveredAt query value read reply ∧
      NoteTree.parseResult (NoteTree.Wire.resultJson value) = .ok node ∧
      NoteTreeStaged.idealExchange meaning req = .ok [⟨req,node⟩] ∧ live reply) ∨
  (∃ memo trace, send req = historicalLocalAction memo trace req ∧
    HistoricalAt live w (historicalLocalAction memo trace req) (NoteTreeStaged.idealExchange meaning req))

def HistoricalSaplingTurn (live : World → Prop) (p : BranchProbe.Providers)
    (send : SaplingTreeStaged.Request → BranchProbe.Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (meaning : Zcash.Pools.Sapling.NoteTree.Pedersen) (w : World)
    (req : SaplingTreeStaged.Request) (query : NoteTree.Wire.Query) : Prop :=
  (send req = liftM (SaplingTree.exchange p.sapling none req) ∧
    ∃ (value : NoteTree.Wire.Result), ∃ read reply node,
      p.sapling.OwnerAt query.job.val w read ∧ p.sapling.DeliveredAt query value read reply ∧
      SaplingTree.parseResult (NoteTree.Wire.resultJson value) = .ok node ∧
      SaplingTreeStaged.idealExchange meaning req = .ok [⟨req,node⟩] ∧ live reply) ∨
  (∃ trace, send req = historicalLocalSapling trace req ∧
    HistoricalAt live w (historicalLocalSapling trace req) (SaplingTreeStaged.idealExchange meaning req))

private theorem lifted {act : IO α} {a : α} {s t : World} (ran : act s = .ok a t) (ht : live t) :
    HistoricalAt live s (liftM act) a := by
  exact ⟨.ok a,t,bind_run ran rfl,rfl,ht⟩

theorem HistoricalActionTurn.run {live p send meaning w context round call req}
    (checked : NoteTreeStaged.checkRequest context round call = .ok req)
    (service : ∀ query, NoteTree.requestWire req = .ok query → NoteTree.CanonicalSingletonFits query →
      HistoricalActionTurn live p send meaning w req query) :
    HistoricalAt live w (send req) (NoteTreeStaged.idealExchange meaning req) := by
  obtain ⟨query,encoded,fit⟩ := NoteTree.action_frame_capacity checked
  rcases service query encoded fit with ⟨channel,value,read,reply,node,owned,delivered,decoded,truth,hl⟩ |
    ⟨memo,trace,channel,ran⟩
  · rw [channel,truth]
    exact lifted (NoteTree.Backend.action_exchange_complete encoded owned delivered decoded
      (NoteTree.TraceAt.unrecorded query value reply)) hl
  · rw [channel]
    exact ran

theorem HistoricalSaplingTurn.run {live p send meaning w context round call req}
    (checked : SaplingTreeStaged.checkRequest context round call = .ok req)
    (service : ∀ query, SaplingTree.requestWire req = .ok query → NoteTree.CanonicalSingletonFits query →
      HistoricalSaplingTurn live p send meaning w req query) :
    HistoricalAt live w (send req) (SaplingTreeStaged.idealExchange meaning req) := by
  obtain ⟨query,encoded,fit⟩ := NoteTree.sapling_frame_capacity checked
  rcases service query encoded fit with ⟨channel,value,read,reply,node,owned,delivered,decoded,truth,hl⟩ |
    ⟨trace,channel,ran⟩
  · rw [channel,truth]
    exact lifted (NoteTree.Backend.sapling_exchange_complete encoded owned delivered decoded
      (NoteTree.TraceAt.unrecorded query value reply)) hl
  · rw [channel]
    exact ran

/-- Only reached rounds require a turn. In the recursive branch the premise
uses the exact prior output and post-world. Guards and continuations belong to
`TreeRounds.run`, not to the availability witness. -/
def HistoricalTreeRounds {α ρ β ε : Type} {d : Nat} (live : World → Prop)
    (resolve : Nat → Call α ρ d → BranchProbe.Transport (Except ε α))
    (model : Nat → Call α ρ d → Except ε α)
    (turn : World → Nat → Call α ρ d → Prop) : Nat → Nat → Plan α ρ d β → World → Prop
  | fuel + 1, i, .call c next, s =>
    turn s i c ∧ ∀ node t, model i c = .ok node →
      (resolve i c).run s = .ok (.ok (.ok node)) t → live t →
      HistoricalTreeRounds live resolve model turn fuel (i + 1) (next node) t
  | _, _, _, _ => True

theorem HistoricalTreeRounds.run {α ρ β ε : Type} {d : Nat}
    {resolve : Nat → Call α ρ d → BranchProbe.Transport (Except ε α)}
    {model : Nat → Call α ρ d → Except ε α} {turn : World → Nat → Call α ρ d → Prop}
    (deliver : ∀ w i c, live w → turn w i c → HistoricalAt live w (resolve i c) (model i c))
    (limit : ε) {fuel round : Nat} {program : Plan α ρ d β}
    (schedule : HistoricalTreeRounds live resolve model turn fuel round program s) (hs : live s) :
    HistoricalAt live s (TreeRounds.run limit resolve fuel round program)
      (TreeRounds.run (m := Id) limit model fuel round program) := by
  induction fuel generalizing round program s with
  | zero => cases program <;> exact .pure hs _
  | succ fuel ih =>
    cases program with
    | done => exact .pure hs _
    | call c next =>
      obtain ⟨available,tail⟩ := schedule
      simp only [TreeRounds.run]
      have first := deliver s round c hs available
      refine first.bind (fun t reached ht => ?_)
      cases result : model round c with
      | error => exact .pure ht _
      | ok a => exact ih (tail a t result (by simpa only [result] using reached) ht) ht

def checkedTreeTurn {ε q r α : Type} [Monad m] (request : Except ε q)
    (send : q → m (Except ε (List r))) (check : q → List r → Except ε α) :
    m (Except ε α) :=
  match request with
  | .error e => pure (.error e)
  | .ok q => do return (← send q).bind (check q)

def HistoricalActionRounds (live : World → Prop) (p : BranchProbe.Providers)
    (calls : Zcash.Chain.Historical.Branch.Exchanges BranchProbe.Transport)
    (meaning : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (ctx : NoteTreeStaged.Context)
    (program : NoteTreeStaged.Program α) (s : World) : Prop :=
  HistoricalTreeRounds live
    (fun i c => checkedTreeTurn (NoteTreeStaged.checkRequest ctx i c) calls.note NoteTreeStaged.checkReply)
    (fun i c => checkedTreeTurn (m := Id) (NoteTreeStaged.checkRequest ctx i c)
      (NoteTreeStaged.idealExchange meaning) NoteTreeStaged.checkReply)
    (fun w i c => ∀ req, NoteTreeStaged.checkRequest ctx i c = .ok req →
      ∀ query, NoteTree.requestWire req = .ok query → NoteTree.CanonicalSingletonFits query →
        HistoricalActionTurn live p calls.note meaning w req query)
    NoteTreeStaged.maxRounds 0 program s

def HistoricalSaplingRounds (live : World → Prop) (p : BranchProbe.Providers)
    (calls : Zcash.Chain.Historical.Branch.Exchanges BranchProbe.Transport)
    (meaning : Zcash.Pools.Sapling.NoteTree.Pedersen) (ctx : SaplingTreeStaged.Context)
    (program : SaplingTreeStaged.Program α) (s : World) : Prop :=
  HistoricalTreeRounds live
    (fun i c => checkedTreeTurn (SaplingTreeStaged.checkRequest ctx i c) calls.sapling SaplingTreeStaged.checkReply)
    (fun i c => checkedTreeTurn (m := Id) (SaplingTreeStaged.checkRequest ctx i c)
      (SaplingTreeStaged.idealExchange meaning) SaplingTreeStaged.checkReply)
    (fun w i c => ∀ req, SaplingTreeStaged.checkRequest ctx i c = .ok req →
      ∀ query, SaplingTree.requestWire req = .ok query → NoteTree.CanonicalSingletonFits query →
        HistoricalSaplingTurn live p calls.sapling meaning w req query)
    SaplingTreeStaged.maxRounds 0 program s

theorem HistoricalActionRounds.run {live p calls meaning ctx program s}
    (turns : HistoricalActionRounds live p calls meaning ctx (α := α) program s) (hs : live s) :
    HistoricalAt live s (NoteTreeStaged.run calls.note ctx program)
      (NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange meaning) ctx program) := by
  have same {M : Type → Type} [Monad M] (send : NoteTreeStaged.Request → M _) :
      NoteTreeStaged.resolve send ctx = fun i c =>
        checkedTreeTurn (NoteTreeStaged.checkRequest ctx i c) send NoteTreeStaged.checkReply := by
    funext i c
    unfold NoteTreeStaged.resolve checkedTreeTurn
    cases NoteTreeStaged.checkRequest ctx i c <;> rfl
  unfold HistoricalActionRounds at turns
  simp only [NoteTreeStaged.run, same]
  refine HistoricalTreeRounds.run ?_ _ turns hs
  intro w i c hw available
  unfold checkedTreeTurn
  split
  · exact .pure hw _
  · rename_i req checked
    exact (HistoricalActionTurn.run checked (available req checked)).map (·.bind (NoteTreeStaged.checkReply req))

theorem HistoricalSaplingRounds.run {live p calls meaning ctx program s}
    (turns : HistoricalSaplingRounds live p calls meaning ctx (α := α) program s) (hs : live s) :
    HistoricalAt live s (SaplingTreeStaged.run calls.sapling ctx program)
      (SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange meaning) ctx program) := by
  have same {M : Type → Type} [Monad M] (send : SaplingTreeStaged.Request → M _) :
      SaplingTreeStaged.resolve send ctx = fun i c =>
        checkedTreeTurn (SaplingTreeStaged.checkRequest ctx i c) send SaplingTreeStaged.checkReply := by
    funext i c
    unfold SaplingTreeStaged.resolve checkedTreeTurn
    cases SaplingTreeStaged.checkRequest ctx i c <;> rfl
  unfold HistoricalSaplingRounds at turns
  simp only [SaplingTreeStaged.run, same]
  refine HistoricalTreeRounds.run ?_ _ turns hs
  intro w i c hw available
  unfold checkedTreeTurn
  split
  · exact .pure hw _
  · rename_i req checked
    exact (HistoricalSaplingTurn.run checked (available req checked)).map (·.bind (SaplingTreeStaged.checkReply req))

end Zcash.Runtime.NU8Capacity
