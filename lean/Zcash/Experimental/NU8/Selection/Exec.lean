module

public import Zcash.Experimental.NU8.Selection.Path

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Status Limits AttemptFor Notice choose)

structure Tip where
  rank : Nat
  path : Path

/-- Main's append-only reception journal holds the common observation root
and policy. Its historical tip table is never used to score a mixed branch. -/
structure Book where
  journal : Zcash.Chain.Historical.Selection.Book
  current : Controller
  tips : List Tip

def start (past : Branch.Controller) (session : Nat) (limits : Limits) : Book :=
  let root : Path := ⟨⟨past.active,[]⟩,[]⟩
  ⟨Zcash.Chain.Historical.Selection.start past limits,⟨root,past.generation,session⟩,[⟨0,root⟩]⟩

def configure (s : Book) (limits : Limits) : Book :=
  {s with journal := Zcash.Chain.Historical.Selection.configure s.journal limits}

def register (s : Book) (n : Notice) : Book × Nat :=
  let (next,r) := Zcash.Chain.Historical.Selection.register s.journal n
  ({s with journal := next},r)

/-- A notice is not authorization. Only an observed parent ordinal can be
named, even when that parent has not yet been checked. -/
def receive (s : Book) (n : Notice) : Except Status (Book × Nat) :=
  if n.parent > s.journal.notices.length then .error .unknownParent
  else if n.source.raw.isEmpty || n.source.raw.size > 2100000 || n.source.receivedAt ≥ 2^64 then .error .unsupported
  else .ok (register s n)

def findTip (s : Book) (rank : Nat) := s.tips.find? fun t => t.rank == rank

structure Owner where
  session : Nat
  generation : Nat
  revision : Nat
  deriving DecidableEq

def owner (s : Book) : Owner := ⟨s.current.session,s.current.generation,s.journal.revision⟩

def checkedAt (s : Book) (key : Owner) (x : Request) : Except Status Tip := do
  unless key = owner s do throw .stale
  if (findTip s x.rank).isSome then throw .duplicate
  let some n := s.journal.notices.lookup x.rank | throw .unknownParent
  unless AttemptFor n x.block.source do throw .stale
  let some parent := findTip s n.parent | throw .pending
  return parent

def parentAt (s : Book) (t : Tip) : Controller := {s.current with active := t.path}

def attempted (s : Book) : Book :=
  {s with current := retire s.current, journal := {s.journal with revision := s.journal.revision + 1}}

/-- Whether accepted or not, a real check consumes its current owner. The
immutable journal is not overwritten by later clock evidence. -/
def completeM [Monad m] (v : Validators m) (s : Book) (key : Owner) (x : Request) :
    m (Book × Status) := do
  match checkedAt s key x with
  | .error e => return (s,e)
  | .ok parent =>
    match ← checkM v (parentAt s parent) x with
    | .error e => return (attempted s,classify e)
    | .ok ok => return ({attempted s with tips := ⟨x.rank,(install ok).active⟩ :: s.tips},.checked)

/-- Compare complete buffers from the common root in order. The zero erases
check clocks for main's shared-prefix function only; no such input is ever
validated or stored. The parent occurrence is the entire preceding sequence. -/
def originals (p : Path) : List Branch.Input :=
  p.frames.reverse.map fun f => ⟨f.request.block.source.raw,0⟩

def cut (a b : Path) := Zcash.Chain.Historical.Selection.shared (originals a) (originals b)

def ancestor (a b : Path) := a.image.height - (a.frames.length - cut a b)

def anchored (limits : Limits) (p : Path) : Status :=
  match limits.anchor with
  | .research => .checked
  | .missing => .missingAnchor
  | .settled h block =>
    let entry := match p.image.phase with
      | .historical s => s.prefix[h]?
      | .modern s => s.prefix[h]?
    if entry.map (·.blockHash.displayHex) = some block then .checked else .outsideAnchor

def assess (limits : Limits) (a b : Path) : Status :=
  let anchor := anchored limits b
  if anchor ≠ .checked then anchor
  else if limits.retainedFrom > ancestor a b then .pruned
  else if limits.maxUndo.any (fun n => decide (a.frames.length - cut a b > n)) then .horizon
  else .checked

def eligible (s : Book) := s.tips.filter fun t =>
  decide (assess s.journal.limits s.current.active t.path = .checked)

def score (t : Tip) := t.path.image.work

def winner (s : Book) := choose score Tip.rank (eligible s)

def nominate (s : Book) : Except Status Tip :=
  match winner s with
  | none => if s.journal.limits.anchor = .missing then .error .missingAnchor else .error .empty
  | some t => if assess s.journal.limits s.current.active s.current.active = .checked then .ok t
              else .error .activeExcluded

/-- Recompute both sequences, including the immutable root, and both phase
tags. A ticket is only a compare-and-swap key, never a source of inputs. -/
structure Ticket where
  owner : Owner
  limits : Limits
  profile : Zcash.Network.Historical.Profile
  root : List Branch.Input
  active : List (Nat × Branch.Input)
  selected : List (Nat × Branch.Input)
  phases : Bool × Bool
  rank : Nat
  common : Nat
  height : Nat
  deriving DecidableEq

def sequence (p : Path) := p.frames.reverse.map fun f => (f.request.rank,f.request.block.source)

def ticket (s : Book) (t : Tip) : Ticket :=
  let a := s.current.active
  ⟨owner s,s.journal.limits,a.image.profile,Zcash.Chain.Historical.Selection.originals s.journal.current.active,
   sequence a,sequence t.path,(a.image.recent.isEmpty,t.path.image.recent.isEmpty),t.rank,
   cut a t.path,ancestor a t.path⟩

def plan (s : Book) := (nominate s).map (ticket s)

def handles (a b : Path) := (a.frames.take (a.frames.length - cut a b)).map (·.request.rank)

def replacement (a b : Path) := (b.frames.reverse.drop (cut a b)).map Frame.request

/-- Operator capacity is outside eligibility and ticket ownership. Even a
zero-cost plan still has to pass publishM's freshness and image checks. -/
def defaultCapacity : Nat := 1024

def Ticket.required (t : Ticket) : Nat := t.selected.length - t.common

def Ticket.withinCapacity (t : Ticket) (limit : Nat) : Bool := decide (t.required ≤ limit)

theorem replacement_cost (s : Book) (t : Tip) :
    (ticket s t).required = (replacement s.current.active t.path).length := by
  simp [Ticket.required, ticket, sequence, replacement]

theorem within_capacity_iff (s : Book) (t : Tip) (limit : Nat) :
    (ticket s t).withinCapacity limit = true ↔
      (replacement s.current.active t.path).length ≤ limit := by
  simp [Ticket.withinCapacity, replacement_cost]

def Matches (a b : Path) : Prop :=
  sequence a = sequence b ∧ a.image.phase.ConsensusEq b.image.phase

instance (a b : Path) : Decidable (Matches a b) := by unfold Matches; infer_instance

structure Result where
  book : Book
  status : Status
  progress : Nat

def finish (s : Book) (t : Tip) (out : Outcome) : Result :=
  let refused := {s with current := {s.current with generation := out.published.generation}}
  match out.failure with
  | some e => ⟨refused,classify e,out.progress⟩
  | none => if Matches out.published.active t.path then
      ⟨{s with current := out.published},.published,out.progress⟩
    else ⟨refused,.mismatch,out.progress⟩

def publishM [Monad m] (v : Validators m) (s : Book) (key : Ticket) : m Result := do
  let .ok t := nominate s | return ⟨s,.stale,0⟩
  unless key = ticket s t do return ⟨s,.stale,0⟩
  let a := s.current.active
  return finish s t (← switchM v s.current (handles a t.path) (replacement a t.path))

/-- Explicit offline undo is not a failed speculative switch. Keep all
checked descendants, their first receipts, and the same preference rule. -/
def detach (s : Book) (r : Nat) : Except Status Book := do
  let some t := findTip s r | throw .unknownParent
  let a := s.current.active
  unless assess s.journal.limits a a = .checked do throw .activeExcluded
  let status := assess s.journal.limits a t.path
  unless status = .checked do throw status
  unless cut a t.path = t.path.frames.length do throw .wrongContext
  let .ok base := rewind s.current.session s.current.generation a (handles a t.path) | throw .pruned
  unless Matches base t.path do throw .mismatch
  return {s with current := {retire s.current with active := base}}

def audit (s : Book) (k : Nat) := (s, Seed.inspect s.current.active.image.past k)

end Zcash.Experimental.NU8.Selection
