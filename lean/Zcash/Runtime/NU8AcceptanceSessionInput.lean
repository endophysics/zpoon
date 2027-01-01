module

public import Zcash.Runtime.NU8AcceptanceSessionSource
public import Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.NU8Acceptance
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity

/-- The measured source stream. EOF is implicit after the last physical frame;
    refusal to decode a frame does not end the stream. -/
inductive Frame where
  | line (text : String) (bytes : Nat)
  | malformed (reason : String) (bytes : Nat)
  | oversize (bytes : Nat)

def Frame.measured : Frame → Frames.Read
  | .line body bytes => .line body bytes
  | .malformed reason bytes => .malformed reason bytes
  | .oversize bytes => .oversize bytes

def Frame.decoded : Frame → Except String (Option Command) × Nat
  | .line body bytes => ((decode body).map some,bytes)
  | .malformed reason bytes => (.error reason,bytes)
  | .oversize bytes => (.error "frame exceeds operational limit",bytes)

def nextMeasured : List Frame → Frames.Read
  | [] => .eof
  | head :: _ => head.measured

def nextDecoded : List Frame → Except String (Option Command) × Nat
  | [] => (.ok none,0)
  | head :: _ => head.decoded

abbrev Position := List Frame → World → Prop

/-- A file/sink contract can expose its next measured physical frame without
    predicting a command, candidate result, or installed controller. -/
abbrev ReaderService (reader : Frames.Reader) (live : Position) :=
  ∀ remaining s, live remaining s → At reader.readMeasured s
    (fun frame t => frame = nextMeasured remaining ∧ live remaining.tail t)

abbrev LookAhead := Option (Command × Nat)
abbrev CommandInput := Except Failure Operation × Nat × LookAhead

private theorem readCommand_of {reader : Frames.Reader} {remaining s t}
    (read : reader.readMeasured s = .ok (nextMeasured remaining) t) :
    readCommand reader s = .ok (nextDecoded remaining) t := by
  unfold readCommand
  apply bind_run read
  cases remaining with
  | nil => rfl
  | cons frame _ => cases frame <;> rfl

private theorem read_available {reader live remaining s}
    (read : ReaderService reader live) (initial : live remaining s) :
    At (readCommand reader) s (fun result t => result = nextDecoded remaining ∧ live remaining.tail t) := by
  obtain ⟨_,t,h,rfl,active⟩ := read remaining s initial
  exact ⟨_,t,readCommand_of h,rfl,active⟩

def buffered : LookAhead → Nat
  | none => 0
  | some _ => 1

def inputSize (remaining : List Frame) (look : LookAhead) : Nat := remaining.length + buffered look

/-- One complete logical transport invocation, possibly a staged switch. The
    carried command on interruption is not read again or charged to this frame. -/
private def Assembled (c : Retained.Controller) (prev : Assembly) :
    List Frame → CommandInput × List Frame
  | [] =>
    -- EOF is a terminal incomplete switch, so there is no lookahead.
    ((.error (prev.failure.getD (.operational "incomplete switch")),prev.frameBytes,none),[])
  | head :: rest =>
    match assemblyStep c prev head.decoded.1 head.decoded.2 with
    | .inl next => Assembled c next rest
    | .inr command => (command,rest)

private theorem Assembled.size {c prev remaining} :
    inputSize (Assembled c prev remaining).2 (Assembled c prev remaining).1.2.2 ≤ remaining.length := by
  induction remaining generalizing prev with
  | nil => rfl
  | cons head rest ih =>
    simp only [Assembled]
    split
    · exact (ih (prev := _)).trans (Nat.le_succ _)
    · rename_i result _
      cases result.2.2 <;> simp [inputSize, buffered]

private theorem assembly_eof {c prev} :
    assemblyStep c prev (.ok none) 0 =
      .inr (.error (prev.failure.getD (.operational "incomplete switch")),prev.frameBytes,none) := by
  simp [assemblyStep, Nat.max_eq_left]

private theorem bind_assoc_io (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem pure_bind_io (a : α) (f : α → IO β) : (pure a >>= f : IO β) = f a := rfl

private theorem assembly_available {reader live c prev remaining s}
    (read : ReaderService reader live) (initial : live remaining s) :
    At (assemble reader c prev) s (fun result t =>
      result = (Assembled c prev remaining).1 ∧ live (Assembled c prev remaining).2 t) := by
  letI : Nonempty (Option CommandInput × Assembly) := ⟨none,{}⟩
  induction remaining generalizing prev s with
  | nil =>
    obtain ⟨_,t,got,rfl,active⟩ := read_available read initial
    refine ⟨_,t,?_,rfl,active⟩
    unfold assemble
    simp only [ForIn.forIn]
    rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
    simp only [bind_assoc_io,pure_bind_io]
    exact bind_run got (by simp [nextDecoded, assembly_eof, Assembled]; rfl)
  | cons head frames ih =>
    obtain ⟨_,t,got,rfl,active⟩ := read_available read initial
    change readCommand reader s = .ok head.decoded t at got
    cases decision : assemblyStep c prev head.decoded.1 head.decoded.2 with
    | inl next =>
      obtain ⟨_,u,more,rfl,done⟩ := ih (prev := next) active
      refine ⟨_,u,?_,rfl,?_⟩
      · unfold assemble at more ⊢
        simp only [ForIn.forIn, Lean.Loop.forIn] at more ⊢
        conv_lhs => rw [repeatM.Internal.eq_of_monadTail, repeatM.body]
        simp only [bind_assoc_io,pure_bind_io]
        apply bind_run got
        simpa only [decision, Assembled, bind_assoc_io, pure_bind_io] using more
      · simpa only [Assembled,decision] using done
    | inr command =>
      refine ⟨command,t,?_,?_,?_⟩
      · unfold assemble
        simp only [ForIn.forIn]
        rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
        simp only [bind_assoc_io,pure_bind_io]
        exact bind_run got (by simp only [decision, pure_bind_io]; rfl)
      · simp only [Assembled,decision]
      · simpa only [Assembled,decision,List.tail_cons] using active

private def assemblyInitial (c : Retained.Controller) (x : Command) (bytes : Nat) : Assembly :=
  {frameBytes := bytes, failure := if x.matches c then none else some (.stale "session/generation")}

@[no_expose] def routeInput (reader : Frames.Reader) (c : Retained.Controller)
    (read : Except String (Option Command)) (bytes : Nat) : IO (Option CommandInput) := do
  match read with
  | .ok none => return none
  | .error why => return some (.error (.operational why),bytes,none)
  | .ok (some x) =>
    if let .part .begin := x.op then
      return some (← assemble reader c (assemblyInitial c x bytes))
    else return some (if x.matches c then .ok x.op else .error (.stale "session/generation"),bytes,none)

@[no_expose] def readInput (reader : Frames.Reader) (c : Retained.Controller) (look : LookAhead) :
    IO (Option CommandInput) := do
  let (read, bytes) ← match look with
    | none => readCommand reader
    | some (x,width) => pure (.ok (some x),width)
  routeInput reader c read bytes

@[no_expose] def resolvedInput (c : Retained.Controller) (read : Except String (Option Command))
    (bytes : Nat) (remaining : List Frame) : Option CommandInput × List Frame :=
  match read with
  | .ok none => (none,remaining)
  | .error why => (some (.error (.operational why),bytes,none),remaining)
  | .ok (some x) =>
    if let .part .begin := x.op then
      let a := Assembled c (assemblyInitial c x bytes) remaining
      (some a.1,a.2)
    else (some (if x.matches c then .ok x.op else .error (.stale "session/generation"),bytes,none),remaining)

@[no_expose] def nextInput (c : Retained.Controller) (remaining : List Frame) (look : LookAhead) :
    Option CommandInput × List Frame :=
  match look with
  | none => resolvedInput c (nextDecoded remaining).1 (nextDecoded remaining).2 remaining.tail
  | some (x,width) => resolvedInput c (.ok (some x)) width remaining

theorem nextInput.onEmpty (c : Retained.Controller) : nextInput c [] none = (none,[]) := by
  simp only [nextInput,nextDecoded,resolvedInput,List.tail_nil]

private theorem route_available {reader live c read bytes remaining s}
    (source : ReaderService reader live) (initial : live remaining s) :
    At (routeInput reader c read bytes) s (fun result t =>
      result = (resolvedInput c read bytes remaining).1 ∧ live (resolvedInput c read bytes remaining).2 t) := by
  cases read with
  | error why => exact At.pure ⟨rfl,initial⟩
  | ok x =>
    cases x with
    | none => exact At.pure ⟨rfl,initial⟩
    | some x =>
      simp only [routeInput,resolvedInput]
      cases h : x.op
      case part part =>
        cases part
        case begin =>
          exact (assembly_available source (prev := assemblyInitial c x bytes) initial).bind
            (fun _ _ ⟨rfl,ready⟩ => At.pure ⟨rfl,ready⟩)
        all_goals exact At.pure ⟨rfl,initial⟩
      all_goals exact At.pure ⟨rfl,initial⟩

/-- The selected command starts with the actual measured frame, unless
    an interrupted assembly already supplied the buffered command. In
    either case `routeInput` follows that head at its actual return world. -/
inductive InputHead (reader : Frames.Reader) (c : Retained.Controller)
    (remaining : List Frame) (s : World) :
    LookAhead → Option CommandInput → World → Prop where
  | measured {input : Option CommandInput} (head : reader.readMeasured s = .ok (nextMeasured remaining) u)
      (routed : routeInput reader c (nextDecoded remaining).1 (nextDecoded remaining).2 u = .ok input t) :
      InputHead reader c remaining s none input t
  | buffered {input : Option CommandInput} (routed : routeInput reader c (.ok (some x)) width s = .ok input t) :
      InputHead reader c remaining s (some (x,width)) input t

theorem readInput.reached {reader live c remaining look s}
    (source : ReaderService reader live) (initial : live remaining s) :
    At (readInput reader c look) s (fun result t =>
      result = (nextInput c remaining look).1 ∧ live (nextInput c remaining look).2 t ∧
        InputHead reader c remaining s look result t) := by
  cases look with
  | none =>
    obtain ⟨_,u,measured,rfl,active⟩ := source remaining s initial
    obtain ⟨r,t,routed,same,done⟩ :=
      route_available (c := c) (read := (nextDecoded remaining).1)
        (bytes := (nextDecoded remaining).2) source active
    exact ⟨r,t,bind_run (readCommand_of measured) routed,same,done,.measured measured routed⟩
  | some pair =>
    obtain ⟨command,width⟩ := pair
    obtain ⟨r,t,routed,same,done⟩ :=
      route_available (c := c) (read := .ok (some command)) (bytes := width) source initial
    exact ⟨r,t,routed,same,done,.buffered routed⟩

theorem readInput.available {reader live c remaining look s}
    (source : ReaderService reader live) (initial : live remaining s) :
    At (readInput reader c look) s (fun result t =>
      result = (nextInput c remaining look).1 ∧ live (nextInput c remaining look).2 t) :=
  (readInput.reached source initial).weaken fun _ _ h => ⟨h.1,h.2.1⟩

private theorem resolvedInput.size {c read bytes remaining input rest}
    (resolved : resolvedInput c read bytes remaining = (some input,rest)) :
    inputSize rest input.2.2 ≤ remaining.length := by
  cases read with
  | error why => cases resolved; simp [inputSize,buffered]
  | ok x =>
    cases x with
    | none => cases resolved
    | some x =>
      simp only [resolvedInput] at resolved
      split at resolved
      · cases resolved
        exact Assembled.size
      · cases resolved; simp [inputSize,buffered]

theorem nextInput.decreases {c remaining look input rest}
    (read : nextInput c remaining look = (some input,rest)) :
    inputSize rest input.2.2 < inputSize remaining look := by
  cases look with
  | none =>
    cases remaining with
    | nil => cases read
    | cons head rest =>
      exact Nat.lt_succ_of_le (resolvedInput.size read)
  | some pair =>
    obtain ⟨x,width⟩ := pair
    exact Nat.lt_succ_of_le (resolvedInput.size (read := .ok (some x)) (bytes := width) read)

private theorem nextDecoded.notEOF (f : Frame) : (f.decoded.1 = .ok none) = False := by
  cases f with
  | malformed | oversize => simp [Frame.decoded]
  | line body bytes =>
    unfold Frame.decoded
    cases h : decode body <;> simp [Except.map,h]

theorem nextInput.eof {c remaining look rest}
    (read : nextInput c remaining look = (none,rest)) : remaining = [] ∧ look = none ∧ rest = [] := by
  cases look with
  | none =>
    cases remaining with
    | nil => cases read; exact ⟨rfl,rfl,rfl⟩
    | cons head rest =>
      have notEOF := nextDecoded.notEOF head
      change resolvedInput c head.decoded.1 head.decoded.2 rest = (none,_) at read
      cases h : head.decoded.1 with
      | error => simp [resolvedInput,h] at read
      | ok x =>
        cases x with
        | none => simp_all
        | some x =>
          simp only [resolvedInput,h] at read
          split at read <;> cases read
  | some pair =>
    obtain ⟨x,width⟩ := pair
    simp only [nextInput,resolvedInput] at read
    split at read <;> cases read

/-- A malformed interior frame refuses its staged switch. The following
    observation is not eaten or counted as a switch part and is still present
    even when no physical frames remain after it. -/
theorem nextInput.interrupted {c frames owner firstWidth commandWidth observationWidth why}
    {openingFrame observation : Frame}
    (starts : openingFrame.decoded = (.ok (some owner),firstWidth))
    (kind : owner.op = .part .begin) (fresh : owner.matches c = true)
    (observes : observation.decoded = (.ok (some ⟨c.session,c.generation,.observe⟩),observationWidth)) :
    nextInput c (openingFrame :: .malformed why commandWidth :: observation :: frames) none =
      (some (.error (.operational why),max firstWidth commandWidth,some (⟨c.session,c.generation,.observe⟩,observationWidth)),frames) ∧
    nextInput c frames (some (⟨c.session,c.generation,.observe⟩,observationWidth)) =
      (some (.ok .observe,observationWidth,none),frames) := by
  constructor
  · have malformed : (Frame.malformed why commandWidth).decoded = (.error why,commandWidth) := rfl
    simp [nextInput,nextDecoded,starts,resolvedInput,kind,Assembled,malformed,observes,
      assemblyInitial,assemblyStep,Assembly.refuse,fresh]
  · simp [nextInput,resolvedInput,Command.matches]

end Zcash.Runtime.NU8AcceptanceSession
