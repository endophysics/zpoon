module

public import Zcash.Chain.Historical.SelectionSpec
public import Zcash.Chain.Historical.PreferenceExec
public import Zcash.Chain.Historical.BranchExec
public import Zcash.Chain.Historical.SeedExec

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Primitives.Historical

inductive Status where
  | announced | pending | checked | rejected | timeDeferred | blocked | unsupported | unknownParent
  | wrongContext | stale | duplicate | missingAnchor | outsideAnchor | pruned | horizon
  | empty | activeExcluded | mismatch | published
  deriving DecidableEq, BEq, Repr

/-- The outstanding operation is *not* an authorization continuation. Only
immutable evidence is accepted and the entire preparation is re-run. -/
structure Book where
  current : Controller
  limits : Limits
  revision : Nat
  notices : List (Nat × Notice)
  tips : List Tip
  refusals : List (Nat × Failure)

/-- Start at a checked retained prefix. No pre-session sibling order is
asserted. Earlier ancestors cannot beat this prefix by positive work. -/
def start (c : Controller) (limits : Limits) : Book :=
  ⟨c, limits, 0, [], [⟨0,c.active⟩], []⟩

def configure (s : Book) (limits : Limits) : Book :=
  { s with limits, revision := s.revision + 1 }

def findTip (s : Book) (rank : Nat) := s.tips.find? fun t => t.rank == rank

def first (s : Book) (n : Notice) :=
  (s.notices.find? fun item => decide (item.2.key = n.key)).map Prod.fst

/-- This append-only table retains even rejected and blocked observation
identities. The ordinal is assigned before running any consensus checks. -/
def register (s : Book) (n : Notice) : Book × Nat :=
  match first s n with
  | some rank => (s, rank)
  | none =>
    let rank := s.notices.length + 1
    ({ s with revision := s.revision + 1, notices := (rank,n) :: s.notices }, rank)

/-- The parent test precedes decoding, and decoding retains its exact cause. -/
inductive ReceiveFailure where
  | unknownParent
  | wire (cause : Zcash.Block.Supported.Error)

def receiveExact (s : Book) (n : Notice) : Except ReceiveFailure (Book × Nat) := do
  if n.parent > s.notices.length then throw .unknownParent
  let raw := n.source.raw
  match Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok _ => return register s n
  | .error cause => throw (.wire cause)

def receiveWith (badWire : Zcash.Block.Supported.Error → Status) (s : Book) (n : Notice) :
    Except Status (Book × Nat) :=
  (receiveExact s n).mapError fun
    | .unknownParent => .unknownParent
    | .wire reason => badWire reason

def receive (s : Book) (n : Notice) : Except Status (Book × Nat) :=
  receiveWith (fun _ => .unsupported) s n

/-- An unavailable provider, missing evidence or a transport failure cannot
justify consensus rejection. Only definite validator refusals are so labelled. -/
def classify : Failure → Status
  | .prepare (.prepare (.unsupported _)) | .prepare (.policy _) | .signatureDeployment => .unsupported
  | .finish (.joinSplitInputs (.localSignatureUnsupported _)) => .unsupported
  | .prepare (.prepare .localFuture) => .timeDeferred
  | .prepare (.prepare (.rejected _ .parent)) => .unknownParent
  | .prepare (.prepare (.rejected _ .receipt)) => .blocked
  | .prepare (.prepare (.rejected ..)) | .prepare .transactionRoot | .prepare .headerCommitment
  | .finish (.joinSplitInputs (.localSignatureInvalid ..))
  | .finish (.scriptExecution (.script ..)) => .rejected
  | .finish (.joinSplitInputs (.localGroth16Invalid _ _ error)) =>
    if error.isInvalidProof then .rejected else .blocked
  | .finish (.joinSplitInputs (.localPhgrInvalid _ _ error)) =>
    if error.isInvalidProof then .rejected else .blocked
  | .localAction (.invalid _) | .localAction (.invalidSignature ..) => .rejected
  | .localAction (.plan _ reason) => if reason.invalidField then .rejected else .blocked
  | .localAction (.unsupported _) => .unsupported
  | .localRecovery stop => if stop.contractFailure then .blocked else .rejected
  | .nativeActionSignature _ => .rejected
  | .finish (.sproutConstruction (.unknownAnchor ..)) => .rejected
  | .localSapling _ (.signature _) | .localSapling _ (.point ..)
  | .localSapling _ (.proof _ _ (.proof _)) | .localSapling _ (.proof _ _ .equation)
  | .localHeader _ => .rejected
  | .finish (.completion .receipt) | .finish (.completion .nativeInvalid)
  | .finish (.completion .profile) | .finish (.completion .parent) => .blocked
  | .finish (.completion _) => .rejected
  | _ => .blocked

def checkedAt (s : Book) (rank : Nat) (attempt : Candidate) : Except Status (Controller × Candidate) := do
  if (findTip s rank).isSome then throw .duplicate
  let some n := s.notices.lookup rank | throw .unknownParent
  unless AttemptFor n attempt.source do throw .stale
  let some parent := findTip s n.parent | throw .pending
  return (⟨parent.path, s.current.generation⟩, attempt)

/-- Successful results can only come from the branch module's sealed checker.
Even a failed attempt consumes its own scope, without publishing any child. -/
def completeM [Monad m] (check : Checker m) (s : Book) (rank : Nat) (attempt : Candidate) :
    m (Book × Status) := do
  match checkedAt s rank attempt with
  | .error reason => return (s, reason)
  | .ok (parent, candidate) =>
    let next := { s with current := retire s.current, revision := s.revision + 1 }
    match ← check parent candidate with
    | .error e => return ({ next with refusals := (rank, e) :: s.refusals }, classify e)
    | .ok ok => return ({ next with tips := ⟨rank, (install ok).active⟩ :: s.tips }, .checked)

def assess (limits : Limits) (active candidate : Path) : Status :=
  let common := cut active candidate
  let available := if limits.retainedFrom > common then Status.pruned
    else if limits.maxUndo.any (fun n => decide (active.records.length - common > n)) then .horizon
    else .checked
  match limits.anchor with
  | .research => available
  | .missing => .missingAnchor
  | .settled h block => if candidate.state.prefix[h]?.map (·.blockHash.displayHex) = some block then available
                        else .outsideAnchor

def eligible (s : Book) := s.tips.filter (fun t => assess s.limits s.current.active t.path == .checked)

def score (t : Tip) := t.path.state.chainWork

def winner (s : Book) := choose score Tip.rank (eligible s)

/-- Recomputing the ticket checks the context, root deployment, both complete
ordered input sequences, generation, book revision, exact winner and cut. -/
structure Ticket where
  generation : Nat
  revision : Nat
  limits : Limits
  profile : Zcash.Network.Historical.Profile
  active : List Input
  selected : List Input
  rank : Nat
  ancestor : Nat
  deriving DecidableEq

def ticket (s : Book) (t : Tip) : Ticket :=
  ⟨s.current.generation, s.revision, s.limits, s.current.active.state.profile,
   originals s.current.active, originals t.path, t.rank, cut s.current.active t.path⟩

def nominate (s : Book) : Except Status Tip :=
  match winner s with
  | none => .error .empty
  | some t => if assess s.limits s.current.active s.current.active = .checked then .ok t
              else .error .activeExcluded

def plan (s : Book) := (nominate s).map (ticket s)

def handles (s : Book) (t : Tip) :=
  let c := s.current
  (c.active.records.take (c.active.records.length - cut c.active t.path)).map (handle c.generation)

def replacement (s : Book) (t : Tip) : List Candidate :=
  (t.path.records.reverse.drop (cut s.current.active t.path)).map fun e => ⟨e.source, e.result.receipts⟩

/-- Operational edge issuance numbers change under replay. Compare every
original occurrence and all consensus coordinates, including map *values*. -/
def Matches (a b : Path) : Prop := originals a = originals b ∧ ConsensusEq a.state b.state

instance (a b : Path) : Decidable (Matches a b) := by unfold Matches; infer_instance

structure Result where
  book : Book
  status : Status
  progress : Nat
  failure : Option Branch.Failure := none

def finish (s : Book) (t : Tip) (out : Outcome) : Result :=
  let refused := { s with current := ⟨s.current.active, out.published.generation⟩ }
  match out.failure with
  | some f => ⟨refused, classify f, out.progress, some f⟩
  | none => if Matches out.published.active t.path then
      ⟨{ s with current := out.published }, .published, out.progress, none⟩
    else ⟨refused, .mismatch, out.progress, none⟩

@[simp] theorem finish_failure (s : Book) (t : Tip) (out : Outcome) :
    (finish s t out).failure = out.failure := by
  cases h : out.failure with
  | none => by_cases same : Matches out.published.active t.path <;> simp [finish, h, same]
  | some e => simp [finish, h]

/-- No stored child is ever installed. Both the handles and the chronological
replacement come from the current collection, never the supplied ticket. -/
def publishM [Monad m] (check : Checker m) (s : Book) (key : Ticket) : m Result := do
  let .ok t := nominate s | return ⟨s, .stale, 0, none⟩
  unless key = ticket s t do return ⟨s, .stale, 0, none⟩
  return finish s t (← switchM check s.current (handles s t) (replacement s t))

/-- Explicit offline undo, not a preference override or a competing selection.
Only a policy-permitted checked *ancestor* may be restored. Keep all ranks,
including the detached suffix, so the very next plan compares it again. -/
def rewindKnown (s : Book) (rank : Nat) : Except Status Book := do
  let some t := findTip s rank | throw .unknownParent
  unless assess s.limits s.current.active s.current.active = .checked do throw .activeExcluded
  let status := assess s.limits s.current.active t.path
  unless status = .checked do throw status
  unless cut s.current.active t.path = t.path.records.length do throw .wrongContext
  let .ok base := rewind s.current.generation s.current.active (handles s t) | throw .pruned
  unless Matches base t.path do throw .mismatch
  return { s with current := ⟨base, s.current.generation + 1⟩ }

def audit (s : Book) (k : Nat) := (s, (Seed.audit s.current k).2)

end Zcash.Chain.Historical.Selection
