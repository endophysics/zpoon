module

public import Zcash.Runtime.Historical.WorkerStageProofs
public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Chain.Historical.CutProofs
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerReplay

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical

/-- A source-valid itinerary is independent of the checker, budget and IO
world. It follows the original candidate sequence through its own parents. -/
inductive Itinerary (source : State → Candidate → State → Prop) : State → List Candidate → State → Prop where
  | here : Itinerary source state [] state
  | next : source before x after → Itinerary source after xs final → Itinerary source before (x :: xs) final

/-- The private controller, remaining original occurrences, last issued job,
and acknowledged bytes. A checked phase preserves its input controller. -/
abbrev ReplayState := Controller → List Candidate → Nat → Nat → World → Prop

/-- An empty replay issues no job. Otherwise its last issuance must fit
the ABI, including when that issuance lands exactly one below the bound. -/
def JobRoom (bound : Nat) (remaining : List Candidate) (job : Nat) : Prop :=
  remaining = [] ∨ job + remaining.length < bound

theorem JobRoom.next {bound x tail job} (room : JobRoom bound (x :: tail) job) :
    job + 1 < bound ∧ JobRoom bound tail (job + 1) := by
  rcases room with empty | fits
  · cases empty
  · simp only [List.length_cons] at fits
    exact ⟨by omega, Or.inr (by omega)⟩

theorem JobRoom.last {bound job x} (last : job + 2 = bound) :
    JobRoom bound [x] job ∧ job + 1 < bound ∧ ¬ JobRoom bound [x] (job + 1) := by
  simp [JobRoom]
  omega

/-- The actual phase predicate and both finite resources travel together. -/
def Live (phase : ReplayState) (jobBound spoolQuota : Nat) : ReplayState :=
  fun c remaining job bytes s => phase c remaining job bytes s ∧ JobRoom jobBound remaining job ∧ bytes ≤ spoolQuota

/-- One successful check consumes an issuance but has not acknowledged the
document. The checked phase cannot issue from this world. -/
def CheckedDelivery (ready : ReplayState) (checked : Candidate → ReplayState) (source : State → Candidate → State → Prop)
    (observed : Edge → Prop) (limit : Nat) (checker : Checker IO) : Prop :=
  ∀ c x tail after s job bytes, source c.active.state x after →
    ready c (x :: tail) job bytes s → c.generation < limit →
    ∃ (ok : Checked c x) (t : World), checker c x s = .ok (.ok ok) t ∧
      checked x c tail (job + 1) bytes t ∧ (install ok).active.state = after ∧ observed (recorded ok)

/-- A delivered occurrence advances to its exact tail, the next issuance
counter and the new acknowledged prefix. Only this phase may issue again. -/
def EdgeDelivery (ready : ReplayState) (source : State → Candidate → State → Prop)
    (observed : Edge → Prop) (limit : Nat) (checker : Checker IO) : Prop :=
  ∀ c x tail after s job bytes, source c.active.state x after →
    ready c (x :: tail) job bytes s → c.generation < limit →
    ∃ (ok : Checked c x) (t : World) (nextBytes : Nat), checker c x s = .ok (.ok ok) t ∧
      ready (install ok) tail (job + 1) nextBytes t ∧ (install ok).active.state = after ∧ observed (recorded ok)

/-- Installation and chronology are derived by following the real replay
binds. One allowance is used for each entered block; undo and empty suffixes
require no checker call. -/
theorem Itinerary.rebuild {source ready observed checker c blocks final s job bytes limit progress}
    (route : Itinerary source c.active.state blocks final)
    (deliver : EdgeDelivery ready source observed limit checker) (initial : ready c blocks job bytes s)
    (room : c.generation + blocks.length ≤ limit) :
    At (rebuildM checker c progress blocks) s (fun out t =>
      ∃ (next : Controller) (fresh : List Edge), out = .ok next ∧
        (∃ nextBytes, ready next [] (job + blocks.length) nextBytes t) ∧ Suffix c.active fresh next.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ next.active.state = final ∧
        next.generation = c.generation + blocks.length ∧ ∀ edge ∈ fresh, observed edge) := by
  generalize parent : c.active.state = before at route
  induction route generalizing c s job bytes progress with
  | here =>
    apply At.pure
    exact ⟨c,[],rfl,⟨bytes, by simpa using initial⟩,.here,rfl,parent,by simp,by simp⟩
  | @next before x after xs final sourceStep rest ih =>
    obtain ⟨ok,u,_,ran,alive,child,seen⟩ := deliver c x xs after s job bytes
      (parent.symm ▸ sourceStep) initial (by simp only [List.length_cons] at room; omega)
    have stepRoom : (install ok).generation + xs.length ≤ limit := by
      change c.generation + 1 + xs.length ≤ limit
      simp only [List.length_cons] at room
      omega
    have later := ih alive stepRoom child (progress := progress + 1)
    rw [rebuildM]
    apply bind_at ran
    refine later.weaken ?_
    rintro _ _ ⟨next,fresh,rfl,⟨bytes,ended⟩,suffix,originals,final,generation,view⟩
    refine ⟨next,recorded ok :: fresh,rfl,⟨bytes,?_⟩,?_,?_,final,?_,?_⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ended
    · have join {base previous ending} {edges : List Edge} (first : Suffix base previous (install ok).active)
          (tail : Suffix (install ok).active edges ending) : Suffix base (previous ++ edges) ending := by
        induction tail with
        | here => simpa using first
        | next _ ih => simpa only [List.append_assoc] using Suffix.next ih
      simpa only [List.nil_append, List.singleton_append, recorded] using join (Suffix.next (issued := c.generation + 1)
        (source := x.source) (result := ok.result) (Suffix.here (base := c.active))) suffix
    · simp [recorded, originals]
    · change next.generation = c.generation + (x :: xs).length
      change next.generation = c.generation + 1 + xs.length at generation
      simp only [List.length_cons]
      omega
    · intro edge mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact seen
      · exact view edge rest

/-- The original chronology appended to the retained prefix is read from
the exact installed suffix, not compared against a newly run reference. -/
theorem suffix_originals {base fresh tip} (h : Suffix base fresh tip) :
    originals tip = originals base ++ fresh.map Edge.source := by
  induction h with
  | here => simp
  | @next earlier parent issued block result _ ih =>
    let edge : Edge := ⟨issued,block,parent.state,result⟩
    change (edge :: parent.records).reverse.map Edge.source =
      originals base ++ (earlier ++ [edge]).map Edge.source
    rw [List.reverse_cons, List.map_append]
    change originals parent ++ [block] = _
    rw [ih, List.map_append]
    simp only [List.map_singleton, List.append_assoc] <;> rfl

/-- Completion of the actual switch after the independent retained rewind.
The zero-block retirement is still the executable `settle` decision. -/
theorem switch_from_source {source ready observed checker c keys blocks base final s job bytes budget}
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary source base.state blocks final)
    (deliver : EdgeDelivery ready source observed (c.generation + budget) checker)
    (initial : ready ⟨base,c.generation⟩ blocks job bytes s)
    (allowance : blocks.length ≤ budget) :
    At (switchM checker c keys blocks) s (fun out t =>
      (∃ nextBytes, ready ⟨out.published.active,c.generation + blocks.length⟩ []
        (job + blocks.length) nextBytes t) ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max blocks.length 1 ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  unfold switchM
  simp only [cut]
  obtain ⟨out,t,run,next,fresh,rfl,⟨reachedBytes,alive⟩,path,originals,after,generation,seen⟩ :=
    route.rebuild (c := ⟨base,c.generation⟩) (progress := 0) deliver initial (Nat.add_le_add_left allowance _)
  apply bind_at run
  apply At.pure
  refine ⟨⟨reachedBytes,?_⟩,rfl,rfl,?_,?_,fresh,?_,originals,seen⟩
  · have active : (if blocks.length = 0 then retire next else next).active = next.active := by
      split <;> rfl
    change ready ⟨(if blocks.length = 0 then retire next else next).active,c.generation + blocks.length⟩
      [] (job + blocks.length) reachedBytes t
    rw [active, ← generation]
    exact alive
  · change (if blocks.length = 0 then retire next else next).active.state = final
    split <;> exact after
  · change (if blocks.length = 0 then retire next else next).generation = _
    change next.generation = c.generation + blocks.length at generation
    split <;> (try dsimp only [retire]) <;> omega
  · change Suffix base fresh (if blocks.length = 0 then retire next else next).active
    split <;> exact path

/-- Default staged commits are funded by the entered block count, with no
whole-switch success or separate capacity check assumed. -/
theorem staged_from_source {source ready observed checker c owner u b undo blocks keys base final s job bytes stage}
    (entered : WorkerStage.Stage.Source stage owner u b b undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary source base.state blocks final)
    (deliver : EdgeDelivery ready source observed (c.generation + b) (checker (c.generation + b)))
    (initial : ready ⟨base,c.generation⟩ blocks job bytes s) :
    At (WorkerStage.commitStaged checker c owner.wire stage) s (fun out t =>
      (∃ nextBytes, ready ⟨out.published.active,c.generation + blocks.length⟩ []
        (job + blocks.length) nextBytes t) ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  rw [WorkerStage.commitStaged_source entered same undoCount blockCount handles]
  exact (switch_from_source cut route deliver initial blockCount.le).weaken (by
    rintro _ _ ⟨alive,ok,count,after,_,fresh⟩
    exact ⟨alive,ok,count,after,fresh⟩)

/-- The selected ticket, connected incumbent spine and source itinerary yield
an actual publication. `ConsensusEq` compares the itinerary's independently
specified final state to the selected contender, not to an IO result. The
book retains all comparison entries and its own revision. -/
theorem publish_from_source {source ready observed checker book tip final s job bytes}
    (selected : nominate book = .ok tip)
    (history : ∃ start edges, Suffix ⟨start, []⟩ edges book.current.active)
    (route : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      Itinerary source base.state (replacement book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (deliver : EdgeDelivery ready source observed (book.current.generation + (replacement book tip).length) checker)
    (initial : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      ready ⟨base,book.current.generation⟩ (replacement book tip) job bytes s) :
    At (publishM checker book (ticket book tip)) s
      (fun result t => (∃ nextBytes, ready ⟨result.book.current.active,
        book.current.generation + (replacement book tip).length⟩ []
        (job + (replacement book tip).length) nextBytes t) ∧
        result.status = .published ∧ Matches result.book.current.active tip.path ∧
        result.progress = (replacement book tip).length ∧
        result.book.current.generation = book.current.generation + max (replacement book tip).length 1 ∧
        result.book.tips = book.tips ∧
        result.book.notices = book.notices ∧ result.book.revision = book.revision ∧
        ∃ base fresh, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
          Suffix base fresh result.book.current.active ∧
          fresh.map Edge.source = (replacement book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  obtain ⟨base,cut,_,sources⟩ := common_cut_of_spine history tip
  obtain ⟨out,t,run,alive,good,progress,after,generation,fresh,path,sourceOrder,seen⟩ :=
    switch_from_source cut (route base cut) deliver (initial base cut) (Nat.le_refl _)
  have matched : Matches out.published.active tip.path :=
    ⟨(suffix_originals path).trans ((congrArg (originals base ++ ·) sourceOrder).trans sources), after.symm ▸ agrees⟩
  simp only [publishM, selected, ↓reduceIte]
  apply bind_at run
  apply At.pure
  simp only [finish, good, matched, ↓reduceIte]
  exact ⟨alive,trivial,trivial,progress,generation,trivial,trivial,trivial,base,fresh,cut,path,sourceOrder,seen⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerReplay
