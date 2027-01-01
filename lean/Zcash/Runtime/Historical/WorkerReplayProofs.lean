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

/-- The per-occurrence delivery lemma is solved by the selected backend's
primitive and storage contracts. The driver asks only about entered inputs
at the actual parent and world, never about a successful overall replay. -/
def EdgeDelivery (live : World → Prop) (source : State → Candidate → State → Prop)
    (observed : Edge → Prop) (checker : Nat → Checker IO) : Prop :=
  ∀ c x after s limit, source c.active.state x after → live s → c.generation < limit →
    ∃ (ok : Checked c x) (t : World), checker limit c x s = .ok (.ok ok) t ∧ live t ∧
      (install ok).active.state = after ∧ observed (recorded ok)

/-- Installation and chronology are derived by following the real replay
binds. One allowance is used for each entered block; undo and empty suffixes
require no checker call. -/
theorem Itinerary.rebuild {source live observed checker c blocks final s limit progress}
    (route : Itinerary source c.active.state blocks final)
    (deliver : EdgeDelivery live source observed checker) (initial : live s)
    (room : c.generation + blocks.length ≤ limit) :
    At (rebuildM (checker limit) c progress blocks) s (fun out t => live t ∧
      ∃ (next : Controller) (fresh : List Edge), out = .ok next ∧ Suffix c.active fresh next.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ next.active.state = final ∧
        next.generation = c.generation + blocks.length ∧ ∀ edge ∈ fresh, observed edge) := by
  generalize parent : c.active.state = before at route
  induction route generalizing c s progress with
  | here =>
    apply At.pure
    exact ⟨initial,c,[],rfl,.here,rfl,parent,by simp,by simp⟩
  | @next before x after xs final sourceStep rest ih =>
    obtain ⟨ok,u,ran,alive,child,seen⟩ := deliver c x after s limit
      (parent.symm ▸ sourceStep) initial (by simp only [List.length_cons] at room; omega)
    have stepRoom : (install ok).generation + xs.length ≤ limit := by
      change c.generation + 1 + xs.length ≤ limit
      simp only [List.length_cons] at room
      omega
    have later := ih alive stepRoom child (progress := progress + 1)
    rw [rebuildM]
    apply bind_at ran
    refine later.weaken ?_
    rintro _ _ ⟨alive,next,fresh,rfl,suffix,originals,final,generation,view⟩
    refine ⟨alive,next,recorded ok :: fresh,rfl,?_,?_,final,?_,?_⟩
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
theorem switch_from_source {source live observed checker c keys blocks base final s budget}
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary source base.state blocks final)
    (deliver : EdgeDelivery live source observed checker) (initial : live s)
    (allowance : blocks.length ≤ budget) :
    At (switchM (checker (c.generation + budget)) c keys blocks) s (fun out t => live t ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max blocks.length 1 ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  unfold switchM
  simp only [cut]
  obtain ⟨out,t,run,alive,next,fresh,rfl,path,originals,after,generation,seen⟩ :=
    route.rebuild (c := ⟨base,c.generation⟩) (progress := 0) deliver initial (Nat.add_le_add_left allowance _)
  apply bind_at run
  apply At.pure
  change live t ∧ _
  refine ⟨alive,rfl,rfl,?_,?_,fresh,?_,originals,seen⟩
  · change (if blocks.length = 0 then retire next else next).active.state = final
    split <;> exact after
  · change (if blocks.length = 0 then retire next else next).generation = _
    change next.generation = c.generation + blocks.length at generation
    split <;> (try dsimp only [retire]) <;> omega
  · change Suffix base fresh (if blocks.length = 0 then retire next else next).active
    split <;> exact path

/-- Default staged commits are funded by the entered block count, with no
whole-switch success or separate capacity check assumed. -/
theorem staged_from_source {source live observed checker c owner u b undo blocks keys base final s stage}
    (entered : WorkerStage.Stage.Source stage owner u b b undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary source base.state blocks final)
    (deliver : EdgeDelivery live source observed checker) (initial : live s) :
    At (WorkerStage.commitStaged checker c owner.wire stage) s (fun out t => live t ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  rw [WorkerStage.commitStaged_source entered same undoCount blockCount handles]
  exact (switch_from_source cut route deliver initial blockCount.le).weaken (by
    rintro _ _ ⟨alive,ok,count,after,_,fresh⟩
    exact ⟨alive,ok,count,after,fresh⟩)

/-- The selected ticket, certified incumbent cut and source itinerary yield
an actual publication. `ConsensusEq` compares the itinerary's independently
specified final state to the selected contender, not to an IO result. The
book retains all comparison entries and its own revision. -/
theorem publish_from_source {source live observed checker p book tip final s}
    (selected : nominate book = .ok tip) (history : Certified p book.current.active)
    (route : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      Itinerary source base.state (replacement book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (deliver : EdgeDelivery live source observed checker) (initial : live s) :
    At (publishM (checker (book.current.generation + (replacement book tip).length)) book (ticket book tip)) s
      (fun result t => live t ∧ result.status = .published ∧ Matches result.book.current.active tip.path ∧
        result.progress = (replacement book tip).length ∧
        result.book.current.generation = book.current.generation + max (replacement book tip).length 1 ∧
        result.book.tips = book.tips ∧
        result.book.notices = book.notices ∧ result.book.revision = book.revision ∧
        ∃ base fresh, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
          Suffix base fresh result.book.current.active ∧
          fresh.map Edge.source = (replacement book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  obtain ⟨base,_,cut,_,_,sources⟩ := common_cut history tip
  obtain ⟨out,t,run,alive,good,progress,after,generation,fresh,path,sourceOrder,seen⟩ :=
    switch_from_source cut (route base cut) deliver initial (Nat.le_refl _)
  have matched : Matches out.published.active tip.path :=
    ⟨(suffix_originals path).trans ((congrArg (originals base ++ ·) sourceOrder).trans sources), after.symm ▸ agrees⟩
  simp only [publishM, selected, ↓reduceIte]
  apply bind_at run
  apply At.pure
  simp only [finish, good, matched, ↓reduceIte]
  exact ⟨alive,trivial,trivial,progress,generation,trivial,trivial,trivial,base,fresh,cut,path,sourceOrder,seen⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerReplay
