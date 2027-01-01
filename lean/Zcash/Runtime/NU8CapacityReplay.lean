module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8HistoricalTariff
public import Zcash.Experimental.NU8.Resources.RouteCapacity
public import Zcash.Experimental.NU8.Selection.ReplayIO
public import Zcash.Runtime.NU8CapacityOrigins
import all Zcash.Experimental.NU8.Selection.Path

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity

/-- Source descriptions specify an allowed transition and its required
capacity, not an already-issued certificate or successful validator call.
A dependent tail composes only with the checked child of the preceding
original occurrence. `envelope` is a source bound for that tail which can be
chosen before the worker enters it. -/
inductive Prescribed {C X D : Type} {Checked : C → X → Type}
    (install : {c : C} → {x : X} → Checked c x → C)
    (need : D → Vector) (permits : C → X → D → Prop)
    (follows : ∀ c x, D → Checked c x → Prop) (final : C → Prop) :
    C → List X → Vector → Prop where
  | nil {c : C} : final c → Prescribed (@install) need permits follows final c [] zero
  | cons {c : C} {x : X} {xs : List X} {envelope : Vector} (d : D) (original : permits c x d)
      (nextNeed : Checked c x → Vector) (bound : ∀ ok, Covers envelope (nextNeed ok))
      (tail : ∀ ok, follows c x d ok → Prescribed (@install) need permits follows final (install ok) xs (nextNeed ok)) :
      Prescribed (@install) need permits follows final c (x :: xs) (serial (need d) envelope)

/-- Only per-occurrence provider/resource delivery is a premise. The
controller has no callback after a failed edge, and every effectful step of
the success proof uses the world produced by its predecessor. -/
theorem Prescribed.complete {C X D E : Type} {Checked : C → X → Type}
    {install : {c : C} → {x : X} → Checked c x → C}
    {need : D → Vector} {permits : C → X → D → Prop}
    {follows : ∀ c x, D → Checked c x → Prop} {final : C → Prop}
    {generation : C → Nat} {check : (c : C) → (x : X) → IO (Except E (Checked c x))}
    {c xs demand host s n} {live : World → Prop}
    (source : Prescribed install need permits follows final c xs demand)
    (cover : Covers host demand)
    (deliver : ∀ c x d s, permits c x d → live s → Covers host (need d) → At (check c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ follows c x d ok))
    (liveAt : live s) :
    At (Zcash.Chain.Retained.rebuildM generation check install c n xs) s
      (fun r t => live t ∧ ∃ out, r = .ok out ∧ final out) := by
  induction source generalizing s n with
  | nil finish => exact At.pure ⟨liveAt,_,rfl,finish⟩
  | cons d original _ bound _ ih =>
    rw [Zcash.Chain.Retained.rebuildM]
    exact (deliver _ _ d s original liveAt (cover.trans (left _ _))).bind (by
      intro r t hr
      obtain ⟨nextLive,ok,rfl,observed⟩ := hr
      exact ih ok observed (cover.trans ((right _ _).trans (bound ok))) nextLive)

/-- A stopped replay includes the first failing call and excludes the suffix
that was never dispatched. This covers any distinct refusal (including an
operational interruption) without making its prefix successful overall. -/
inductive Stopped {C X E : Type} {Checked : C → X → Type} (generation : C → Nat)
    (check : (c : C) → (x : X) → IO (Except E (Checked c x)))
    (install : {c : C} → {x : X} → Checked c x → C) :
    C → List X → Nat → World → World → Zcash.Chain.Retained.Stop E → Prop where
  | here {c x xs n s t e} (failure : check c x s = .ok (.error e) t) :
      Stopped generation check (@install) c (x :: xs) n s t ⟨e,n,generation c⟩
  | next {c x xs n s u t stop} (ready : Checked c x)
      (accepted : check c x s = .ok (.ok ready) u)
      (rest : Stopped generation check (@install) (install ready) xs (n + 1) u t stop) :
      Stopped generation check (@install) c (x :: xs) n s t stop

theorem Stopped.rebuild {C X E : Type} {Checked : C → X → Type}
    {generation : C → Nat} {check : (c : C) → (x : X) → IO (Except E (Checked c x))}
    {install : {c : C} → {x : X} → Checked c x → C} {c xs n s t stop}
    (stopped : Stopped generation check install c xs n s t stop) :
    Zcash.Chain.Retained.rebuildM generation check install c n xs s = .ok (.error stop) t := by
  induction stopped with
  | here failure =>
    simp only [Zcash.Chain.Retained.rebuildM]
    apply bind_run failure
    rfl
  | next _ accepted _ ih =>
    simp only [Zcash.Chain.Retained.rebuildM]
    apply bind_run accepted
    exact ih

theorem Stopped.progress {C X E : Type} {Checked : C → X → Type}
    {generation : C → Nat} {check : (c : C) → (x : X) → IO (Except E (Checked c x))}
    {install : {c : C} → {x : X} → Checked c x → C} {c xs n s t stop}
    (stopped : Stopped generation check install c xs n s t stop) :
    n ≤ stop.progress ∧ stop.progress < n + xs.length := by
  induction stopped with
  | here => simp
  | next _ _ _ ih => simp only [List.length_cons]; omega

namespace Retained
open Zcash.Experimental.NU8.Acceptance

/-- Publish a prescribed switch using actual retained input order. The
activation predecessor, spent scripts and private caches are never rebuilt
from a spare candidate or caller-provided output state. -/
theorem switch_complete {check : Acceptance.Retained.Checker IO} {c keys inputs base} {D : Type}
    {need : D → Vector} {permits : RetainedCore.Controller → Acceptance.Retained.Input → D → Prop}
    {follows : ∀ c x, D → Ready (scope c.active.state.view c.generation x) → Prop}
    {s demand host} {final : RetainedCore.Path → Prop} {live : World → Prop}
    (cut : Acceptance.Retained.rewind c keys = .ok base)
    (originals : Prescribed (@RetainedCore.install) need permits follows (fun out => final out.active)
      ⟨base,c.generation,c.session⟩ inputs demand)
    (cover : Covers host demand)
    (deliver : ∀ c x d s, permits c x d → live s → Covers host (need d) → At (RetainedCore.checkAt check c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ follows c x d ok))
    (liveAt : live s) :
    At (Acceptance.Retained.switchM check c keys inputs) s (fun r t =>
      live t ∧ r.failure = none ∧ r.progress = inputs.length ∧ final r.published.active) := by
  have run := originals.complete (generation := RetainedCore.Controller.generation) (n := 0) cover deliver liveAt
  change RetainedCore.rewind c.session c.generation c.active keys = .ok base at cut
  simp only [Acceptance.Retained.switchM,RetainedCore.switchM,Zcash.Chain.Retained.switchM,
    cut,RetainedCore.rebuildM]
  apply run.bind
  intro result t h
  obtain ⟨nextLive,next,rfl,matched⟩ := h
  apply At.pure
  simp only [RetainedCore.settle,Zcash.Chain.Retained.settle]
  split <;> exact ⟨nextLive,trivial,trivial,matched⟩

/-- Even when the first refused item is the final edge, no private install
escapes. Its issued generation is retired, so retry uses a fresh owner.
The post-world is exactly the stopped prefix's, not its starting world. -/
theorem switch_stopped {check : Acceptance.Retained.Checker IO} {c keys inputs base s t stop}
    (cut : Acceptance.Retained.rewind c keys = .ok base)
    (stopped : Stopped RetainedCore.Controller.generation (RetainedCore.checkAt check) (@RetainedCore.install)
      ⟨base,c.generation,c.session⟩ inputs 0 s t stop) :
    Acceptance.Retained.switchM check c keys inputs s =
      .ok ⟨{c with generation := stop.issued + 1},some stop.reason,stop.progress⟩ t := by
  change RetainedCore.rewind c.session c.generation c.active keys = .ok base at cut
  simp only [Acceptance.Retained.switchM,RetainedCore.switchM,Zcash.Chain.Retained.switchM,cut,RetainedCore.rebuildM]
  apply bind_run stopped.rebuild
  rfl

end Retained

namespace Selection
open Zcash.Experimental.NU8.Selection

/-- Exactly the owner fields `pop` reads, on the actual active stack. No
assumption about successful rewind or about unseen candidate branches. -/
def LiveFrames (session generation : Nat) (p : Path) : Prop :=
  ∀ f ∈ p.frames, f.session = session ∧ f.generation < generation

theorem rewind_take (p : Path) (session generation n : Nat) (live : LiveFrames session generation p) :
    ∃ base, rewind session generation p ((p.frames.take n).map (·.request.rank)) = .ok base := by
  induction n generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ n ih =>
    obtain ⟨image,frames⟩ := p
    cases frames with
    | nil => exact ⟨_,rfl⟩
    | cons f rest =>
      have owner := live f List.mem_cons_self
      obtain ⟨base,ran⟩ := ih ⟨f.before,rest⟩ (fun g hg => live g (List.mem_cons_of_mem _ hg))
      refine ⟨base,?_⟩
      simpa only [rewind, List.take_succ_cons, List.map_cons, Zcash.Chain.Retained.rewind, pop,
        owner.1, owner.2, and_self, and_true, ↓reduceIte] using ran

theorem selected_rewind (book : Book) (tip : Tip)
    (live : LiveFrames book.current.session book.current.generation book.current.active) :
    ∃ base, rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base :=
  rewind_take _ _ _ _ live

/-- A historical occurrence runs its original historical checker. An
activation or modern occurrence runs the maintained NU8 checker with its
own original scope and no historical receipt injection. -/
theorem historical_step {v : Validators IO} {c x s}
    {p : Zcash.Chain.Historical.Branch.Checked (historicalParent c) x.block → World → Prop}
    (lane : route c.active.image = .ok .historical)
    (prior : At (v.historical c.session (historicalParent c) x.block) s
      (fun r t => ∃ ok, r = .ok ok ∧ p ok t)) :
    At (checkM v c x) s (fun r t => ∃ ok ready, r = .ok ok ∧
      ok.image = ⟨(Zcash.Chain.Historical.Branch.install ready).active,[]⟩ ∧ p ready t) := by
  simp only [checkM,lane]
  apply prior.bind
  intro result t h
  obtain ⟨ok,rfl,paid⟩ := h
  exact At.pure ⟨_,ok,rfl,rfl,paid⟩

theorem modern_step {v : Validators IO} {c x s} {p : Ready (modernScope c x) → World → Prop}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (prior : At (v.modern c.session (modernScope c x)) s (fun r t => ∃ ok, r = .ok ok ∧ p ok t)) :
    At (checkM v c x) s (fun r t => ∃ ok ready, r = .ok ok ∧
      ok.image = extend c.active.image c.generation x.block.source ready ∧ p ready t) := by
  rcases lane with lane | lane <;> simp only [checkM,lane,empty,↓reduceIte] <;> apply prior.bind
  all_goals
    intro result t h
    obtain ⟨ok,rfl,paid⟩ := h
    exact At.pure ⟨_,ok,rfl,rfl,paid⟩

/-- Capacity and service evidence for a historical occurrence at its reached
branch and world, including the independent source successor it promises. -/
abbrev HistoricalEdgeSupply :=
  Controller → Request → World → Vector → (Zcash.Chain.Historical.Branch.Path → Prop) → Prop

/-- Fix only the historical preparation and exact normalized jobs/receipts
of an occurrence. Neither the child state nor its match to a proposed tip
appears in this preflight. -/
def RankedHistory (recipes : SourcePlan) (mode : Zcash.Validation.Historical.MixedBlockValidation.ReceiptMode)
    (past : HistoricalEdgeSupply) (localSprout : Bool := false) : HistoricalEdgeSupply := fun c x s price after =>
  past c x s price fun path => after path ∧ ∀ edge rest, path.records = edge :: rest →
    recipes x.rank = .historical mode edge.result.checked.scope edge.result.receipts localSprout

def HistoricalDelivery (mode : Zcash.Validation.Historical.MixedBlockValidation.ReceiptMode) (m : Meaning) (v : Validators IO) (budget : Nat)
    (supply : HistoricalEdgeSupply) (live : World → Prop) (host : Vector) (localSprout : Bool := false) : Prop :=
  ∀ c x s price after, supply c x s price after → live s → c.generation < budget → Covers host price →
    At (v.historical c.session (historicalParent c) x.block) s (fun r t => live t ∧
      ∃ ok, r = .ok ok ∧ after (Zcash.Chain.Historical.Branch.install ok).active ∧
        HistoricalSource mode m (Zcash.Chain.Historical.Branch.recorded ok) localSprout)

/-- The selected replacement may start before activation. A continuation
uses only the checked child and returned world of the reached occurrence,
not a second allocation at the same provider round. -/
inductive Itinerary (v : Validators IO) (past : HistoricalEdgeSupply)
    (supply : Controller → Request → World → Vector → (State → Prop) → Prop) :
    Controller → List Request → World → Vector → Prop where
  | done {c s} : Itinerary v past supply c [] s zero
  | historical {c x xs s price envelope after}
      (lane : route c.active.image = .ok .historical)
      (source : past c x s price after)
      (cost : Checked c x → World → Vector)
      (bound : ∀ ok t, Covers envelope (cost ok t))
      (tail : ∀ (ok : Checked c x) t, checkM v c x s = .ok (.ok ok) t → after ok.image.past →
        Itinerary v past supply (install ok) xs t (cost ok t)) :
      Itinerary v past supply c (x :: xs) s (serial price envelope)
  | step {c x xs s price envelope after}
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (source : supply c x s price after)
      (cost : Checked c x → World → Vector)
      (bound : ∀ ok t, Covers envelope (cost ok t))
      (tail : ∀ (ok : Checked c x) t, checkM v c x s = .ok (.ok ok) t → after ok.image.phase.view →
        Itinerary v past supply (install ok) xs t (cost ok t)) :
      Itinerary v past supply c (x :: xs) s (serial price envelope)

/-- A single replacement pays for exactly its reached edge. Its empty tail
does not require a separate terminal fact or a second validator reserve. -/
theorem Itinerary.single {v past supply c x s price after}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true) (source : supply c x s price after) :
    Itinerary v past supply c [x] s price := by
  have one : Itinerary v past supply c [x] s (serial price zero) :=
    .step lane empty source (fun _ _ => zero) (fun _ _ => Covers.refl zero) (fun _ _ _ _ => .done)
  have cost : serial price zero = price := by
    funext axis
    cases peak : axis.peak <;> simp [serial,zero,peak]
  exact cost ▸ one

theorem Itinerary.rebuild {m recipes mode root v past supply c xs s demand localSprout}
    {host : Vector} {live : World → Prop} {n budget : Nat} {deterministic : Prop}
    (path : Itinerary v (RankedHistory recipes mode past localSprout) supply c xs s demand)
    (cover : Covers host demand) (room : c.generation + xs.length ≤ budget)
    (pastPrice : ∀ c x s price after, route c.active.image = .ok .historical →
      past c x s price after → EdgeAllowance m c x price)
    (modernPrice : ∀ c x s price after,
      (route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern) →
      x.block.receipts.isEmpty = true → supply c x s price after → EdgeAllowance m c x price)
    (applyPast : HistoricalDelivery mode m v budget past live host localSprout)
    (applySource : ∀ c x t price after, supply c x t price after → live t → c.generation < budget →
      Covers host price → At (v.modern c.session (modernScope c x)) t
        (fun r u => live u ∧ ∃ ok, r = .ok ok ∧ after ok.after ∧
          SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source (.modern ok.after) ∧
          (deterministic → ok.assurance.entries = [])))
    (initial : live s) (history : SourceSpine m recipes root c.active)
    (retained : deterministic → c.active.image.batchEntries = []) :
    At (rebuildM v c n xs) s (fun r t => live t ∧ ∃ out, r = .ok out ∧
      SourceSpine m recipes root out.active ∧
      Zcash.Experimental.NU8.Selection.sequence out.active =
        Zcash.Experimental.NU8.Selection.sequence c.active ++ xs.map requestOriginal ∧
      (deterministic → out.active.image.batchEntries = []) ∧
      ∃ parents cost, ReplayTariff m v c xs n s r t demand parents cost) := by
  induction path generalizing n with
  | done => exact At.pure ⟨initial,_,rfl,history,by simp,retained,[],_,.done⟩
  | @historical c x xs s price envelope after lane source cost bound tail ih =>
    simp only [List.length_cons] at room
    obtain ⟨src,projection,priced⟩ := pastPrice c x s price _ lane source
    have old := applyPast c x s price _ source initial (by omega) (cover.trans (left _ _))
    have checked := historical_step (v := v) (p := fun ready u => live u ∧
        after (Zcash.Chain.Historical.Branch.install ready).active ∧
        recipes x.rank = .historical mode ready.result.checked.scope ready.result.receipts localSprout ∧
        HistoricalSource mode m (Zcash.Chain.Historical.Branch.recorded ready) localSprout) lane
      (old.weaken fun _ _ ⟨hl,ok,eq,⟨valid,indexed⟩,seen⟩ => ⟨ok,eq,hl,valid,indexed _ _ rfl,seen⟩)
    obtain ⟨_,u,ran,ok,ready,rfl,image,next,valid,indexed,seen⟩ := checked
    have enough : (install ok).generation + xs.length ≤ budget := by simp only [install]; omega
    have validImage : after ok.image.past := by rw [image]; exact valid
    have reached : SourceSpine m recipes root (install ok).active := by
      change SourceSpine m recipes root ⟨ok.image,before c x :: c.active.frames⟩
      rw [image]
      exact history.historical lane ready seen indexed
    have clean : deterministic → (install ok).active.image.batchEntries = [] := by
      intro _
      change ok.image.batchEntries = []
      simp [image,Image.batchEntries]
    obtain ⟨result,z,ranTail,liveOut,out,rfl,certified,originals,cleanOut,parents,charge,tariff⟩ := ih ok u ran validImage (n := n+1)
      (cover.trans ((right _ _).trans (bound ok u))) enough next reached clean
    refine ⟨.ok out,z,?_,liveOut,out,rfl,certified,?_,cleanOut,(c,src)::parents,_,
      .next ok ran projection priced (bound ok u) tariff⟩
    · simp only [rebuildM, Zcash.Chain.Retained.rebuildM]
      exact bind_run ran ranTail
    · simpa only [sequence_install,List.map_cons,List.append_assoc,List.singleton_append] using originals
  | @step c x xs s price envelope after lane empty source cost bound tail ih =>
    simp only [List.length_cons] at room
    obtain ⟨src,projection,priced⟩ := modernPrice c x s price after lane empty source
    have modern := applySource c x s price after source initial (by omega) (cover.trans (left _ _))
    have checked := modern_step (v := v)
      (p := fun ready u => live u ∧ after ready.after ∧
        SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source (.modern ready.after) ∧
        (deterministic → ready.assurance.entries = [])) lane empty
      (modern.weaken fun _ _ ⟨hl,ok,eq,valid,successor,individual⟩ => ⟨ok,eq,hl,valid,successor,individual⟩)
    obtain ⟨_,u,ran,ok,ready,rfl,image,next,valid,successor,individual⟩ := checked
    have enough : (install ok).generation + xs.length ≤ budget := by simp only [install]; omega
    have validImage : after ok.image.phase.view := by rw [image]; exact valid
    have reached : SourceSpine m recipes root (install ok).active :=
      .next history rfl (by rw [image]; exact successor)
    have clean : deterministic → (install ok).active.image.batchEntries = [] := by
      intro strict
      change ok.image.batchEntries = []
      rw [image]
      change ready.assurance.entries ++ c.active.image.batchEntries = []
      simp only [individual strict,retained strict,List.nil_append]
    obtain ⟨result,z,ranTail,liveOut,out,rfl,certified,originals,cleanOut,parents,charge,tariff⟩ := ih ok u ran validImage (n := n+1)
      (cover.trans ((right _ _).trans (bound ok u))) enough next reached clean
    refine ⟨.ok out,z,?_,liveOut,out,rfl,certified,?_,cleanOut,(c,src)::parents,_,
      .next ok ran projection priced (bound ok u) tariff⟩
    · simp only [rebuildM, Zcash.Chain.Retained.rebuildM]
      exact bind_run ran ranTail
    · simpa only [sequence_install,List.map_cons,List.append_assoc,List.singleton_append] using originals
/-- The selected publication boundary shared by preplanned contracts and
world-indexed service delivery. No new call is made during settlement. -/
theorem settle_complete {v : Validators IO} {book tip key base s} {live : World → Prop} {post : Path → Prop}
    (nomination : nominate book = .ok tip) (ownerEq : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (run : At (rebuildM v ⟨base,book.current.generation,book.current.session⟩ 0
      (replacement book.current.active tip.path)) s
      (fun r t => live t ∧ ∃ out, r = .ok out ∧ Matches out.active tip.path ∧ post out.active)) :
    At (publishM v book key) s (fun r t => live t ∧ r.status = .published ∧ Matches r.book.current.active tip.path ∧
      r.progress = (replacement book.current.active tip.path).length ∧
      r.book.tips = book.tips ∧ r.book.journal = book.journal ∧ post r.book.current.active) := by
  simp only [publishM,nomination,ownerEq,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut]
  apply At.bind (p := fun out t => live t ∧ out.failure = none ∧ Matches out.published.active tip.path ∧
    out.progress = (replacement book.current.active tip.path).length ∧ post out.published.active)
  · apply run.bind
    intro result t h
    obtain ⟨nextLive,next,rfl,matched,proved⟩ := h
    apply At.pure
    simp only [settle,Zcash.Chain.Retained.settle]
    split <;> exact ⟨nextLive,trivial,matched,trivial,proved⟩
  · intro out t ⟨nextLive,success,matched,progress,proved⟩
    exact At.pure (by simp [finish,success,matched,progress,nextLive,proved])

/-- An empty suffix restores only the retained ancestor and retires the
owner. Nomination and settlement still run, but no worker world is used. -/
theorem publish_empty_replacement {m recipes root paid book tip base s} {v : Validators IO}
    (sound : RetainedBook m recipes root paid book)
    (settlement : RetainedSettlement m recipes root book tip)
    (nominated : nominate book = .ok tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (empty : replacement book.current.active tip.path = []) :
    publishM v book (ticket book tip) s =
      .ok ⟨{book with current := retire ⟨base,book.current.generation,book.current.session⟩},.published,0⟩ s := by
  obtain ⟨prior,common⟩ := settlement.rewind sound nominated cut
  have matched : Matches base tip.path :=
    settlement.matches common (by rw [empty]; simp) prior
  simp only [publishM,nominated,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut,empty,rebuildM,
    Zcash.Chain.Retained.rebuildM]
  apply bind_run
  · apply bind_run
    · rfl
    · rfl
  · simp [finish,settle,Zcash.Chain.Retained.settle,retire,matched]
    rfl

/-- At activation, the one-edge replacement installs the fresh certificate
issued from the actual historical cut. Its one worker return determines
both the published image and the charged progress. -/
theorem publish_activation_replacement {m recipes root paid book tip base x s} {v : Validators IO}
    {post : Ready (modernScope ⟨base,book.current.generation,book.current.session⟩ x) → World → Prop}
    (sound : RetainedBook m recipes root paid book)
    (settlement : RetainedSettlement m recipes root book tip)
    (nominated : nominate book = .ok tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (one : replacement book.current.active tip.path = [x])
    (lane : route base.image = .ok .activation) (empty : x.block.receipts.isEmpty = true)
    (worker : At (v.modern book.current.session (modernScope ⟨base,book.current.generation,book.current.session⟩ x)) s
      (fun r t => ∃ ready, r = .ok ready ∧ post ready t ∧
        SourceStep m (recipes x.rank) base.image.phase book.current.generation x.block.source (.modern ready.after))) :
    At (publishM v book (ticket book tip)) s (fun r t => r.status = .published ∧ r.progress = 1 ∧
      Matches r.book.current.active tip.path ∧
      ∃ (ok : Checked ⟨base,book.current.generation,book.current.session⟩ x)
        (ready : Ready (modernScope ⟨base,book.current.generation,book.current.session⟩ x)),
        r.book.current = install ok ∧ ok.image = extend base.image book.current.generation x.block.source ready ∧
        post ready t) := by
  obtain ⟨prior,common⟩ := settlement.rewind sound nominated cut
  obtain ⟨_,t,ran,ok,ready,rfl,image,fact,successor⟩ :=
    modern_step (v := v) (Or.inl lane) empty worker
  have installed : SourceSpine m recipes root (install ok).active :=
    .next prior rfl (by rw [image]; exact successor)
  have matched := settlement.matches common (by rw [one]; exact sequence_install ok) installed
  refine ⟨⟨{book with current := install ok},.published,1⟩,t,?_,rfl,rfl,matched,ok,ready,rfl,image,fact⟩
  simp only [publishM,nominated,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut,one,rebuildM,
    Zcash.Chain.Retained.rebuildM]
  apply bind_run
  · apply bind_run
    · exact bind_run ran rfl
    · rfl
  · simp [finish,settle,Zcash.Chain.Retained.settle,matched]
    rfl

/-- A generic controller contract with an explicit terminal condition. The
recorded worker instead derives that condition from its source itinerary
and the retained winner before invoking `settle_complete`. -/
theorem publish_complete {v : Validators IO} {book tip key base} {D : Type}
    {need : D → Vector} {permits : Controller → Request → D → Prop}
    {follows : ∀ c x, D → Checked c x → Prop}
    {s demand host} {live : World → Prop} (nomination : nominate book = .ok tip) (ownerEq : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (originals : Prescribed (@install) need permits follows (fun out => Matches out.active tip.path)
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) demand)
    (cover : Covers host demand)
    (deliver : ∀ c x d s, permits c x d → live s → Covers host (need d) → At (checkM v c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ follows c x d ok))
    (liveAt : live s) :
    At (publishM v book key) s (fun r t => live t ∧ r.status = .published ∧ Matches r.book.current.active tip.path ∧
      r.progress = (replacement book.current.active tip.path).length ∧
      r.book.tips = book.tips ∧ r.book.journal = book.journal) := by
  have run := originals.complete (generation := Controller.generation) (n := 0) cover deliver liveAt
  exact (settle_complete (post := fun _ => True) nomination ownerEq cut
    (run.weaken fun _ _ ⟨hl,out,got,matched⟩ => ⟨hl,out,got,matched,trivial⟩)).weaken
      fun _ _ ⟨hl,published,matched,progress,tips,journal,_⟩ => ⟨hl,published,matched,progress,tips,journal⟩

/-- A capacity or provider interruption remains a blocked selection and does
not masquerade as an invalid block. No partial replacement is published,
and ownership advances through the failed occurrence. -/
theorem publish_stopped {v : Validators IO} {book tip key base s t stop}
    (nomination : nominate book = .ok tip) (ownerEq : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (stopped : Stopped Controller.generation (checkM v) (@install)
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) 0 s t stop) :
    publishM v book key s =
      .ok ⟨{book with current := {book.current with generation := stop.issued + 1}},
        classify stop.reason,stop.progress⟩ t := by
  simp only [publishM,nomination,ownerEq,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut,rebuildM]
  apply bind_run
  · apply bind_run stopped.rebuild
    rfl
  · rfl

theorem operational_blocked (reason : String) : classify (.modern (.operational reason)) = .blocked := rfl

theorem provider_blocked (reason : String) : classify (.modern (.provider reason)) = .blocked := rfl

end Selection
end Zcash.Runtime.NU8Capacity
