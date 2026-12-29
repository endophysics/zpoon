module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Selection.Work
public import Zcash.Experimental.NU8.Selection.ReplayIO
public import Zcash.Experimental.NU8.Selection.Registry
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Experimental.NU8.Selection.Atomic

@[expose] public section

namespace Zcash.Experimental.NU8.Selection.LiveBook

open Zcash.Chain.Historical Acceptance Parallel.SpendBatch
open Zcash.Chain.Historical.Selection (Limits Notice AttemptFor Status)

abbrev World := ST.Internal.Void IO.RealWorld

/-- The sealed result is indexed by the very arguments passed to its validator. -/
inductive Call where
  | historical (session : Nat) (c : Branch.Controller) (x : Branch.Candidate) (ok : Branch.Checked c x)
  | modern (session : Nat) (q : Scope) (ok : Ready q)

def Call.Returns (call : Call) (v : Validators IO) (s t : World) : Prop :=
  match call with
  | .historical session c x ok => v.historical session c x s = .ok (.ok ok) t
  | .modern session q ok => v.modern session q s = .ok (.ok ok) t

def Call.Facts (call : Call) (m : Meaning) (paid : OwnedEntry → Prop) : Prop :=
  match call with
  | .historical _ _ _ ok => Branch.Observed (primitives m).sha (primitives m).blake
      (primitives m).sinsemilla (primitives m).pedersen (Branch.recorded ok)
  | .modern _ q ok => (∀ e ∈ ok.assurance.entries, paid e) ∧
      (¬ TranscriptBad ok.batch → ModernStep m q ok.after)

theorem Call.Facts.paid {m paid session q ok} (h : (Call.modern session q ok).Facts m paid) :
    ∀ e ∈ ok.assurance.entries, paid e := h.1

theorem Call.Facts.source {m paid session q ok} (h : (Call.modern session q ok).Facts m paid) :
    ¬ TranscriptBad ok.batch → ModernStep m q ok.after := h.2

/-- Dispatch and successful serial return are pure around the primitive call,
so the call has the same start and terminal worlds as this check. -/
inductive CheckCall (v : Validators IO) (c : Controller) (x : Request) (s t : World) : Image → Call → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (returned : (Call.historical c.session (historicalParent c) x.block ok).Returns v s t) :
      CheckCall v c x s t ⟨(Branch.install ok).active,[]⟩ (.historical c.session (historicalParent c) x.block ok)
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (returned : (Call.modern c.session (modernScope c x) ok).Returns v s t) :
      CheckCall v c x s t (extend c.active.image c.generation x.block.source ok) (.modern c.session (modernScope c x) ok)

theorem CheckCall.returns {v c x s t i call} (h : CheckCall v c x s t i call) : call.Returns v s t := by
  cases h with
  | historical _ _ returned | modern _ _ _ returned => exact returned

private theorem checkCall {v : Validators IO} {c x s t} {ok : Checked c x}
    (ran : checkM v c x s = .ok (.ok ok) t) :
    ∃ call, CheckCall v c x s t ok.image call := by
  cases lane : route c.active.image with
  | error e => simp only [checkM,lane] at ran; cases ran
  | ok stage =>
    cases stage with
    | historical =>
      simp only [checkM,lane] at ran
      obtain ⟨out,u,checked,after⟩ := returned_bind ran
      cases out with
      | error e => cases after
      | ok ready => cases after; exact ⟨_, .historical ready lane checked⟩
    | activation | modern =>
      by_cases empty : x.block.receipts.isEmpty = true
      · simp only [checkM,lane,empty,↓reduceIte] at ran
        obtain ⟨out,u,checked,after⟩ := returned_bind ran
        cases out with
        | error e => cases after
        | ok ready => cases after; exact ⟨_, .modern ready (by simp [lane]) empty checked⟩
      · simp only [checkM,lane,empty] at ran
        cases ran

/-- Retention stores the facts about the installed occurrence, not a promise
about what a later invocation of this or any other validator would return. -/
inductive EdgeFacts (m : Meaning) (paid : OwnedEntry → Prop) (c : Controller) (x : Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (seen : (Call.historical c.session (historicalParent c) x.block ok).Facts m paid) :
      EdgeFacts m paid c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (seen : (Call.modern c.session (modernScope c x) ok).Facts m paid) :
      EdgeFacts m paid c x (extend c.active.image c.generation x.block.source ok)

theorem CheckCall.facts {m paid v c x s t i call} (h : CheckCall v c x s t i call)
    (seen : call.Facts m paid) : EdgeFacts m paid c x i := by
  cases h with
  | historical ok lane _ => exact .historical ok lane seen
  | modern ok lane empty _ => exact .modern ok lane empty seen

inductive PathHistory (m : Meaning) (root : Branch.Path) (paid : OwnedEntry → Prop) (session : Nat) : Path → Prop
  | start : PathHistory m root paid session ⟨⟨root,[]⟩,[]⟩
  | next {p g x} (prior : PathHistory m root paid session p) (ok : Checked ⟨p,g,session⟩ x)
      (checked : EdgeFacts m paid ⟨p,g,session⟩ x ok.image) : PathHistory m root paid session (install ok).active

private theorem safeSubset {a b : List Observation} (sub : a ⊆ b) (safe : ¬ TranscriptBad b) :
    ¬ TranscriptBad a := fun ⟨o,seen,bad⟩ => safe ⟨o,sub seen,bad⟩

theorem PathHistory.paid {m root paid session p} (h : PathHistory m root paid session p) :
    ∀ e ∈ p.image.batchEntries, paid e := by
  induction h with
  | start => simp [Image.batchEntries]
  | @next p g x _ ok checked ih =>
    change ∀ e ∈ ok.image.batchEntries, paid e
    generalize ok.image = after at checked ⊢
    cases checked with
    | historical old lane seen => simp [Image.batchEntries]
    | modern ready lane empty seen =>
      intro e mem
      rcases List.mem_append.mp mem with fresh | before
      · exact seen.paid e fresh
      · exact ih e before

theorem PathHistory.certified {m root paid session p} (h : PathHistory m root paid session p)
    (base : Branch.Certified (primitives m) root) (safe : ¬ TranscriptBad p.image.batch) :
    Certified m root p.image := by
  induction h with
  | start => exact Certified.initial base
  | @next p g x _ ok checked ih =>
    change ¬ TranscriptBad ok.image.batch at safe
    change Certified m root ok.image
    generalize ok.image = after at checked safe ⊢
    cases checked with
    | historical old lane seen =>
      have empty : p.image.recent = [] := (route_old lane).1
      exact (advanceHistorical (ih (by simpa only [Image.batch,empty] using safe)) lane seen).1
    | modern ready lane empty seen =>
      have before := ih (safeSubset (fun _ found => List.mem_append_right _ found) safe)
      exact (advanceModern (x := x) before lane (seen.source
        (safeSubset (fun _ found => List.mem_append_left _ found) safe))).1

theorem PathHistory.inputs {m root paid session p} (h : PathHistory m root paid session p) :
    imageInputs p.image = Zcash.Chain.Historical.Selection.originals root ++ (sequence p).map Prod.snd := by
  induction h with
  | start => simp [imageInputs,sequence]
  | @next p g x _ ok checked ih =>
    have one : imageInputs ok.image = imageInputs p.image ++ [x.block.source] := by
      generalize ok.image = after at checked ⊢
      cases checked with
      | historical old lane seen =>
        have empty : p.image.recent = [] := (route_old lane).1
        simp [imageInputs,Zcash.Chain.Historical.Selection.originals,Branch.install,historicalParent,empty]
      | modern ready lane empty seen => simp [imageInputs,extend]
    simp only [sequence,install,before,List.reverse_cons,List.map_append,List.map_singleton,one]
    unfold sequence at ih
    rw [ih,List.append_assoc]

theorem PathHistory.rewind {m root paid session tip keys base generation}
    (h : PathHistory m root paid session tip)
    (success : Selection.rewind session generation tip keys = .ok base) :
    PathHistory m root paid session base ∧ base.frames = tip.frames.drop keys.length := by
  induction keys generalizing tip with
  | nil =>
    simp only [Selection.rewind, Zcash.Chain.Retained.rewind, Except.ok.injEq] at success
    subst tip
    exact ⟨h, rfl⟩
  | cons key rest ih =>
    cases h with
    | start => simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop] at success
    | @next p g x prior ok checked =>
      by_cases good : g < generation ∧ x.rank = key
      · have tail : Selection.rewind session generation p rest = .ok base := by
          simpa [Selection.rewind, Zcash.Chain.Retained.rewind, pop, install, before, good] using success
        obtain ⟨valid, frames⟩ := ih prior tail
        exact ⟨valid, by simpa [install] using frames⟩
      · simp [Selection.rewind, Zcash.Chain.Retained.rewind, pop, install, before, good] at success

structure Occurrence where
  call : Call
  start : World
  finish : World

/-- A chronological decomposition of one successful replay. Each validator
call starts at the preceding return world, not at an arbitrary IO world. -/
inductive ReplayCalls (v : Validators IO) : Controller → List Request → Controller → World → World → List Occurrence → Prop
  | nil : ReplayCalls v c [] c s s []
  | cons {c x xs child s u t call calls} (ok : Checked c x)
      (reached : CheckCall v c x s u ok.image call)
      (rest : ReplayCalls v (install ok) xs child u t calls) :
      ReplayCalls v c (x :: xs) child s t (⟨call,s,u⟩ :: calls)

theorem ReplayCalls.returns {v c xs next s t calls hit} (h : ReplayCalls v c xs next s t calls)
    (mem : hit ∈ calls) : hit.call.Returns v hit.start hit.finish := by
  induction h with
  | nil => simp at mem
  | cons _ reached _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact reached.returns
    · exact ih tail

private theorem rebuildCalls {v : Validators IO} {c n xs next s t}
    (run : rebuildM v c n xs s = .ok (.ok next) t) : ∃ calls, ReplayCalls v c xs next s t calls := by
  induction xs generalizing c n s t next with
  | nil => simp only [rebuildM,Zcash.Chain.Retained.rebuildM] at run; cases run; exact ⟨[], .nil⟩
  | cons x xs ih =>
    rw [rebuildM,Zcash.Chain.Retained.rebuildM] at run
    obtain ⟨step,u,checked,rest⟩ := returned_bind run
    cases step with
    | error e => cases rest
    | ok ready =>
      obtain ⟨call,hit⟩ := checkCall checked
      obtain ⟨tail,replay⟩ := ih rest
      exact ⟨_, .cons ready hit replay⟩

theorem ReplayCalls.retain {m root paid v c xs next s t calls}
    (h : ReplayCalls v c xs next s t calls) (initial : PathHistory m root paid c.session c.active)
    (law : ∀ hit ∈ calls, hit.call.Facts m paid) : PathHistory m root paid c.session next.active := by
  induction h with
  | nil => exact initial
  | @cons c x xs child s u t call calls ok reached rest ih =>
    have new : PathHistory m root paid c.session (install ok).active :=
      .next initial ok (reached.facts (law _ List.mem_cons_self))
    exact ih new (fun hit mem => law hit (List.mem_cons_of_mem _ mem))

theorem ReplayCalls.session {v c xs next s t calls} (h : ReplayCalls v c xs next s t calls) :
    next.session = c.session := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- Membership in the successful check of this exact completion. -/
def CompleteCall (v : Validators IO) (book : Book) (key : Owner) (x : Request) (s t : World)
    (call : Call) (u w : World) : Prop :=
  ∃ (parent : Tip) (ok : Checked (parentAt book parent) x), checkedAt book key x = .ok parent ∧
    checkM v (parentAt book parent) x s = .ok (.ok ok) t ∧ u = s ∧ w = t ∧
    CheckCall v (parentAt book parent) x u w ok.image call

theorem CompleteCall.returns {v book key x s t call u w} (h : CompleteCall v book key x s t call u w) :
    call.Returns v u w := by
  obtain ⟨_,_,_,_,_,_,hit⟩ := h
  exact hit.returns

/-- Membership in the actual replay started by this ticket. Nomination,
rewind, and settlement do not themselves invoke a primitive validator. -/
def PublishCall (v : Validators IO) (book : Book) (key : Ticket) (s t : World)
    (call : Call) (u w : World) : Prop :=
  ∃ tip base next calls, nominate book = .ok tip ∧ key = ticket book tip ∧
    rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base ∧
    ReplayCalls v ⟨base,book.current.generation,book.current.session⟩
      (replacement book.current.active tip.path) next s t calls ∧ (⟨call,u,w⟩ : Occurrence) ∈ calls

theorem PublishCall.returns {v book key s t call u w} (h : PublishCall v book key s t call u w) :
    call.Returns v u w := by
  obtain ⟨_,_,_,_,_,_,_,replay,mem⟩ := h
  exact replay.returns mem

private theorem switchCalls {v : Validators IO} {c keys xs out s t}
    (ran : switchM v c keys xs s = .ok out t) (success : out.failure = none) :
    ∃ base next calls, rewind c.session c.generation c.active keys = .ok base ∧
      ReplayCalls v ⟨base,c.generation,c.session⟩ xs next s t calls ∧
      out.published = (if xs.isEmpty then retire next else next) := by
  unfold switchM Zcash.Chain.Retained.switchM at ran
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp only [cut] at ran; cases ran; cases success
  | ok base =>
    simp only [cut] at ran
    obtain ⟨outcome,u,replayed,settled⟩ := returned_bind ran
    cases outcome with
    | error e => cases settled; cases success
    | ok next =>
      obtain ⟨calls,trace⟩ := rebuildCalls
        (show rebuildM v ⟨base,c.generation,c.session⟩ 0 xs s = .ok (.ok next) u from replayed)
      cases settled
      exact ⟨base,next,calls,rfl,trace,by cases xs <;> rfl⟩

structure Sound (m : Meaning) (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) : Prop where
  journal : Zcash.Chain.Historical.Selection.Registry (primitives m) root book.journal
  current : PathHistory m root paid book.current.session book.current.active
  rootMember : (⟨0,⟨⟨root,[]⟩,[]⟩⟩ : Tip) ∈ book.tips
  valid : ∀ tip ∈ book.tips, PathHistory m root paid book.current.session tip.path
  unique : ∀ a ∈ book.tips, ∀ b ∈ book.tips, a.rank = b.rank → a = b
  origin : ∀ tip ∈ book.tips, tip.rank ≠ 0 → ∃ n parent,
    (tip.rank,n) ∈ book.journal.notices ∧ parent ∈ book.tips ∧ parent.rank = n.parent ∧
    ∃ (g : Nat) (x : Request) (ok : Checked ⟨parent.path,g,book.current.session⟩ x),
      x.rank = tip.rank ∧ AttemptFor n x.block.source ∧
      EdgeFacts m paid ⟨parent.path,g,book.current.session⟩ x ok.image ∧ tip.path = (install ok).active

private theorem Sound.withCurrent {m root paid book next} (h : Sound m root paid book)
    (journalTips : next.journal.tips = book.journal.tips) (notices : next.journal.notices = book.journal.notices)
    (tips : next.tips = book.tips) (session : next.current.session = book.current.session)
    (current : PathHistory m root paid book.current.session next.current.active) : Sound m root paid next := by
  refine ⟨h.journal.sameTips journalTips notices, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [session]
  · simpa only [tips] using h.rootMember
  · simpa only [tips,session] using h.valid
  · simpa only [tips] using h.unique
  · rw [session]
    simpa only [tips,notices] using h.origin

/-- Changing only ownership generation, revision, or policy does not alter
any retained validation evidence. -/
theorem Sound.reframe {m root paid book next} (h : Sound m root paid book)
    (journalTips : next.journal.tips = book.journal.tips) (notices : next.journal.notices = book.journal.notices)
    (tips : next.tips = book.tips) (session : next.current.session = book.current.session)
    (active : next.current.active = book.current.active) : Sound m root paid next :=
  h.withCurrent journalTips notices tips session (active ▸ h.current)

theorem sound_start {m paid} {past : Branch.Controller} (session : Nat) (limits : Limits)
    (history : Branch.Certified (primitives m) past.active) : Sound m past.active paid (start past session limits) := by
  refine ⟨Zcash.Chain.Historical.Selection.registry_start (primitives m) past limits history,.start,?_,?_,?_,?_⟩
  · simp [start]
  · intro tip mem
    simp only [start,List.mem_singleton] at mem
    subst tip
    exact .start
  · simp [start]
  · simp [start]

theorem Sound.configure {m root paid book} (h : Sound m root paid book) (limits : Limits) :
    Sound m root paid (Selection.configure book limits) := h.reframe rfl rfl rfl rfl rfl

theorem Sound.register {m root paid book} (h : Sound m root paid book) (n : Notice) :
    Sound m root paid (Selection.register book n).1 := by
  have keep := Zcash.Chain.Historical.Selection.register_keeps book.journal n
  have journal := Zcash.Chain.Historical.Selection.registry_register h.journal n
  cases eq : Zcash.Chain.Historical.Selection.register book.journal n with
  | mk next rank =>
    simp only [eq] at keep journal
    simp only [Selection.register,eq]
    refine ⟨journal,h.current,h.rootMember,h.valid,h.unique,?_⟩
    intro tip mem nonzero
    obtain ⟨n,parent,notice,known,rank,g,x,ok,r,attempt,checked,path⟩ := h.origin tip mem nonzero
    exact ⟨n,parent,keep.2 _ notice,known,rank,g,x,ok,r,attempt,checked,path⟩

theorem Sound.receive {m root paid book n next rank} (h : Sound m root paid book)
    (result : Selection.receive book n = .ok (next,rank)) : Sound m root paid next := by
  unfold Selection.receive at result
  split at result
  · contradiction
  · split at result
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj result)
      simpa only [eq] using h.register n

theorem Sound.first_of_tip {m root paid book tip} (h : Sound m root paid book)
    (mem : tip ∈ book.tips) (nonzero : tip.rank ≠ 0) :
    ∃ n, (tip.rank,n) ∈ book.journal.notices ∧
      Zcash.Chain.Historical.Selection.first book.journal n = some tip.rank := by
  obtain ⟨n,_,notice,_⟩ := h.origin tip mem nonzero
  exact ⟨n,notice,h.journal.first_of_notice notice⟩

theorem completeIO {m root paid book} {v : Validators IO} {key x s t result} (h : Sound m root paid book)
    (ran : completeM v book key x s = .ok result t)
    (law : ∀ call u w, CompleteCall v book key x s t call u w → call.Facts m paid) :
    Sound m root paid result.1 := by
  unfold completeM at ran
  cases ready : checkedAt book key x with
  | error e => simp only [ready] at ran; cases ran; exact h
  | ok parent =>
    simp only [ready] at ran
    obtain ⟨out,u,checked,returned⟩ := returned_bind ran
    cases out with
    | error e => cases returned; exact h.reframe rfl rfl rfl rfl rfl
    | ok ok =>
      cases returned
      obtain ⟨fresh,n,notice,mem,parentRank,attempt⟩ := Registry.checkedAt_info ready
      obtain ⟨call,hit⟩ := checkCall checked
      have facts := hit.facts (law call s _ ⟨parent,ok,ready,checked,rfl,rfl,hit⟩)
      refine ⟨h.journal.sameTips rfl rfl,h.current,by simp [h.rootMember],?_,?_,?_⟩
      · intro tip found
        rcases List.mem_cons.mp found with rfl | old
        · exact .next (h.valid parent mem) ok facts
        · exact h.valid tip old
      · intro a ha b hb eq
        rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact (fresh b hb eq.symm).elim
        · exact (fresh a ha eq).elim
        · exact h.unique a ha b hb eq
      · intro tip found nz
        rcases List.mem_cons.mp found with rfl | old
        · exact ⟨n,parent,notice,by simp [mem],parentRank,book.current.generation,x,ok,rfl,attempt,facts,rfl⟩
        · obtain ⟨n',parent',notice',mem',parentRank',g,y,cert,yr,attempt',checked',path⟩ := h.origin tip old nz
          exact ⟨n',parent',notice',by simp [mem'],parentRank',g,y,cert,yr,attempt',checked',path⟩

theorem Sound.detach {m root paid book next rank} (h : Sound m root paid book)
    (result : Selection.detach book rank = .ok next) : Sound m root paid next := by
  cases found : findTip book rank with
  | none => simp [Selection.detach,found,throw] at result
  | some tip =>
    by_cases active : assess book.journal.limits book.current.active book.current.active = .checked
    · by_cases policy : assess book.journal.limits book.current.active tip.path = .checked
      · by_cases ancestor : cut book.current.active tip.path = tip.path.frames.length
        · cases cutResult : rewind book.current.session book.current.generation book.current.active
              (handles book.current.active tip.path) with
          | error e => simp [Selection.detach,found,active,policy,ancestor,cutResult,throw] at result
          | ok base =>
            by_cases same : Matches base tip.path
            · simp [Selection.detach,found,active,policy,ancestor,cutResult,same,pure,Except.pure] at result
              subst next
              exact h.withCurrent rfl rfl rfl rfl (h.current.rewind cutResult).1
            · simp [Selection.detach,found,active,policy,ancestor,cutResult,same,bind,Except.bind,throw] at result
        · simp [Selection.detach,found,active,policy,ancestor,bind,Except.bind,throw] at result
      · simp [Selection.detach,found,active,policy,bind,Except.bind,throw] at result
    · simp [Selection.detach,found,active,bind,Except.bind,throw] at result

/-- Only the returned active path and the actual eligible contender set can
influence this publication. Preserve multiplicity and original evidence. -/
def entries (book : Book) (result : Result) : List OwnedEntry :=
  result.book.current.active.image.batchEntries ++ (eligible book).flatMap (·.path.image.batchEntries)

def Authorized (m : Meaning) (root : Branch.Path) (book : Book) (key : Ticket) (result : Result) : Prop :=
  ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
    imageInputs result.book.current.active.image = imageInputs tip.path.image ∧
    Certified m root result.book.current.active.image ∧ ∀ t ∈ eligible book, Certified m root t.path.image

private theorem publicationFacts {m root paid book key result tip} (h : Sound m root paid book)
    (after : Sound m root paid result.book) (selected : winner book = some tip)
    (keyEq : key = ticket book tip) (agreement : Matches result.book.current.active tip.path) :
    (∀ e ∈ entries book result, paid e) ∧
      (¬ TranscriptBad ((entries book result).map OwnedEntry.observation) → Authorized m root book key result) := by
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with current | contenders
    · exact after.current.paid e current
    · obtain ⟨t,member,found⟩ := List.mem_flatMap.mp contenders
      exact (h.valid t (Registry.eligible_iff.mp member).1).paid e found
  · intro safe
    have noBad {i : Image} (sub : i.batchEntries ⊆ entries book result) : ¬ TranscriptBad i.batch := by
      rw [← i.batchEntries_exact]
      exact safeSubset (fun _ mem => by
        obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
        exact List.mem_map_of_mem (sub found)) safe
    have cert t (member : t ∈ eligible book) : Certified m root t.path.image :=
      (h.valid t (Registry.eligible_iff.mp member).1).certified h.journal.rootHistory
        (noBad fun _ found => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,member,found⟩))
    have best := Zcash.Chain.Historical.Selection.choose_best
      (work := score) (rank := Tip.rank) (xs := eligible book) selected
    obtain ⟨mem,allowed⟩ := Registry.eligible_iff.mp best.1
    have greatest : Greatest (roster book) tip := by
      refine ⟨mem,allowed,score tip,(cert tip best.1).total,?_⟩
      intro other known policy work total
      have member := Registry.eligible_iff.mpr ⟨known,policy⟩
      rw [SourceTotal.unique total (cert other member).total]
      exact best.2 other member
    refine ⟨tip,greatest,keyEq,agreement,?_,after.current.certified h.journal.rootHistory
      (noBad fun _ found => List.mem_append_left _ found),cert⟩
    rw [after.current.inputs,(h.valid tip mem).inputs,agreement.1]

/-- Propagate the exact retained history through the actual IO result. The
law is used only for reached successes on the published replay, and never
for retained ancestors or checks that did not publish. -/
theorem publishIO {m root paid book} {v : Validators IO} {key s t result} (h : Sound m root paid book)
    (ran : publishM v book key s = .ok result t)
    (law : ∀ call u w, PublishCall v book key s t call u w → call.Facts m paid) :
    Sound m root paid result.book ∧
      (result.status = .published → (∀ e ∈ entries book result, paid e) ∧
        (¬ TranscriptBad ((entries book result).map OwnedEntry.observation) → Authorized m root book key result)) := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; exact ⟨h,fun impossible => nomatch impossible⟩
  | ok tip =>
    by_cases own : key = ticket book tip
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      by_cases success : (finish book tip out).status = .published
      · obtain ⟨failure,matched,bookEq⟩ := Atomic.finish_success success
        obtain ⟨base,next,calls,cut,replayed,installed⟩ := switchCalls switched failure
        have path := replayed.retain (h.current.rewind cut).1 fun hit mem =>
          law hit.call hit.start hit.finish ⟨tip,base,next,calls,picked,own,cut,replayed,mem⟩
        have current := (congrArg Book.current bookEq).trans installed
        have active : (finish book tip out).book.current.active = next.active := by rw [current]; split <;> rfl
        have session : (finish book tip out).book.current.session = book.current.session := by
          rw [current]; split <;> exact replayed.session
        have tipEq := congrArg Book.tips bookEq
        have live := h.withCurrent (congrArg (·.journal.tips) bookEq) (congrArg (·.journal.notices) bookEq)
          tipEq session (active ▸ path)
        exact ⟨live,fun _ => publicationFacts h live (Registry.nomination picked).1 own
          (by simpa only [congrArg Book.current bookEq] using matched)⟩
      · refine ⟨?_,fun published => (success published).elim⟩
        cases failed : out.failure with
        | some e =>
          simpa only [finish,failed] using
            (h.reframe (next := {book with current := {book.current with generation := out.published.generation}})
              rfl rfl rfl rfl rfl)
        | none =>
          by_cases same : Matches out.published.active tip.path
          · exact (success (by simp [finish,failed,same])).elim
          · simpa only [finish,failed,same,↓reduceIte] using
              (h.reframe (next := {book with current := {book.current with generation := out.published.generation}})
                rfl rfl rfl rfl rfl)
    · simp only [picked,own,↓reduceIte] at ran
      cases ran
      exact ⟨h,fun impossible => nomatch impossible⟩

end Zcash.Experimental.NU8.Selection.LiveBook
