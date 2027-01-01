import Zcash.Experimental.NU8.Monetary.PublicationSelection
import Zcash.Experimental.NU8.Selection.BatchPublication

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Experimental.NU8.Selection
open Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- The selected opening spines of the actual book, including a checked
candidate not currently eligible. A later policy change can make it eligible
without re-extracting its witnesses. -/
structure SessionMoney {m p} (boundary : Boundary m p) (book : Book) : Prop where
  current : Nonempty (SelectedSpine boundary book.current.session book.current.active)
  tips : ∀ tip ∈ book.tips, Nonempty (SelectedSpine boundary book.current.session tip.path)

theorem SessionMoney.start {m p} {boundary : Boundary m p} {past : Zcash.Chain.Historical.Branch.Controller}
    {session limits} (cut : boundary.base = past.active) :
    SessionMoney boundary (Selection.start past session limits) := by
  have initial : SelectedSpine boundary session ⟨⟨past.active,[]⟩,[]⟩ :=
    cut ▸ .start (.historical (.here boundary))
  refine ⟨⟨initial⟩,?_⟩
  intro t mem
  simp only [Selection.start,List.mem_singleton] at mem
  subst t
  exact ⟨initial⟩

theorem SessionMoney.accounting {m p} {boundary : Boundary m p} {book}
    (money : SessionMoney boundary book) :
    (∃ live, ImageAccounting boundary book.current.active.image live) ∧
    ∀ tip ∈ eligible book, ∃ live, ImageAccounting boundary tip.path.image live := by
  obtain ⟨active⟩ := money.current
  exact ⟨⟨active.tip.1,active.tip.2.accounting⟩,fun tip mem =>
    let ⟨candidate⟩ := money.tips tip (Registry.eligible_iff.mp mem).1
    ⟨candidate.tip.1,candidate.tip.2.accounting⟩⟩

theorem SessionMoney.reframe {m p} {boundary : Boundary m p} {book next}
    (money : SessionMoney boundary book) (current : next.current.active = book.current.active)
    (session : next.current.session = book.current.session) (tips : next.tips = book.tips) :
    SessionMoney boundary next := by
  constructor
  · simpa only [current,session] using money.current
  · simpa only [tips,session] using money.tips

private theorem receive_book {book notice next rank} (ran : Selection.receive book notice = .ok (next,rank)) :
    next.current = book.current ∧ next.tips = book.tips := by
  unfold Selection.receive at ran
  split at ran
  · contradiction
  · split at ran
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj ran)
      cases result : Zcash.Chain.Historical.Selection.register book.journal notice with
      | mk journal ordinal =>
        simp only [Selection.register,result] at eq
        subst next
        exact ⟨rfl,rfl⟩

theorem SessionMoney.receive {m p} {boundary : Boundary m p} {book notice next rank}
    (money : SessionMoney boundary book) (ran : Selection.receive book notice = .ok (next,rank)) :
    SessionMoney boundary next :=
  let ⟨current,tips⟩ := receive_book ran
  money.reframe (congrArg (·.active) current) (congrArg (·.session) current) tips

private theorem detach_book {book next rank} (ran : Selection.detach book rank = .ok next) :
    ∃ tip : Tip, rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok next.current.active ∧
      next.current.session = book.current.session ∧ next.tips = book.tips := by
  cases found : findTip book rank with
  | none => simp [Selection.detach,found,throw] at ran
  | some tip =>
    by_cases active : assess book.journal.limits book.current.active book.current.active = .checked
    · by_cases policy : assess book.journal.limits book.current.active tip.path = .checked
      · by_cases ancestor : cut book.current.active tip.path = tip.path.frames.length
        · cases rewound : rewind book.current.session book.current.generation book.current.active
              (handles book.current.active tip.path) with
          | error e => simp [Selection.detach,found,active,policy,ancestor,rewound,throw] at ran
          | ok base =>
            by_cases same : Matches base tip.path
            · simp [Selection.detach,found,active,policy,ancestor,rewound,same,pure,Except.pure] at ran
              subst next
              exact ⟨tip,rewound,rfl,rfl⟩
            · simp [Selection.detach,found,active,policy,ancestor,rewound,same,bind,Except.bind,throw] at ran
        · simp [Selection.detach,found,active,policy,ancestor,bind,Except.bind,throw] at ran
      · simp [Selection.detach,found,active,policy,bind,Except.bind,throw] at ran
    · simp [Selection.detach,found,active,bind,Except.bind,throw] at ran

/-- Undo uses the spine stored at the actual popped ancestor, not a
contender that happens to have the same header or height. -/
theorem SessionMoney.detach {m p} {boundary : Boundary m p} {book next rank}
    (money : SessionMoney boundary book) (ran : Selection.detach book rank = .ok next) :
    SessionMoney boundary next := by
  obtain ⟨_,rewound,session,tips⟩ := detach_book ran
  obtain ⟨before⟩ := money.current
  exact ⟨by simpa only [session] using before.rewind rewound,by simpa only [session,tips] using money.tips⟩

private theorem complete_session {v : Validators IO} {book key x s t result}
    (ran : completeM v book key x s = .ok result t) : result.1.current.session = book.current.session := by
  unfold completeM at ran
  cases ready : checkedAt book key x with
  | error e => simp only [ready] at ran; cases ran; rfl
  | ok parent =>
    simp only [ready] at ran
    obtain ⟨out,_,_,returned⟩ := returned_bind ran
    cases out <;> cases returned <;> rfl

theorem SessionMoney.complete {m p} {boundary : Boundary m p} {v : Validators IO} {book key x s t result}
    (money : SessionMoney boundary book) (rules : SelectionLaws boundary v [x])
    (ran : completeM v book key x s = .ok result t)
    (safe : ∀ tip ∈ result.1.tips, ¬ TranscriptBad tip.path.image.batch) :
    SessionMoney boundary result.1 := by
  obtain ⟨active,tips⟩ := checkedCandidate rules money.tips ran safe
  have session := complete_session ran
  exact ⟨by simpa only [active,session] using money.current,by simpa only [session] using tips⟩

theorem SessionMoney.completeDeterministic {m p} {boundary : Boundary m p}
    {v : Validators IO} {book key x s t result}
    (money : SessionMoney boundary book) (rules : SelectionLaws boundary v [x])
    (ran : completeM v book key x s = .ok result t)
    (clean : ∀ tip ∈ result.1.tips, tip.path.image.batchEntries = []) :
    SessionMoney boundary result.1 :=
  money.complete rules ran fun tip mem => by
    rw [← tip.path.image.batchEntries_exact,clean tip mem,List.map_nil]
    rintro ⟨_,mem,_⟩
    exact List.not_mem_nil mem

private theorem finish_roster {book : Book} {tip : Tip} {out : Outcome} :
    (finish book tip out).book.tips = book.tips := by
  unfold finish
  split
  · rfl
  · split <;> rfl

private theorem publish_tips {v : Validators IO} {book key s t result}
    (ran : publishM v book key s = .ok result t) : result.book.tips = book.tips := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; rfl
  | ok tip =>
    by_cases own : key = ticket book tip
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨_,_,_,returned⟩ := returned_bind ran
      cases returned
      exact finish_roster
    · simp only [picked,own,↓reduceIte] at ran; cases ran; rfl

private theorem refused_session {v : Validators IO} {book key s t result}
    (ran : publishM v book key s = .ok result t) (failed : result.status ≠ .published) :
    result.book.current.session = book.current.session := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; rfl
  | ok tip =>
    by_cases own : key = ticket book tip
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,_,_,returned⟩ := returned_bind ran
      cases returned
      cases refused : out.failure with
      | some e => simp [finish,refused]
      | none =>
        by_cases same : Matches out.published.active tip.path
        · exact (failed (by simp [finish,refused,same])).elim
        · simp [finish,refused,same]
    · simp only [picked,own,↓reduceIte] at ran; cases ran; rfl

/-- Refusal transports the exact opened active path and roster without
opening any part of the failed private suffix. Its charges are separate. -/
theorem SessionMoney.refuse {m p} {boundary : Boundary m p} {v : Validators IO} {book key s t result}
    (money : SessionMoney boundary book) (ran : publishM v book key s = .ok result t)
    (failed : result.status ≠ .published) : SessionMoney boundary result.book :=
  money.reframe (selectedRefusal ran failed) (refused_session ran failed) (publish_tips ran)

/-- Monetary readback of a published return. `PublicationReplay` identifies
its actual ancestor and original bytes, so it accounts only for the fresh
replacement from that ancestor. -/
def SessionPublicationMoney {m p} (boundary : Boundary m p) (v : Validators IO)
    (book : Book) (key : Ticket) (result : Result) : Prop :=
  ∃ (before : SelectedSpine boundary book.current.session book.current.active)
    (after : SelectedReadback boundary result.book.current.session result.book.current.active),
    PublicationReplay v book key result before after ∧
    ImageAccounting boundary result.book.current.active.image after.live ∧
    ∀ tip ∈ eligible book, ∃ live, ImageAccounting boundary tip.path.image live

/-- The same returned book is ready for the next command. No competitor is
opened by replaying the winner and no inputs of a discarded branch enter
its monetary inventory. -/
theorem SessionMoney.publish {m p} {boundary : Boundary m p} {v : Validators IO} {book key s t result}
    (money : SessionMoney boundary book) (rules : SelectionLaws boundary v (publicationInputs book))
    (ran : publishM v book key s = .ok result t) (success : result.status = .published)
    (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
    SessionMoney boundary result.book ∧ SessionPublicationMoney boundary v book key result := by
  obtain ⟨before⟩ := money.current
  obtain ⟨_,⟨after,replay⟩⟩ := selectedWinner rules before ran success safe
  refine ⟨⟨⟨after.spine⟩,?_⟩,⟨before,after,replay,after.accounting,money.accounting.2⟩⟩
  simpa only [publish_tips ran,replay.session] using money.tips

/-- Empty used rows need no conditional security premise. This criterion
applies to the whole selected ancestry and the contenders, not merely to the
mode of the latest audit command. -/
theorem SessionMoney.publishDeterministic {m p} {boundary : Boundary m p} {v : Validators IO} {book key s t result}
    (money : SessionMoney boundary book) (rules : SelectionLaws boundary v (publicationInputs book))
    (ran : publishM v book key s = .ok result t) (success : result.status = .published)
    (current : result.book.current.active.image.batchEntries = [])
    (contenders : ∀ tip ∈ eligible book, tip.path.image.batchEntries = []) :
    SessionMoney boundary result.book ∧ SessionPublicationMoney boundary v book key result :=
  money.publish rules ran success (by
    rw [LiveBook.entries,current,List.nil_append,List.flatMap_eq_nil_iff.mpr contenders,List.map_nil]
    rintro ⟨_,mem,_⟩
    exact List.not_mem_nil mem)

/-- Deterministic assurance belongs to each installed before-image as well
as the tip. Retiring a ticket or substituting a generation does not revise
any of these images. -/
def DeterministicPath (path : Path) : Prop :=
  path.image.batch = [] ∧ ∀ frame ∈ path.frames, frame.before.batch = []

private theorem DeterministicPath.pop {path base : Path} {session generation key}
    (clean : DeterministicPath path) (ran : Selection.pop session generation path key = .ok base) :
    DeterministicPath base := by
  unfold Selection.pop at ran
  cases frames : path.frames with
  | nil => simp [frames] at ran
  | cons frame tail =>
    simp only [frames] at ran
    split at ran
    · cases ran
      have prior := clean.2
      rw [frames] at prior
      exact ⟨prior frame List.mem_cons_self,fun f mem => prior f (List.mem_cons_of_mem _ mem)⟩
    · contradiction

private theorem DeterministicPath.rewind {path base : Path} {session generation keys}
    (clean : DeterministicPath path) (ran : rewind session generation path keys = .ok base) :
    DeterministicPath base := by
  induction keys generalizing path with
  | nil => cases ran; exact clean
  | cons key more ih =>
    change Zcash.Chain.Retained.rewind (Selection.pop session generation) path (key :: more) = .ok base at ran
    simp only [Zcash.Chain.Retained.rewind] at ran
    split at ran
    · contradiction
    · rename_i next popped
      exact ih (clean.pop popped) ran

private theorem DeterministicPath.entries {path : Path} (clean : DeterministicPath path) :
    path.image.batchEntries = [] := by
  apply List.map_eq_nil_iff.mp
  rw [path.image.batchEntries_exact]
  exact clean.1

/-- A reached modern check in the selected deterministic route emits no
conditional assurance. This law concerns fresh outputs only, not a whole
path's absence of conditional ancestry. -/
def DeterministicChecks (v : Validators IO) : Prop :=
  ∀ {session q} {out : Ready q}, Returned (v.modern session q) (.ok out) → out.batch = []

/-- On the reached modern lane, an individual/strict check adds no
conditional rows; it does not discharge those inherited from its parent. -/
theorem deterministicModern_inherits {v : Validators IO} {c x}
    {ok : Checked c x} (ran : Returned (checkM v c x) (.ok ok))
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (fresh : DeterministicChecks v) :
    (Selection.install ok).active.image.batch = c.active.image.batch := by
  change ok.image.batch = c.active.image.batch
  have observed := observed_edge ran
  generalize ok.image = after at observed ⊢
  cases observed with
  | historical _ old _ =>
    rcases lane with lane | lane <;> rw [old] at lane <;> cases lane
  | modern out _ _ checked =>
    change out.batch ++ c.active.image.batch = _
    rw [fresh checked,List.nil_append]

private theorem DeterministicPath.install {v : Validators IO} {c x} {ok : Checked c x}
    (prior : DeterministicPath c.active) (edge : ObservedEdge v c x ok.image)
    (fresh : DeterministicChecks v) : DeterministicPath (Selection.install ok).active := by
  refine ⟨?_,?_⟩
  · change ok.image.batch = []
    generalize ok.image = after at edge ⊢
    cases edge with
    | historical => rfl
    | modern out _ _ ran =>
      change out.batch ++ c.active.image.batch = []
      rw [fresh ran,prior.1,List.nil_append]
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact prior.1
    · exact prior.2 f earlier

private theorem DeterministicPath.replayed {v : Validators IO} {c xs finish}
    (replay : Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs finish)
    (prior : DeterministicPath c.active) (fresh : DeterministicChecks v) : DeterministicPath finish.active := by
  induction replay with
  | nil => exact prior
  | cons _ edge _ ih => exact ih (prior.install edge fresh)

/-- A later audit is deterministic only at its fresh checks. This predicate
cannot be obtained merely by reading the current mode of an existing book. -/
structure DeterministicBook (book : Book) : Prop where
  current : DeterministicPath book.current.active
  tips : ∀ tip ∈ book.tips, DeterministicPath tip.path

theorem DeterministicBook.start {past : Zcash.Chain.Historical.Branch.Controller} {session limits} :
    DeterministicBook (Selection.start past session limits) := by
  have root : DeterministicPath ⟨⟨past.active,[]⟩,[]⟩ := ⟨rfl,by simp⟩
  refine ⟨root,?_⟩
  intro tip mem
  simp only [Selection.start,List.mem_singleton] at mem
  subst tip
  exact root

theorem DeterministicBook.reframe {book next} (prior : DeterministicBook book)
    (active : next.current.active = book.current.active) (tips : next.tips = book.tips) :
    DeterministicBook next := ⟨active.symm ▸ prior.current, tips.symm ▸ prior.tips⟩

theorem DeterministicBook.receive {book notice next rank} (prior : DeterministicBook book)
    (ran : Selection.receive book notice = .ok (next,rank)) : DeterministicBook next :=
  let ⟨active,tips⟩ := receive_book ran
  prior.reframe (congrArg (·.active) active) tips

theorem DeterministicBook.detach {book next rank} (prior : DeterministicBook book)
    (ran : Selection.detach book rank = .ok next) : DeterministicBook next :=
  let ⟨_,cut,_,tips⟩ := detach_book ran
  ⟨prior.current.rewind cut,tips.symm ▸ prior.tips⟩

theorem DeterministicBook.complete {v : Validators IO} {book key x s t result}
    (prior : DeterministicBook book) (fresh : DeterministicChecks v)
    (ran : completeM v book key x s = .ok result t) : DeterministicBook result.1 := by
  unfold completeM at ran
  cases selected : checkedAt book key x with
  | error e => simp only [selected] at ran; cases ran; exact prior
  | ok parent =>
    simp only [selected] at ran
    obtain ⟨out,_,checked,last⟩ := returned_bind ran
    cases out with
    | error e => cases last; exact prior.reframe rfl rfl
    | ok ready =>
      cases last
      obtain ⟨_,_,_,member,_,_⟩ := Registry.checkedAt_info selected
      refine ⟨prior.current,?_⟩
      intro candidate mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact (prior.tips parent member).install (observed_edge ⟨_,_,checked⟩) fresh
      · exact prior.tips candidate earlier

theorem DeterministicBook.publish {v : Validators IO} {book key s t result}
    (prior : DeterministicBook book) (fresh : DeterministicChecks v)
    (ran : publishM v book key s = .ok result t) : DeterministicBook result.book := by
  by_cases success : result.status = .published
  · obtain ⟨_,_,_,_,_,cut,checked,installed,_,_⟩ := publishIO ran success
    have clean := DeterministicPath.replayed checked (prior.current.rewind cut) fresh
    refine ⟨?_,(publish_tips ran).symm ▸ prior.tips⟩
    rw [installed]
    split <;> exact clean
  · exact prior.reframe (selectedRefusal ran success) (publish_tips ran)

theorem SessionMoney.completeChecked {m p} {boundary : Boundary m p}
    {v : Validators IO} {book key x s t result}
    (money : SessionMoney boundary book) (clean : DeterministicBook book)
    (rules : SelectionLaws boundary v [x]) (fresh : DeterministicChecks v)
    (ran : completeM v book key x s = .ok result t) :
    SessionMoney boundary result.1 ∧ DeterministicBook result.1 :=
  let after := clean.complete fresh ran
  ⟨money.completeDeterministic rules ran (fun tip mem => (after.tips tip mem).entries),after⟩

theorem SessionMoney.publishChecked {m p} {boundary : Boundary m p}
    {v : Validators IO} {book key s t result}
    (money : SessionMoney boundary book) (clean : DeterministicBook book)
    (rules : SelectionLaws boundary v (publicationInputs book)) (fresh : DeterministicChecks v)
    (ran : publishM v book key s = .ok result t) :
    SessionMoney boundary result.book ∧ DeterministicBook result.book ∧
    (result.status = .published → SessionPublicationMoney boundary v book key result) := by
  have after := clean.publish fresh ran
  by_cases success : result.status = .published
  · obtain ⟨kept,publication⟩ := money.publishDeterministic rules ran success after.current.entries
      (fun tip mem => (clean.tips tip (Registry.eligible_iff.mp mem).1).entries)
    exact ⟨kept,after,fun _ => publication⟩
  · exact ⟨money.refuse ran success,after,fun ok => (success ok).elim⟩

end Zcash.Runtime.NU8Capacity.Selection
