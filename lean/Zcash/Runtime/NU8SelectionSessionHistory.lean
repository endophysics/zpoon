module

public import Zcash.Runtime.NU8SelectionSessionSource
import all Zcash.Runtime.NU8CapacityOrigins
import all Zcash.Experimental.NU8.Selection.Path
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)
open Zcash.Chain.Historical.Selection (Notice)

/-- The append-only journal remembers only immutable reception keys. A
source cut may use local authorization without native receipt certification. -/
structure SelectorHistory (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : OwnedEntry → Prop) (book : Book) : Prop where
  retained : RetainedBook m recipes root paid book
  numbered : ∀ r n, (r,n) ∈ book.journal.notices → r ≤ book.journal.notices.length
  originals : RegisteredInputs book 0 (sequence book.current.active)

namespace SelectorHistory

private theorem registeredInto {book next : Book} {parent xs}
    (prior : RegisteredInputs book parent xs)
    (notices : book.journal.notices ⊆ next.journal.notices) (tips : book.tips ⊆ next.tips) :
    RegisteredInputs next parent xs := by
  induction prior with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨n,t,top,seen,parent,raw,tip,rank,request,source⟩ := head
    exact .cons ⟨n,t,top,notices seen,parent,raw,tips tip,rank,request,source⟩ ih

private theorem reframe {m recipes root paid book next} (prior : SelectorHistory m recipes root paid book)
    (notices : next.journal.notices = book.journal.notices) (tips : next.tips = book.tips)
    (session : next.current.session = book.current.session) (active : next.current.active = book.current.active) :
    SelectorHistory m recipes root paid next := by
  obtain ⟨h,numbers,originals⟩ := prior
  refine ⟨⟨h.rootHistory,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact ⟨by simpa only [notices] using h.journal.rankUnique,by simpa only [notices] using h.journal.keyUnique,
      by simpa only [notices] using h.journal.ranksNodup,by simpa only [notices] using h.journal.keysNodup⟩
  · simpa only [active,session] using h.current
  · simpa only [tips] using h.rootMember
  · simpa only [tips,session] using h.valid
  · simpa only [tips] using h.unique
  · rw [session]
    simpa only [notices,tips] using h.origin
  · simpa only [notices] using numbers
  · rw [active]
    exact registeredInto originals (by rw [notices]) (by rw [tips])

theorem started {m mode setup lines replay} (recipes : SourcePlan) (paid : OwnedEntry → Prop)
    (session : Nat) (limits : Chain.Historical.Selection.Limits)
    (checked : HistoricalReplay m mode setup lines replay) :
    SelectorHistory m recipes replay.controller.active paid (start replay.controller session limits) := by
  refine ⟨RetainedBook.started recipes paid session limits checked,?_,.nil⟩
  simp [start,Chain.Historical.Selection.start]

theorem configure {m recipes root paid book} (prior : SelectorHistory m recipes root paid book)
    (limits : Chain.Historical.Selection.Limits) : SelectorHistory m recipes root paid (Selection.configure book limits) :=
  prior.reframe rfl rfl rfl rfl

theorem attempted {m recipes root paid book} (prior : SelectorHistory m recipes root paid book) :
    SelectorHistory m recipes root paid (Selection.attempted book) :=
  prior.reframe rfl rfl rfl rfl

theorem retireTo {m recipes root paid book} (prior : SelectorHistory m recipes root paid book) (n : Nat) :
    SelectorHistory m recipes root paid {book with current := {book.current with generation := n}} :=
  prior.reframe rfl rfl rfl rfl

private theorem absentKey {book : Chain.Historical.Selection.Book} {n other : Notice} {rank : Nat}
    (absent : Chain.Historical.Selection.first book n = none) (seen : (rank,other) ∈ book.notices) :
    other.key ≠ n.key := by
  intro same
  have found : (book.notices.find? fun item => decide (item.2.key = n.key)).isSome :=
    List.find?_isSome.mpr ⟨(rank,other),seen,by simp [same]⟩
  unfold Chain.Historical.Selection.first at absent
  cases h : book.notices.find? (fun item => decide (item.2.key = n.key)) with
  | none => simp [h] at found
  | some _ => simp [h] at absent

private theorem selectorRegister {m recipes root paid book} (prior : SelectorHistory m recipes root paid book)
    (notice : Notice) : SelectorHistory m recipes root paid (Zcash.Experimental.NU8.Selection.register book notice).1 := by
  cases absent : Chain.Historical.Selection.first book.journal notice with
  | some rank => simpa only [Zcash.Experimental.NU8.Selection.register,Chain.Historical.Selection.register,absent] using prior
  | none =>
    simp only [Zcash.Experimental.NU8.Selection.register,Chain.Historical.Selection.register,absent]
    obtain ⟨h,numbered,originals⟩ := prior
    refine ⟨⟨h.rootHistory,⟨?_,?_,?_,?_⟩,h.current,h.rootMember,h.valid,h.unique,?_⟩,?_,?_⟩
    · intro r a b ma mb
      simp only [List.mem_cons,Prod.mk.injEq] at ma mb
      rcases ma with ⟨ra,ha⟩ | ma <;> rcases mb with ⟨rb,hb⟩ | mb
      · exact ha.trans hb.symm
      · have tooHigh := numbered r b mb; omega
      · have tooHigh := numbered r a ma; omega
      · exact h.journal.rankUnique r a b ma mb
    · intro r a q b ma mb same
      simp only [List.mem_cons,Prod.mk.injEq] at ma mb
      rcases ma with ⟨ra,ha⟩ | ma <;> rcases mb with ⟨rb,hb⟩ | mb
      · exact ra.trans rb.symm
      · subst a; exact (absentKey absent mb same.symm).elim
      · subst b; exact (absentKey absent ma same).elim
      · exact h.journal.keyUnique r a q b ma mb same
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,h.journal.ranksNodup⟩
      intro present
      obtain ⟨⟨r,n⟩,seen,eq⟩ := List.mem_map.mp present
      have bound := numbered r n seen
      simp only at eq
      omega
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,h.journal.keysNodup⟩
      intro present
      obtain ⟨⟨r,n⟩,seen,eq⟩ := List.mem_map.mp present
      exact absentKey absent seen eq
    · intro tip mem nz
      obtain ⟨n,parent,seen,known,rank,g,x,ok,ordinal,source,path⟩ := h.origin tip mem nz
      exact ⟨n,parent,List.mem_cons_of_mem _ seen,known,rank,g,x,ok,ordinal,source,path⟩
    · intro rank n seen
      rcases List.mem_cons.mp seen with h | h
      · exact (congrArg Prod.fst h).trans_le (Nat.le_refl _)
      · exact Nat.le_succ_of_le (numbered rank n h)
    · exact registeredInto originals (fun _ seen => List.mem_cons_of_mem _ seen) (fun _ seen => seen)

theorem receive {m recipes root paid book next notice rank} (prior : SelectorHistory m recipes root paid book)
    (received : Zcash.Experimental.NU8.Selection.receive book notice = .ok (next,rank)) :
    SelectorHistory m recipes root paid next := by
  unfold Zcash.Experimental.NU8.Selection.receive at received
  split at received
  · contradiction
  · split at received
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj received)
      simpa only [eq] using prior.selectorRegister notice

private theorem checked {m recipes root paid book key x parent} {ok : Checked (parentAt book parent) x}
    (prior : SelectorHistory m recipes root paid book)
    (registry : checkedAt book key x = .ok parent)
    (source : SelectorEdgeOutcome m recipes root paid (.ok ok)) :
    SelectorHistory m recipes root paid {Selection.attempted book with tips := ⟨x.rank,(install ok).active⟩ :: book.tips} := by
  obtain ⟨h,numbered,originals⟩ := prior
  obtain ⟨fresh,n,notice,mem,parentRank,attempt⟩ := Registry.checkedAt_info registry
  refine ⟨⟨h.rootHistory,⟨h.journal.rankUnique,h.journal.keyUnique,h.journal.ranksNodup,h.journal.keysNodup⟩,
    h.current,List.mem_cons_of_mem _ h.rootMember,?_,?_,?_⟩,numbered,?_⟩
  · intro tip found
    rcases List.mem_cons.mp found with rfl | earlier
    · exact source (h.valid parent mem)
    · exact h.valid tip earlier
  · intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact (fresh b hb eq.symm).elim
    · exact (fresh a ha eq).elim
    · exact h.unique a ha b hb eq
  · intro tip found nz
    rcases List.mem_cons.mp found with rfl | earlier
    · exact ⟨n,parent,notice,List.mem_cons_of_mem _ mem,parentRank,book.current.generation,x,ok,rfl,attempt,rfl⟩
    · obtain ⟨n',parent',seen,known,rank,g,y,cert,yr,attempt',path⟩ := h.origin tip earlier nz
      exact ⟨n',parent',seen,List.mem_cons_of_mem _ known,rank,g,y,cert,yr,attempt',path⟩
  · exact registeredInto originals (fun _ seen => seen) (fun _ seen => List.mem_cons_of_mem _ seen)

/-- Preserve source history across a contender check. Neither the child nor
its membership in the new book is supplied before the source check. -/
theorem complete {e m recipes deterministic live host paid book key x budget s root}
    {effects : NU8AttemptCapacity.Effects e.providers live}
    (prior : SelectorHistory m recipes root paid book)
    (source : SelectorCompletionSupply e m recipes deterministic effects host paid book key x budget s)
    (initial : live s) : At (completeM (e.validators (book.current.generation + budget)) book key x) s
      (fun r t => live t ∧ SelectorHistory m recipes root paid r.1 ∧
        SelectorCompletionOutcome e m recipes root paid book key x budget s t r) := by
  unfold completeM
  cases registry : checkedAt book key x with
  | error status => exact At.pure ⟨initial,prior,.registry status registry rfl⟩
  | ok parent =>
    obtain ⟨price,covered,supplied⟩ := source parent registry
    obtain ⟨r,t,ran,alive,landed⟩ := supplied.run (root := root) covered initial
    cases r with
    | error reason => exact ⟨_,t,bind_run ran rfl,alive,prior.attempted,.refused parent reason registry ran⟩
    | ok ok =>
      obtain ⟨_,_,_,member,_,_⟩ := Registry.checkedAt_info registry
      exact ⟨_,t,bind_run ran rfl,alive,prior.checked registry landed,
        .checked parent ok registry ran (landed (prior.retained.valid parent member))⟩

private theorem withCurrent {m recipes root paid book next} (prior : SelectorHistory m recipes root paid book)
    (journal : next.journal = book.journal) (tips : next.tips = book.tips)
    (session : next.current.session = book.current.session)
    (source : RetainedPath m recipes root paid next.current.session next.current.active)
    (originals : RegisteredInputs next 0 (sequence next.current.active)) :
    SelectorHistory m recipes root paid next := by
  obtain ⟨h,numbers,_⟩ := prior
  refine ⟨⟨h.rootHistory,journal.symm ▸ h.journal,source,?_,?_,?_,?_⟩,?_,originals⟩
  · simpa only [tips] using h.rootMember
  · simpa only [tips,session] using h.valid
  · simpa only [tips] using h.unique
  · rw [session]
    simpa only [journal,tips] using h.origin
  · simpa only [journal] using numbers

theorem detach {m recipes root paid book next rank} (prior : SelectorHistory m recipes root paid book)
    (detached : Zcash.Experimental.NU8.Selection.detach book rank = .ok next) : SelectorHistory m recipes root paid next := by
  cases tip : findTip book rank with
  | none => simp [Zcash.Experimental.NU8.Selection.detach,tip,throw] at detached
  | some chosen =>
    by_cases active : assess book.journal.limits book.current.active book.current.active = .checked
    · by_cases policy : assess book.journal.limits book.current.active chosen.path = .checked
      · by_cases ancestor : cut book.current.active chosen.path = chosen.path.frames.length
        · cases cutRun : rewind book.current.session book.current.generation book.current.active
            (handles book.current.active chosen.path) with
          | error reason =>
            simp [Zcash.Experimental.NU8.Selection.detach,tip,active,policy,ancestor,cutRun,throw] at detached
          | ok base =>
            by_cases agrees : Matches base chosen.path
            · simp [Zcash.Experimental.NU8.Selection.detach,tip,active,policy,ancestor,cutRun,agrees,pure,Except.pure] at detached
              subst next
              have source := prior.retained.current.selectorRewind cutRun
              have frames := (prior.retained.current.spine.rewind cutRun).2
              have originals : sequence base =
                  (sequence book.current.active).take (book.current.active.frames.length -
                    (handles book.current.active chosen.path).length) := by
                unfold Zcash.Experimental.NU8.Selection.sequence
                rw [frames,List.reverse_drop,List.map_take]
              refine prior.withCurrent rfl rfl rfl source ?_
              change RegisteredInputs _ 0 (sequence base)
              rw [originals]
              exact registeredInto (prior.originals.take _) (fun _ seen => seen) (fun _ seen => seen)
            · simp [Zcash.Experimental.NU8.Selection.detach,tip,active,policy,ancestor,cutRun,agrees,throw] at detached
        · simp [Zcash.Experimental.NU8.Selection.detach,tip,active,policy,ancestor,bind,Except.bind,throw] at detached
      · simp [Zcash.Experimental.NU8.Selection.detach,tip,active,policy,bind,Except.bind,throw] at detached
    · simp [Zcash.Experimental.NU8.Selection.detach,tip,active,bind,Except.bind,throw] at detached

theorem publication {e m recipes root paid book key budget s t result}
    (prior : SelectorHistory m recipes root paid book)
    (out : SelectorPublicationOutcome e m recipes root paid book key budget s t result) :
    SelectorHistory m recipes root paid result.book := by
  cases out with
  | stale same _ => subst result; exact prior
  | stopped _ _ _ _ _ _ _ same => subst result; exact prior.reframe rfl rfl rfl rfl
  | published _ _ _ _ _ _ _ source originals tips journal session _ _ =>
    exact prior.withCurrent journal tips session source originals

/-- The selected individual/strict source path can discharge payment by
proving there are no conditional rows. Neither the active path nor any
eligible contender then needs a batch bad-event exclusion. -/
theorem unbatched {m recipes root book}
    (prior : SelectorHistory m recipes root (fun _ => False) book) :
    book.current.active.image.batchEntries = [] ∧
      ∀ tip ∈ eligible book, tip.path.image.batchEntries = [] := by
  constructor
  · exact List.eq_nil_iff_forall_not_mem.mpr prior.retained.current.paid
  · intro tip mem
    exact List.eq_nil_iff_forall_not_mem.mpr (prior.retained.valid tip (Registry.eligible_iff.mp mem).1).paid
end SelectorHistory
end Zcash.Runtime.NU8Capacity.Selection
