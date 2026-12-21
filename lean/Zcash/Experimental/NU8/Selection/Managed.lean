module

public import Zcash.Experimental.NU8.Selection.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Acceptance
open Zcash.Chain.Historical.Selection (Limits Notice Anchored)

/-- The active spine need not have the same operational issue numbers as
its discovery-time occurrence. Its full original sequence and consensus
image must still be represented. The ticket's journal root cannot drift. -/
structure Managed (v : Validators Id) (p : Branch.Interpreters) (root : Branch.Path) (s : Book) : Prop where
  known : Registry.Sound v p root s
  fixed : s.journal.current.active = root
  valid : Valid v root s.current.session s.current.active
  represented : ∃ t ∈ s.tips, Matches s.current.active t.path

variable {v : Validators Id} {p : Branch.Interpreters} {root : Branch.Path} {s : Book}

theorem managed_start (c : Branch.Controller) (session : Nat) (limits : Limits)
    (h : Branch.Certified p c.active) : Managed v p c.active (start c session limits) :=
  ⟨Registry.sound_start v p c session limits h,rfl,.start,⟨0,⟨⟨c.active,[]⟩,[]⟩⟩,
    List.mem_cons_self,rfl,Branch.ConsensusEq.refl _⟩

theorem Managed.afterConfigure (h : Managed v p root s) (limits : Limits) :
    Managed v p root (configure s limits) := ⟨h.known.configure limits,h.fixed,h.valid,h.represented⟩

theorem Managed.afterReceive (h : Managed v p root s) {n : Notice} {next rank}
    (ok : receive s n = .ok (next,rank)) : Managed v p root next := by
  have known := h.known.receive ok
  unfold receive at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj ok)
      change (register s n).1 = next at eq
      subst next
      refine ⟨known,?_,h.valid,h.represented⟩
      simp only [register,Zcash.Chain.Historical.Selection.register]
      split <;> exact h.fixed

theorem Managed.afterAttempt (h : Managed v p root s) (key : Owner) (x : Request) :
    Managed v p root (completeM v s key x).1 := by
  have known := h.known.complete key x
  obtain ⟨t,mem,agreement⟩ := h.represented
  cases ready : checkedAt s key x with
  | error e => simpa [completeM,ready,pure] using h
  | ok parent =>
    cases checked : checkM v (parentAt s parent) x with
    | error e =>
      simp only [completeM,ready,checked,bind,pure] at known ⊢
      exact ⟨known,h.fixed,h.valid,t,mem,agreement⟩
    | ok ok =>
      simp only [completeM,ready,checked,bind,pure] at known ⊢
      exact ⟨known,h.fixed,h.valid,t,List.mem_cons_of_mem _ mem,agreement⟩

theorem Managed.afterPublish (h : Managed v p root s) (key : Ticket) :
    Managed v p root (Atomic.publish v s key).book := by
  obtain ⟨tips,journal⟩ := Atomic.preserved (v := v) (s := s) (key := key)
  by_cases ok : (Atomic.publish v s key).status = .published
  · obtain ⟨t,_,_,nominated,_,_,_,_,_,_,_,_,_,session,valid,agreement,_⟩ := Atomic.publication h.valid ok
    have mem := (Registry.eligible_iff.mp (Registry.winner_best (Registry.nomination nominated).1).1).1
    exact ⟨h.known.same journal session tips,by rw [journal,h.fixed],by rw [session]; exact valid,
      t,by rw [tips]; exact mem,agreement⟩
  · obtain ⟨same,session,_⟩ := Atomic.refused ok
    exact ⟨h.known.same journal session tips,by rw [journal,h.fixed],by rw [session,same]; exact h.valid,
      by rw [tips,same]; exact h.represented⟩

theorem Managed.afterDetach (h : Managed v p root s) {next r} (ok : detach s r = .ok next) :
    Managed v p root next := by
  obtain ⟨t,_,found,_,_,_,_,agreement,installed,valid,session,_,journal,tips⟩ := Atomic.detach_success h.valid ok
  exact ⟨h.known.same journal session tips,by rw [journal,h.fixed],by rw [session,installed]; exact valid,
    t,by rw [tips]; exact List.mem_of_find?_eq_some found,by rw [installed]; exact agreement⟩

private theorem anchored_same {a b : RetainedCore.Phase} (eq : a.ConsensusEq b) (l : Limits) :
    Anchored l.anchor a.view.asState ↔ Anchored l.anchor b.view.asState := by
  have same : a.view.asState.prefix.toList = b.view.asState.prefix.toList := by
    cases a <;> cases b
    · exact eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · contradiction
    · contradiction
    · exact eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases l.anchor with
  | research | missing => rfl
  | settled height block =>
    have field := (Branch.mapEnumeration_iff_equiv _ _).mp same
    simp only [Anchored,Std.TreeMap.Equiv.getElem?_eq (k := height) field]

theorem Matches.permitted {a b c : Path} {l : Limits} (eq : Matches a b) :
    Permitted l c a ↔ Permitted l c b := by
  have same : originals a = originals b := by
    have raw := congrArg (List.map fun entry : Nat × Branch.Input =>
      (⟨entry.2.raw,0⟩ : Branch.Input)) eq.1
    simpa [originals,sequence,List.map_map,Function.comp_def] using raw
  simp only [Permitted,anchored_same eq.2 l,ancestor,cut,same]

/-- A permitted incumbent is never silently lost from the comparison set,
even after offline undo or a failed speculative rebuild. -/
theorem Managed.incumbent (h : Managed v p root s)
    (allowed : Permitted s.journal.limits s.current.active s.current.active) :
    ∃ t ∈ eligible s, Matches s.current.active t.path ∧ score t = s.current.active.image.work := by
  obtain ⟨t,mem,agreement⟩ := h.represented
  exact ⟨t,Registry.eligible_iff.mpr ⟨mem,agreement.permitted.mp allowed⟩,agreement,agreement.work.symm⟩

theorem Managed.non_decreasing (h : Managed v p root s) {key}
    (ok : (Atomic.publish v s key).status = .published) :
    s.current.active.image.work ≤ (Atomic.publish v s key).book.current.active.image.work := by
  obtain ⟨u,_,_,nominated,_,_,_,_,_,_,_,_,_,_,_,agreement,_⟩ := Atomic.publication h.valid ok
  obtain ⟨selected,allowed⟩ := Registry.nomination nominated
  obtain ⟨t,member,_,eq⟩ := h.incumbent allowed
  rw [← eq,agreement.work]
  exact ((Registry.winner_best selected).2 t member).1

end Zcash.Experimental.NU8.Selection
