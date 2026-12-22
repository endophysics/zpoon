module

public import Tests.NU8Witness.Facts
public import Tests.NU8Witness.Replies

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open SourceHistory

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem reset {m : Meaning} (book : Book) {trees mmr}
    (first : Canonical m (prior book) 0 (raw false) (input false) trees mmr) :
    trees = emptyTrees ∧ mmr = cache499 := by
  have t := extensionEmpty book false trees first.1
  subst trees
  exact ⟨rfl,firstCache book mmr first.2⟩

private theorem carry {m : Meaning} {q : Scope} {s : State} (h : Source m q s)
    (represented : Fidelity m q.before) : Fidelity m s := by
  obtain ⟨_,_,_,_,_,_,_,step⟩ := h
  obtain ⟨leaves,parent⟩ := represented
  exact ⟨_,step.extendsTrees leaves parent⟩

/-- Model evidence on a represented cut. The second parent is the complete
first child. Its representation is an output of the first validation. -/
theorem supplied (book : Book) {m : Meaning} {build : Authorization.PQ.Build}
    (calls : Calls m)
    (sap : SaplingTreeValidation.InitialRootAgreement m.pedersen profile)
    (modern : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (refines : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha) :
    ∃ p r, ∃ b : Backend Id, ∃ x p' r', ∃ b' : Backend Id,
      Admitted m (job book false) ((input false).fill emptyTrees cache499) p build r ∧
      b.build = build ∧ ScopedProgress m (job book false) ((input false).fill emptyTrees cache499) b r ∧
      Fidelity m (state book true) ∧
      Admitted m (job book true) x p' build r' ∧ r'.old.records ≠ [] ∧
      b'.build = build ∧ ScopedProgress m (job book true) x b' r' ∧
      OriginalSuffix m build (prior book) [raw true,raw false] (x.after (state book true)) ∧
      ValidatedSuffix m build (prior book) [raw true,raw false] (x.after (state book true)) ∧
      Fidelity m (x.after (state book true)) := by
  have represented := initialFidelity book (m := m) sap modern (initialMMR book)
  obtain ⟨trees,mmr,p,r,canonical,a⟩ := (facts book false calls).admitted (base book refines).source
    enabled (by change 499 ≤ 499; decide) (by decide) represented sap modern
  obtain ⟨rfl,rfl⟩ := reset book canonical
  obtain ⟨⟨b,hb,first⟩,s⟩ := a.successor represented sap modern (eligible book false)
  have inherited : Fidelity m (state book true) := carry s represented
  obtain ⟨ts,cache,p',r',a',nonempty⟩ := active_admitted (facts book true calls) (active book refines)
    enabled (by change 499 ≤ 500; decide) (by decide) inherited sap modern
  obtain ⟨⟨b',hb',second⟩,s'⟩ := a'.successor inherited sap modern (eligible book true)
  have one : OriginalSuffix m build (prior book) [raw false] (state book true) :=
    .next .nil a (eligible book false)
  have ran : ValidatedSuffix m build (prior book) [raw false] (state book true) :=
    .next .nil hb first
  exact ⟨p,r,b,_,p',r',b',a,hb,first,inherited,a',nonempty,hb',second,
    .next one a' (eligible book true),.next ran hb' second,carry s' inherited⟩

/-- Ancestry is a separate, conditional use of the same original inputs.
No historical path to the model predecessor is asserted here. -/
theorem fromOrigin {m pr path build} (o : Origin m pr path) (book : Book)
    (atCut : embed path.state = prior book) (calls : Calls m)
    (refines : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha) :
    ∃ parent tip x plan r, Admitted m (scope parent 1 (raw true)) x plan build r ∧
      r.old.records ≠ [] ∧ tip = x.after parent ∧
      OriginalSuffix m build (embed path.state) [raw true,raw false] tip ∧
      ValidatedSuffix m build (embed path.state) [raw true,raw false] tip ∧ Fidelity m tip ∧
      tip.profile = path.state.profile ∧ tip.height = path.state.height + 2 := by
  apply activation_and_spend (i := input false) o (raw false) (raw true)
  · rw [atCut]; exact facts book false calls
  · rw [atCut]; exact base book refines
  · rw [atCut]; exact eligible book false
  · rw [atCut]
    intro trees mmr canonical
    obtain ⟨rfl,rfl⟩ := reset book canonical
    exact ⟨input true,facts book true calls,active book refines,eligible book true⟩

end Tests.NU8Witness
