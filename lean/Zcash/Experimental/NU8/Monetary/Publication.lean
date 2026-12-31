module

public import Zcash.Experimental.NU8.Monetary.Retained
public import Zcash.Experimental.NU8.Monetary.Bounds

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory Occurrence InitialWitness)
open Acceptance (Ready Scope)
open Acceptance.LivePath (Replay Command CheckReturn)
open Acceptance.SaplingLifecycle (SuffixOccurrence)

/-- The caller supplies only the interpretation of reached operations and
links to the fixed, earlier opening family at their own parent. There is
no alternate claimed installation or overall monetary-validity predicate. -/
structure ModernOpenRule (m : Acceptance.Meaning) (p : Zcash.Pools.Orchard.Statement.Primitives)
    (past : Branch.Path) (initial : Inventory) (choice : OpeningChoices p) (authority : Occurrence → InitialWitness)
    {q : Scope} (ready : Ready q) : Prop where
  openings : ∀ {historic recent live}
    (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before live),
    OpenedReturn m past recent choice authority (historic := historic) ready

theorem RetainedOpenings.openReadyOf {m p past initial choice authority historic path recent live issued source}
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) path recent live)
    (ok : Ready (Acceptance.scope path.state.view issued source))
    (rules : ModernOpenRule m p past initial choice authority ok) :
    ∃ fresh, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      ⟨.modern ok.after, ⟨issued,source,path.state,ok⟩ :: path.records⟩ (fresh :: recent) (live.advance (choice.batch fresh))) :=
  prior.openReady ok (rules.openings prior.selected)

theorem acceptanceReplay {m p past initial choice authority historic check work inputs next s t calls recent live}
    (h : Replay check work inputs next s t calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) work.active recent live)
    (seen : ∀ hit ∈ calls, ModernOpenRule m p past initial choice authority (CheckReturn.ready hit)) :
    ∃ recent' live', Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) next.active recent' live') := by
  induction h generalizing recent live with
  | nil => exact ⟨_,_,⟨prior⟩⟩
  | cons ok returned rest ih =>
    obtain ⟨_,⟨fresh⟩⟩ := prior.openReadyOf ok (seen _ List.mem_cons_self)
    exact ih fresh (fun hit mem => seen hit (List.mem_cons_of_mem _ mem))

/-- On refusal the certified ancestor is the actual incumbent, not a phase
projection; on success the old spine is rewound to the reached before-image.
Only returned, installed fresh calls are subsequently opened. -/
theorem acceptancePublication {m p past initial choice authority historic check c keys inputs s t out calls recent live}
    (h : Command check c keys inputs s t out calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (seen : ∀ hit ∈ calls, ModernOpenRule m p past initial choice authority (CheckReturn.ready hit)) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened)) ∧
    (out.failure ≠ none → out.published.active = c.active ∧
      Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live)) := by
  cases h with
  | refused failed same => exact ⟨⟨_,_,⟨same.symm ▸ prior⟩⟩,fun _ => ⟨same,⟨same.symm ▸ prior⟩⟩⟩
  | accepted cut replay success installed _ =>
    obtain ⟨_,⟨base⟩⟩ := prior.rewind cut
    obtain ⟨_,_,⟨next⟩⟩ := acceptanceReplay replay base seen
    exact ⟨⟨_,_,⟨installed.symm ▸ next⟩⟩,fun refused => (refused success).elim⟩

/-- Publication theorem for the worker's actual retained table and measured
skip field (source-associated in each `Ready` returned by its validator). -/
theorem RetainedOpenings.accounting {m p base notes witnesses subsequent past edges atActivation choice path recent live}
    (cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes witnesses)
    (historical : Prefix m p base notes witnesses subsequent past edges atActivation)
    (activation : AtActivation past)
    (published : RetainedOpenings m p past atActivation choice
      (Historical.Monetary.cutAuthority notes witnesses subsequent) (historic := historical.openingAt) path recent live) :
    AccountingResult (Acceptance.embed base.state) (Inventory.initial notes) path.state.view live
      (Historical.Monetary.skippedValue edges + retainedSkipped path.records)
      (Historical.Monetary.permittedLoss edges)
      (storedNsmSeedCredit base.state.profile.consensus path.state.view.height -
        storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  rw [← published.skipped]
  exact crossActivation cut historical activation published.selected

end Zcash.Experimental.NU8.Monetary
