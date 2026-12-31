module

public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Monetary.Retained
public import Zcash.Experimental.NU8.Monetary.Bounds

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory OpeningLookup)
open Acceptance
open Acceptance.LivePath (Replay Command CheckReturn World)

/-- Relate a reached check to its exact full retained before-image. The tail
uses the installed path, not another path whose phase merely has the same state. -/
inductive ReplaySite (check : Retained.Checker IO) :
    Retained.Controller → List (CheckReturn check) → CheckReturn check → Retained.Path → Prop
  | here {work x s u seen} {ok : Ready (scope work.active.state.view work.generation x)}
      (ran : check _ s = .ok (.ok ok) u) :
      ReplaySite check work (⟨_,ok,s,u,ran⟩ :: seen) ⟨_,ok,s,u,ran⟩ work.active
  | there {work x s u seen hit path} {ok : Ready (scope work.active.state.view work.generation x)}
      (ran : check _ s = .ok (.ok ok) u)
      (later : ReplaySite check (RetainedCore.install ok) seen hit path) :
      ReplaySite check work (⟨_,ok,s,u,ran⟩ :: seen) hit path

theorem ReplaySite.mem {check work calls hit path} (site : ReplaySite check work calls hit path) :
    hit ∈ calls := by
  induction site with
  | here => exact List.mem_cons_self
  | there _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The fresh opening obligation starts at the command's actual rewind,
with no obligations for discarded preparation or a refusal's empty trace. -/
def CommandSite {check : Retained.Checker IO} (c : Retained.Controller) (keys : List Retained.Handle)
    (calls : List (CheckReturn check)) (hit : CheckReturn check) (path : Retained.Path) : Prop :=
  ∃ base, Retained.rewind c keys = .ok base ∧
    ReplaySite check ⟨base,c.generation,c.session⟩ calls hit path

theorem CommandSite.mem {check c keys calls hit path} (site : @CommandSite check c keys calls hit path) :
    hit ∈ calls :=
  let ⟨_,_,reached⟩ := site
  reached.mem

/-- Operation-specific opening assumptions at reached sites only. The
historical creator lookup is fixed by the incumbent, and the typed
predecessor must account for the full selected before-image. -/
def OpeningAt {m p past initial authority} {choice : OpeningChoices p}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    {check : Retained.Checker IO} (site : CheckReturn check → Retained.Path → Prop)
    (needs : ∀ {path recent live issued source},
      RetainedOpenings m p past initial choice authority (historic := historic) path recent live →
      (ok : Ready (scope path.state.view issued source)) →
      Returned (check _) (.ok ok) → Prop) : Prop :=
  ∀ {path recent live issued source} (prior : RetainedOpenings m p past initial choice authority
    (historic := historic) path recent live) (ok : Ready (scope path.state.view issued source))
    (s t : World) (ran : check _ s = .ok (.ok ok) t),
    site ⟨_,ok,s,t,ran⟩ path → needs prior ok ⟨s,t,ran⟩

theorem acceptanceReplay {m p past initial choice authority historic check work inputs next s t calls recent live}
    (h : Replay check work inputs next s t calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) work.active recent live)
    (seen : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (ReplaySite check work calls)
      (fun parent ok _ => OpenedReturn parent.selected ok)) :
    ∃ recent' live', Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) next.active recent' live') := by
  induction h generalizing recent live with
  | nil => exact ⟨_,_,⟨prior⟩⟩
  | cons ok returned rest ih =>
    obtain ⟨_,⟨fresh⟩⟩ := prior.openReady ok (seen prior ok _ _ returned (.here returned))
    exact ih fresh (fun parent next s t ran site => seen parent next s t ran (.there returned site))

/-- On refusal the certified ancestor is the actual incumbent, not a phase
projection; on success the old spine is rewound to the reached before-image.
Only returned, installed fresh calls are subsequently opened. -/
theorem acceptancePublication {m p past initial choice authority historic check c keys inputs s t out calls recent live}
    (h : Command check c keys inputs s t out calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (seen : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys calls)
      (fun parent ok _ => OpenedReturn parent.selected ok)) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened)) ∧
    (out.failure ≠ none → out.published.active = c.active ∧
      Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live)) := by
  cases h with
  | refused failed same => exact ⟨⟨_,_,⟨same.symm ▸ prior⟩⟩,fun _ => ⟨same,⟨same.symm ▸ prior⟩⟩⟩
  | accepted cut replay success installed _ =>
    obtain ⟨_,⟨base⟩⟩ := prior.rewind cut
    obtain ⟨_,_,⟨next⟩⟩ := acceptanceReplay replay base
      (fun parent ok s t ran site => seen parent ok s t ran ⟨_,cut,site⟩)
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
