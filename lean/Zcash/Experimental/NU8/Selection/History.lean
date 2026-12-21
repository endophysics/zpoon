module

public import Zcash.Experimental.NU8.Selection.Exec
public import Zcash.Experimental.NU8.Selection.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Acceptance
open Zcash.Chain.Historical.Selection (Limits Anchored)

/-- The operational trace records which private checked results and attempts
were installed. A claimed after-image cannot be an introduction rule. -/
inductive Valid (v : Validators Id) (root : Branch.Path) (session : Nat) : Path → Prop where
  | start : Valid v root session ⟨⟨root,[]⟩,[]⟩
  | next {p g x} (prior : Valid v root session p) (ok : Checked ⟨p,g,session⟩ x)
      (success : checkM v ⟨p,g,session⟩ x = .ok ok) :
      Valid v root session (install ok).active

/-- The retained horizon is absolute, the undo budget is a count of removed
edges, and the anchor tests the selected prefix (not merely a tip hash). -/
def Permitted (l : Limits) (a b : Path) : Prop :=
  Anchored l.anchor b.image.phase.view.asState ∧ l.retainedFrom ≤ ancestor a b ∧
  ∀ n, l.maxUndo = some n → a.frames.length - cut a b ≤ n

/-- Project every checked occurrence, not merely the winner or the incumbent.
No stored work, validation order or MMR serialization crosses this boundary. -/
def roster (s : Book) : Roster Tip :=
  ⟨s.tips, fun t => Permitted s.journal.limits s.current.active t.path,
    fun t => t.path.image.past, fun t => t.path.image.recent.map RetainedCore.Edge.source, Tip.rank⟩

end Zcash.Experimental.NU8.Selection
