module

public import Zcash.Experimental.NU8.Selection.Exec
public import Zcash.Experimental.NU8.Block.WireSpec
public import Zcash.Chain.Historical.WorkSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Acceptance
open Zcash.Chain.Historical.Selection (Limits Anchored)

/-- The full observed path starts at exactly one retained historical spine.
The operational trace records *which* privately checked results and attempts
were installed; a claimed after-image cannot be an introduction rule. -/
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

/-- The original wire view and *its* compact word determine the modern
contribution. No accepted state, serialized MMR work or rank occurs here. -/
def Contribution (x : Branch.Input) (work : Nat) : Prop :=
  ∃ view, Block.Wire.ViewWireSpec ⟨x.raw,0,x.raw.size⟩ view ⟨x.raw,x.raw.size,x.raw.size⟩ ∧
    Zcash.Header.Compact.SourceCompactWork view.header.nBits.toNat work

inductive SourceTotal (past : Branch.Path) : List RetainedCore.Edge → Nat → Prop where
  | base {w} : Zcash.Chain.Historical.Selection.SourceTotal past w → SourceTotal past [] w
  | step {e : RetainedCore.Edge} {xs total w} : SourceTotal past xs total →
      Contribution e.source w → SourceTotal past (e :: xs) (total + w)

def Total (p : Path) := SourceTotal p.image.past p.image.recent

def Greatest (s : Book) (t : Tip) : Prop :=
  t ∈ s.tips ∧ Permitted s.journal.limits s.current.active t.path ∧
  ∃ total, Total t.path total ∧ ∀ u ∈ s.tips, Permitted s.journal.limits s.current.active u.path →
    ∀ w, Total u.path w → w ≤ total ∧ (w = total → t.rank ≤ u.rank)

end Zcash.Experimental.NU8.Selection
