module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Selection
public import Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubAttempt
public import Zcash.Experimental.NU8.Selection.ReplayIO

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Chain.Historical
open Zcash.Runtime.Historical

/-- The retained acceptance executor uses the private issuer and rewind
kernel, not an `Id` simulation or a substitute validator. -/
theorem retained_checked {p session traces c keys xs out s t} (enabled : p.localRedJubjub = true)
    (ran : Retained.switchM (productionAttempt p session traces) c keys xs s = .ok out t)
    (success : out.failure = none) :
    ∃ base next, Retained.rewind c keys = .ok base ∧
      Replayed (@RetainedCore.install)
        (fun c x ok => Nonempty (Admitted (scope c.active.state.view c.generation x) ok))
        ⟨base,c.generation,c.session⟩ xs next ∧
      out.published = (if xs.isEmpty then RetainedCore.retire next else next) ∧ out.progress = xs.length := by
  unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM at ran
  cases cut : Retained.rewind c keys with
  | error e =>
    unfold Retained.rewind at cut
    simp only [cut] at ran
    cases ran; cases success
  | ok base =>
    have cut' := cut
    unfold Retained.rewind at cut'
    simp only [cut'] at ran
    obtain ⟨result,u,rebuilt,ret⟩ := returned_bind ran
    cases result with
    | error e => cases ret; cases success
    | ok next =>
      have steps := rebuildIO (show RetainedCore.rebuildM (productionAttempt p session traces)
        ⟨base,c.generation,c.session⟩ 0 xs s = .ok (.ok next) u from rebuilt)
      cases ret
      refine ⟨base,next,rfl,steps.consequence ?_,by cases xs <;> rfl,rfl⟩
      intro c x ok h
      obtain ⟨_,_,ran⟩ := h
      exact attempt_checked enabled ran

/-- Exactly the production validators supplied to `publishM`: no diagnostic
exchange override and no tree fault injection. `budget` is the command's
additional allowed generations, not an externally supplied predecessor. -/
def productionValidators (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (traces : IO.Ref (Array Json)) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (book : Zcash.Experimental.NU8.Selection.Book) (budget : Nat) : Validators IO :=
  NU8Selection.validators old p traces id (fun _ => none) memo (book.current.generation + budget)

private theorem default_tree_at {b : NoteTree.Backend} {traces act s t r g}
    (ran : NU8Selection.withTree (α := α) b (fun _ => none) g traces act s = .ok r t) :
    ∃ u, act b s = .ok r u := by
  unfold NU8Selection.withTree at ran
  cases configured : b.supervision with
  | none => simp only [configured] at ran; cases ran
  | some monitor =>
    simp only [configured] at ran
    obtain ⟨_,u,entered,after⟩ := returned_bind ran
    obtain ⟨⟨⟩,_,_,ret⟩ := returned_bind after
    exact ⟨u,(EST.Out.ok.inj ret).1 ▸ entered⟩

private theorem default_tree {b : NoteTree.Backend} {traces act s t r g}
    (ran : NU8Selection.withTree (α := α) b (fun _ => none) g traces act s = .ok r t) :
    Returned (act b) r :=
  let ⟨u, entered⟩ := default_tree_at ran
  ⟨s,u,entered⟩

/-- After budget admission, the local route returns the worker's own
result directly; the supervised route confirms after that same result. -/
private theorem default_modern_at {localHash : Bool} {b : NoteTree.Backend} {traces act s t r g}
    (ran : (if localHash then act b else NU8Selection.withTree (α := α) b (fun _ => none) g traces act) s =
      .ok r t) :
    ∃ u, act b s = .ok r u := by
  cases localHash
  · exact default_tree_at (g := g) (traces := traces) ran
  · exact ⟨t,ran⟩

private theorem modern_checked {old p traces memo book budget session q ok}
    (enabled : p.localRedJubjub = true)
    (ran : Returned ((productionValidators old p traces memo book budget).modern session q) (.ok ok)) :
    Nonempty (Admitted q ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold productionValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    obtain ⟨_,worker⟩ := default_modern_at ran
    exact attempt_checked (p := p) (session := session) (traces := traces) enabled worker

/-- A readback of a fresh published edge: historical work remains distinct;
a modern edge retains both the actual scoped `Ready` and the checked collector
belonging to that executed validation. -/
inductive PublishedEdge (v : Validators IO) (c : Controller) (x : Zcash.Experimental.NU8.Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (checked : Returned (v.modern c.session (modernScope c x)) (.ok ok))
      (concrete : Nonempty (Admitted (modernScope c x) ok)) :
      PublishedEdge v c x (extend c.active.image c.generation x.block.source ok)

/-- An actual selected publication rechecks every replacement edge, with the
local collector linked to every fresh Sapling plan. Retained prefix edges are
not re-certified; the result is the exact newly published path and progress for
the original ticket and freshness rules. -/
theorem publication_checked {old p traces memo book budget key result s t}
    (enabled : p.localRedJubjub = true)
    (ran : publishM (productionValidators old p traces memo book budget) book key s = .ok result t)
    (success : result.status = .published) :
    ∃ tip base next, nominate book = .ok tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => PublishedEdge (productionValidators old p traces memo book budget)
        c x ok.image) ⟨base,book.current.generation,book.current.session⟩
        (replacement book.current.active tip.path) next ∧
      result.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches result.book.current.active tip.path ∧ result.progress = (replacement book.current.active tip.path).length := by
  obtain ⟨tip,base,next,winning,owner,cut,replayed,installed,whole,count⟩ := publishIO ran success
  refine ⟨tip,base,next,winning,owner,cut,replayed.consequence ?_,installed,whole,count⟩
  intro c x ok edge
  generalize ok.image = reached at edge ⊢
  cases edge with
  | historical h lane checked => exact .historical h lane checked
  | modern h lane empty checked => exact .modern h lane empty checked (modern_checked enabled checked)

end Zcash.Runtime.NU8RedJubjub
