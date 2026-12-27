module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenIO

public section
namespace Zcash.Runtime.NU8PedersenPublication

open Lean Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Chain.Historical Zcash.Runtime.Historical
open NU8RedJubjub (Admitted Modes productionAttempt productionValidators)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Primitives

def meaning (m : Meaning) : Meaning := RedJubjub.meaning {m with sinsemilla := Sinsemilla.tree}

/-- The selected serial/parallel signature collector and both local tree
channels are indexed by the exact executed candidate, work and private ticket. -/
structure Checked (p : NU8Acceptance.Providers) (q : Scope) (out : Ready q) : Prop where
  localSapling : p.localPedersen = true
  localAction : p.localSinsemilla = true
  observed : ∃ a : Admitted q out, Modes p a

/-- Neither a whole-tree refiner nor a compression oracle is in this contract.
Equihash, the remaining authorization/proof operations, and recovery are not
derived from the successful exchange. -/
structure Residual (m : Meaning) {q out} (a : Admitted q out) : Prop where
  sha : m.sha = Digest.sha
  header : ∀ owner, a.reply = Header.Reply.result owner true → m.equihash owner
  observations : RedJubjub.Residual m a.backend.build a.work.plan a.answers

set_option maxHeartbeats 600000 in
theorem Checked.installed {p m q out} (checked : Checked p q out)
    (prior : Fidelity (ProtocolPedersen.meaning (meaning m)) q.before)
    (residual : ∀ a : Admitted q out, Modes p a → Residual m a) :
    ProtocolPedersen.Installed (meaning m) q out.after := by
  obtain ⟨a,actual⟩ := checked.observed
  obtain ⟨base,_,sapling⟩ := actual.sapling checked.localSapling
  obtain ⟨actionLog,action⟩ := actual.action checked.localAction
  let model : Meaning := {m with pedersen := tree, sinsemilla := Sinsemilla.tree}
  have facts := residual a actual
  have built := a.execution.built
  rw [sapling,action] at built
  have trees := ProtocolPedersen.trees_returned
    (ProtocolPedersen.concreteAction (NU8ProtocolSinsemilla.observe actionLog)) built
  obtain ⟨transparent,shielded,binding,encoding,recovery⟩ := facts.observations
  have other : NU8RedJubjub.Semantics model q out a :=
    ⟨facts.sha,facts.header,trees,⟨transparent,shielded,binding,encoding,recovery⟩⟩
  exact ⟨(a.installed (m := model) prior other).source,ProtocolPedersen.profile base⟩

/-- The public checker is the production attempt, not a pure simulation or a
new entry point accepting a caller-owned tree or child. -/
theorem attempt_checked {p session traces q out s t} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : productionAttempt p session traces q s = .ok (.ok out) t) : Checked p q out :=
  ⟨sapling,action,NU8RedJubjub.attempt_modes jubjub ran⟩

/-- Retained success is exactly the private replay actually executed from the
rewound occurrence; the published controller is not supplied as a premise. -/
theorem retained_checked {p session traces c keys xs out s t}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Retained.switchM (productionAttempt p session traces) c keys xs s = .ok out t)
    (success : out.failure = none) :
    ∃ base next, Retained.rewind c keys = .ok base ∧
      Replayed (@RetainedCore.install) (fun c x ok => Checked p (scope c.active.state.view c.generation x) ok)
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
      intro c x ok reached
      obtain ⟨_,_,ran⟩ := reached
      exact attempt_checked sapling action jubjub ran

private theorem modern_checked {old p traces memo book budget session q ok}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Returned ((productionValidators old p traces memo book budget).modern session q) (.ok ok)) :
    Checked p q ok := by
  obtain ⟨s,t,ran⟩ := ran
  unfold productionValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    obtain ⟨_,_,ran⟩ := NU8RedJubjub.default_tree ran
    exact attempt_checked (p := {p with sapling := p.sapling}) (session := session) (traces := traces)
      sapling action jubjub ran

/-- Fresh historical edges are still checked against their historical route;
new modern edges carry an installation certificate from the selected mode. -/
inductive PublishedEdge (p : NU8Acceptance.Providers) (v : Validators IO) (c : Controller)
    (x : Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge p v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (checked : Checked p (modernScope c x) ok) :
      PublishedEdge p v c x (extend c.active.image c.generation x.block.source ok)

/-- Actual greatest-work publication with the configured checkers. Nomination,
rewind, private issuance and matching the complete chosen path are unchanged.
The retained prefix's independent source provenance remains an obligation. -/
theorem publication_checked {old p traces memo book budget key result s t}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : publishM (productionValidators old p traces memo book budget) book key s = .ok result t)
    (success : result.status = .published) :
    ∃ tip base next, nominate book = .ok tip ∧ winner book = some tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => PublishedEdge p (productionValidators old p traces memo book budget)
        c x ok.image) ⟨base,book.current.generation,book.current.session⟩
        (replacement book.current.active tip.path) next ∧
      result.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches result.book.current.active tip.path ∧ result.progress = (replacement book.current.active tip.path).length := by
  obtain ⟨tip,base,next,winning,owner,cut,replayed,installed,whole,count⟩ := publishIO ran success
  have selected : winner book = some tip := by
    unfold nominate at winning
    split at winning
    · split at winning <;> cases winning
    · rename_i candidate eq
      split at winning <;> cases winning
      exact eq
  refine ⟨tip,base,next,winning,selected,owner,cut,replayed.consequence ?_,installed,whole,count⟩
  intro c x ok edge
  generalize ok.image = reached at edge ⊢
  cases edge with
  | historical h lane checked => exact .historical h lane checked
  | modern h lane empty checked => exact .modern h lane empty (modern_checked sapling action jubjub checked)

end Zcash.Runtime.NU8PedersenPublication
