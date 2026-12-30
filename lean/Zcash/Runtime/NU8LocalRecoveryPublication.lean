module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8LocalRecoveryIO
public import Zcash.Runtime.NU8PedersenPublication
public import Zcash.Experimental.NU8.Acceptance.LocalRecovery

@[expose] public section

namespace Zcash.Runtime.NU8LocalRecoveryPublication
open Zcash.Experimental.NU8 Acceptance Selection Authorization
open Zcash.Chain.Historical Zcash.Runtime.Historical
open NU8RedJubjub (Admitted Modes productionAttempt productionValidators)

abbrev model (m : Meaning) := ProtocolPedersen.meaning (NU8PedersenPublication.meaning (LocalRecovery.meaning m))

structure Residual (m : Meaning) (p : NU8Acceptance.Providers) {q out}
    (a : Admitted q out) : Prop where
  legacy : Legacy.Truthful m.transparent.script a.answers.scripts.legacy.records
  historical : OldScript.Truthful m.transparent.script a.answers.old
  pq : ∀ r ∈ a.answers.scripts.pq.records, ∀ c ∈ r.calls,
    Transparent.CallMeaning m.transparent p.scripts.pq.identity r c
  shielded : MixedShielded.NativeMeaning
    (RedPallas.remaining (RedJubjub.remaining m.shielded)).meaning
    (MixedShielded.jobs a.work.plan) a.answers.shielded

/-- The selected collector proves the recovery law. No native report,
validity hypothesis, or assumed relation for its deterministic calls. The
remaining operational condition only relates a joined task to its launch. -/
structure Providers (m : Meaning) (p : NU8Acceptance.Providers) (session : Nat) : Prop where
  localMode : p.recoveryMode.mode = .lean
  handles : NU8ParallelPool.Handles
  sha : m.sha = Digest.sha
  build : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha
  header : NU8RedJubjub.HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  collected : ∀ q (out : Ready q) (a : Admitted q out), Modes p session a → Residual m p a

private theorem Providers.realizes {m p session} (res : Providers m p session) :
    NU8PedersenPublication.Providers (LocalRecovery.meaning m) p session := by
  refine ⟨res.sha,res.build,res.header,?_⟩
  intro q out a chosen
  have h := res.collected q out a chosen
  have exact := NU8LocalRecoveryIO.configured res.localMode res.handles chosen
  exact ⟨h.legacy,h.historical,h.pq,h.shielded,(Economics.LocalRecovery.collected exact).2.2.2⟩

/-- Actual selected modern validator, serial or bounded parallel. The two
local trees and both selected signature gates remain in the composition. -/
theorem attempt_installed {m p session traces q out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p session) (prior : Fidelity (model m) q.before)
    (ran : Returned (productionAttempt p session traces q) (.ok out)) : Source (model m) q out.after := by
  obtain ⟨_,_,executed⟩ := ran
  exact ((NU8PedersenPublication.attempt_checked sapling action jubjub executed).installed prior providers.realizes).source

/-- The retained private suffix uses the exact local producer at each fresh
occurrence; it cannot install a result stamped by an abandoned generation. -/
theorem retained_recovery {p session traces c keys xs out s t} (mode : p.recoveryMode.mode = .lean)
    (handles : NU8ParallelPool.Handles) (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Retained.switchM (productionAttempt p session traces) c keys xs s = .ok out t)
    (success : out.failure = none) :
    ∃ base next, Retained.rewind c keys = .ok base ∧
      Replayed (@RetainedCore.install) (fun c x ok =>
        ∃ a : Admitted (scope c.active.state.view c.generation x) ok,
          Economics.LocalRecovery.collect a.candidate.job = .ok a.answers.recovery)
        ⟨base,c.generation,c.session⟩ xs next ∧
      out.published = (if xs.isEmpty then RetainedCore.retire next else next) ∧ out.progress = xs.length := by
  obtain ⟨base,next,cut,replayed,installed,progress⟩ :=
    NU8PedersenPublication.retained_checked sapling action jubjub ran success
  exact ⟨base,next,cut,replayed.consequence (fun _ _ _ h => by
    obtain ⟨a,actual⟩ := h.observed
    exact ⟨a,NU8LocalRecoveryIO.configured mode handles actual⟩),installed,progress⟩

/-- Exact greatest-work replacement using the production validator, not a
pure substitute. Preexisting registry and retained source facts remain. -/
theorem publication_certified {m root old p traces memo book budget key result}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (registry : ∀ tip ∈ eligible book, Certified (model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base → Certified (model m) root base.image)
    (ran : Returned (publishM (productionValidators old p traces (some memo) book budget) book key) result)
    (success : result.status = .published) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      Certified (model m) root result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  exact NU8PedersenPublication.publication_certified sapling action jubjub providers.realizes
    historical comparison registry retained executed success

/-- Publication failure preserves the whole active path, not just its tip.
Attempt retirement may still advance the generation; no private prefix
becomes a predecessor of a healthy subsequent attempt. -/
theorem publication_failure {v : Validators IO} {book key result}
    (ran : Returned (publishM v book key) result) (failed : result.status ≠ .published) :
    result.book.current.active = book.current.active := by
  obtain ⟨s,t,ran⟩ := ran
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; rfl
  | ok tip =>
    by_cases owner : key = ticket book tip
    · simp only [picked,owner,↓reduceIte] at ran
      obtain ⟨out,_,_,ready⟩ := returned_bind ran
      cases ready
      cases reason : out.failure with
      | some e => simp [finish,reason]
      | none =>
        by_cases same : Matches out.published.active tip.path
        · simp [finish,reason,same] at failed
        · simp [finish,reason,same]
    · simp only [picked,owner,↓reduceIte] at ran; cases ran; rfl

end Zcash.Runtime.NU8LocalRecoveryPublication
