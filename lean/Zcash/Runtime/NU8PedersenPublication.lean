module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8PedersenHistorical
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenIO
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenHistory
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Meaning
public import Zcash.Experimental.NU8.Selection.Registry
public import Zcash.Experimental.NU8.Selection.Work
import Zcash.Primitives.Sinsemilla.EmptyRoot

public section
namespace Zcash.Runtime.NU8PedersenPublication

open Lean Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Chain.Historical Zcash.Runtime.Historical
open NU8RedJubjub (Admitted HeaderLaw Modes productionAttempt productionValidators)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Primitives Zcash.Experimental.NU8.Authorization

@[expose] def meaning (m : Meaning) : Meaning :=
  RedJubjub.meaning (RedPallas.meaning {m with sinsemilla := Sinsemilla.tree})

/-- The selected serial/parallel signature collector and both local tree
channels are indexed by the exact executed candidate, work and private ticket. -/
structure Checked (p : NU8Acceptance.Providers) (session : Nat) (q : Scope) (out : Ready q) : Prop where
  localSapling : p.localPedersen = true
  localAction : p.localSinsemilla = true
  observed : ∃ a : Admitted q out, Modes p session a

/-- Only per-call transparent, shielded proof and recovery meanings remain
for the observed collection. Both signature families and the Action point
encodings and binding folds are established by the actual local collector. -/
structure Residual (m : Meaning) (p : NU8Acceptance.Providers) {q out}
    (a : Admitted q out) : Prop where
  legacy : Legacy.Truthful m.transparent.script a.answers.scripts.legacy.records
  historical : OldScript.Truthful m.transparent.script a.answers.old
  pq : ∀ r ∈ a.answers.scripts.pq.records, ∀ c ∈ r.calls,
    Transparent.CallMeaning m.transparent p.scripts.pq.identity r c
  shielded : MixedShielded.NativeMeaning
    (RedPallas.remaining (RedJubjub.remaining m.shielded)).meaning
    (MixedShielded.jobs a.work.plan) a.answers.shielded
  recovery : Economics.truthful m.recovery a.answers.recovery

/-- Semantic laws for the selected modern validator. In native mode the header
law is a provider premise; the local adapter proves it for the concrete meaning.
PQ refinement is for the selected build even when the schedule is empty. -/
structure Providers (m : Meaning) (p : NU8Acceptance.Providers) (session : Nat) : Prop where
  sha : m.sha = Digest.sha
  build : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha
  header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  collected : ∀ q (out : Ready q) (a : Admitted q out), Modes p session a → Residual m p a

set_option maxHeartbeats 600000 in
theorem Checked.installed {p session m q out} (checked : Checked p session q out)
    (prior : Fidelity (ProtocolPedersen.meaning (meaning m)) q.before)
    (providers : Providers m p session) :
    ProtocolPedersen.Installed (meaning m) q out.after := by
  obtain ⟨a,actual⟩ := checked.observed
  obtain ⟨base,_,sapling⟩ := actual.sapling checked.localSapling
  obtain ⟨enabled,actionLog,action⟩ := actual.action checked.localAction
  let model := RedPallas.meaning {m with pedersen := tree, sinsemilla := Sinsemilla.tree}
  have facts := providers.collected q out a actual
  have built := a.execution.built
  rw [sapling,action] at built
  have trees := ProtocolPedersen.trees_returned
    (ProtocolPedersen.concreteAction (NU8ProtocolSinsemilla.observe actionLog)) built
  have localJob {i j e} (job : (MixedShielded.jobs a.work.plan)[i]? = some j)
      (answer : a.answers.shielded[i]? = some e) : RedPallas.Checked i j e :=
    a.shielded.redPallas_at enabled a.execution.authorized job answer
  have observations : RedJubjub.Residual model a.backend.build a.work.plan a.answers := by
    rw [actual.build]
    refine ⟨⟨facts.legacy,facts.historical,facts.pq,providers.build⟩,?_,?_,?_,facts.recovery⟩
    · intro i j e job reply r member accepted
      exact RedPallas.Checked.meaning (p := RedJubjub.remaining m.shielded) (localJob job reply) member
        (facts.shielded i j e job reply r member accepted)
    · intro _ _ _ job reply
      exact (localJob job reply).fold
    · intro _ _ _ job reply _ _
      exact (localJob job reply).encoding
  have other : NU8RedJubjub.Semantics model q out a :=
    ⟨providers.sha,actual.header_sound providers.header,trees,observations⟩
  exact ⟨(a.installed (m := model) prior other).source,ProtocolPedersen.profile base⟩

/-- The public checker is the production attempt, not a pure simulation or a
new entry point accepting a caller-owned tree or child. -/
theorem attempt_checked {p session traces q out s t} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : productionAttempt p session traces q s = .ok (.ok out) t) : Checked p session q out :=
  ⟨sapling,action,NU8RedJubjub.attempt_modes jubjub ran⟩

theorem attempt_record_checked {p session traces record q out s t} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : NU8RedJubjub.productionAttemptRecord p session traces record q s = .ok (.ok out) t) :
    Checked p session q out :=
  ⟨sapling,action,NU8RedJubjub.attempt_modes_record jubjub ran⟩

/-- Retained success is exactly the private replay actually executed from the
rewound occurrence; the published controller is not supplied as a premise. -/
theorem retained_checked {p session traces c keys xs out s t}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Retained.switchM (productionAttempt p session traces) c keys xs s = .ok out t)
    (success : out.failure = none) :
    ∃ base next, Retained.rewind c keys = .ok base ∧
      Replayed (@RetainedCore.install) (fun c x ok => Checked p session (scope c.active.state.view c.generation x) ok)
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
    Checked p session q ok := by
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
new modern edges carry an execution certificate from the selected mode. -/
inductive PublishedEdge (p : NU8Acceptance.Providers) (v : Validators IO) (c : Controller)
    (x : Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge p v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (checked : Checked p c.session (modernScope c x) ok) :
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

/-- The registry supplies source-certified work for admitted contenders, not
numbers for an advertised tip. This comparison does not simulate any IO
checker with `Id`. -/
theorem greatest_of_certified {m root book tip}
    (registry : ∀ t ∈ eligible book, Certified m root t.path.image)
    (selected : winner book = some tip) : Greatest (roster book) tip := by
  have best := Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible book) selected
  obtain ⟨known,allowed⟩ := Registry.eligible_iff.mp best.1
  refine ⟨known,allowed,score tip,(registry tip best.1).total,?_⟩
  intro u member permit w total
  have candidate := Registry.eligible_iff.mpr ⟨member,permit⟩
  have same := SourceTotal.unique total (registry u candidate).total
  rw [same]
  exact best.2 u candidate

private theorem checked_domain {p session q out} (checked : Checked p session q out) : Supported q := by
  obtain ⟨a,_⟩ := checked.observed
  exact a.execution.domain

private theorem checked_profile {p session q out} (checked : Checked p session q out) :
    Zcash.Validation.Historical.ConcretePedersen.checkProfile q.before.profile = true := by
  obtain ⟨_,actual⟩ := checked.observed
  exact (actual.sapling checked.localSapling).1

private theorem cut_on_modern {m root c x}
    (prior : Certified m root c.active.image)
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (domain : Supported (modernScope c x)) :
    ActivationCut (embed c.active.image.past.state) ∧ Configured (embed c.active.image.past.state) := by
  obtain ⟨a,admissible,_,alternatives⟩ := route_new lane
  rcases alternatives with ⟨empty,cut,_⟩ | ⟨nonempty,_⟩
  · have activation := admissible.2.1.1
    rw [← cut] at activation
    have config := domain.1
    simp only [modernScope,scope,Image.height,Image.profile,Image.phase,empty,
      RetainedCore.Phase.view] at config activation
    exact ⟨activation,config⟩
  · exact prior.cut nonempty

private theorem PublishedEdge.certify {m p old traces memo book budget root c x i}
    (edge : PublishedEdge p (productionValidators old p traces (some memo) book budget) c x i)
    (sapling : p.localPedersen = true) (providers : Providers m p c.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (prior : Certified (ProtocolPedersen.meaning (meaning m)) root c.active.image) :
    Certified (ProtocolPedersen.meaning (meaning m)) root i := by
  cases edge with
  | historical ok _ entered =>
    have obs := NU8PedersenHistorical.observed historical sapling rfl comparison entered
    have past : Branch.Certified (primitives (ProtocolPedersen.meaning (meaning m))) (Branch.install ok).active :=
      .step prior.past obs
    obtain ⟨es,fwd⟩ := prior.forward
    have profile := (Branch.journal_of_source obs.source).profile_preserved.trans prior.deployment
    exact ⟨⟨es ++ [Branch.recorded ok],.next fwd obs⟩,past,profile,profile,
      by simp,.root rfl,.base (Zcash.Chain.Historical.Selection.stored_total past)⟩
  | modern ok lane _ checked =>
    obtain ⟨cut,configured⟩ := cut_on_modern prior lane (checked_domain checked)
    have profile : (modernScope c x).before.profile = c.active.image.past.state.profile :=
      (profile_view _).symm.trans (prior.profile.trans prior.deployment.symm)
    have base := (Zcash.Validation.Historical.ConcretePedersen.profile_iff c.active.image.past.state.profile).mp
      (profile ▸ checked_profile checked)
    have initial := embedding_fidelity prior.past cut configured base Sinsemilla.initialRoot
    obtain ⟨_,chain,_⟩ := accept_history_of_fidelity initial prior.suffix
    have installed := checked.installed (chain.fidelity initial) providers
    obtain ⟨_,cand,w,_,_,_,_,step⟩ := installed.source
    have compact := step.header.2.2.2.2.2.2.2
    rw [step.header.2.2.2.2.2.2.1] at compact
    have work : Contribution x.block.source w.header.work :=
      ⟨cand.prepared.block.view,step.original.bytes.wire,compact⟩
    have score : (extend c.active.image c.generation x.block.source ok).work =
        c.active.image.work + w.header.work := by
      simpa only [work_view,extend,Image.phase,RetainedCore.Edge.after,RetainedCore.Phase.view,modernScope,scope]
        using step.writes.work
    refine ⟨prior.forward,prior.past,prior.deployment,
      step.writes.profile.trans ((profile_view _).symm.trans prior.profile),
      fun _ => ⟨cut,configured⟩,.next prior.suffix ok (fun _ => installed.source),?_⟩
    rw [score]
    exact .step prior.total work

private theorem replay_certified {m p old traces memo book budget root c xs next}
    (replayed : Replayed (@install) (fun c x ok => PublishedEdge p
      (productionValidators old p traces (some memo) book budget) c x ok.image) c xs next)
    (sapling : p.localPedersen = true) (providers : Providers m p c.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (retained : Certified (ProtocolPedersen.meaning (meaning m)) root c.active.image) :
    Certified (ProtocolPedersen.meaning (meaning m)) root next.active.image := by
  induction replayed with
  | nil => exact retained
  | cons _ entered _ ih => exact ih providers (entered.certify sapling providers historical comparison retained)

/-- Certify the selected finite roster by source compact work, then reconstruct
the final published image from a certified rewind and the actual fresh
production IO replay. A stored score or an already certified final image
cannot replace either part of this argument. -/
theorem publication_certified {m root old p traces memo book budget key result s t}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (registry : ∀ tip ∈ eligible book, Certified (ProtocolPedersen.meaning (meaning m)) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Certified (ProtocolPedersen.meaning (meaning m)) root base.image)
    (ran : publishM (productionValidators old p traces (some memo) book budget) book key s = .ok result t)
    (success : result.status = .published) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      Certified (ProtocolPedersen.meaning (meaning m)) root result.book.current.active.image := by
  obtain ⟨tip,base,next,_,chosen,owner,cut,replayed,installed,matched,_⟩ :=
    publication_checked sapling action jubjub ran success
  refine ⟨tip,greatest_of_certified registry chosen,owner,matched,?_⟩
  have fresh := replay_certified replayed sapling providers historical comparison (retained tip base chosen cut)
  rw [installed]
  split <;> exact fresh

/-- The selected finite roster is certified by original compact work, and
the accepted-prefix and fresh source derivations are about the actual newly
published image. Historical Sapling comparison receipts remain associated
but their opaque whole-append callback is absent from the conclusion. -/
theorem publication_source {m pr root old p traces memo book budget key result s t}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (rootAuthorized : ProtocolPedersen.HistoricalSource pr root)
    (deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a)
    (rootProfile : Zcash.Validation.Historical.ConcretePedersen.checkProfile root.state.profile = true)
    (registry : ∀ tip ∈ eligible book, Certified (ProtocolPedersen.meaning (meaning m)) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Certified (ProtocolPedersen.meaning (meaning m)) root base.image)
    (ran : publishM (productionValidators old p traces (some memo) book budget) book key s = .ok result t)
    (success : result.status = .published)
    (authorization : ProtocolPedersen.HistoricalResidual pr root result.book.current.active.image) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      ProtocolPedersen.Across (meaning m) (ProtocolPedersen.withoutSaplingAppend pr) root
        result.book.current.active.image := by
  obtain ⟨tip,best,owner,matched,fresh⟩ :=
    publication_certified sapling action jubjub providers historical comparison registry retained ran success
  obtain ⟨_,forward⟩ := fresh.forward
  have rootExecution := (Branch.rewind_cut fresh.past (forward.suffix.restore_all book.current.generation)).1
  exact ⟨tip,best,owner,matched,ProtocolPedersen.across fresh
    ⟨rootExecution,rootAuthorized,deployment,rootProfile,Sinsemilla.initialRoot⟩ authorization⟩

end Zcash.Runtime.NU8PedersenPublication
