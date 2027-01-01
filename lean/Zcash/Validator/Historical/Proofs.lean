-- Concrete historical theorems are opt-in, like the corresponding runtime.
import Zcash.Validator.Historical
import Zcash.Runtime.Historical.LocalHistoryAssurance
import Zcash.Primitives.PHGR.VerifierLaws
import Zcash.Runtime.Historical.TypedSelectionProofs
import Zcash.Runtime.Historical.LocalHistoryGenesis
import Zcash.Runtime.Historical.LocalHistoryRetained
import Zcash.Runtime.Historical.WorkerExperimentalReservation
import Zcash.Runtime.Historical.RedJubjub.LocalCompleteness

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization WorkerDocument
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement

abbrev Deployment := JoinSplitPlan.Ed25519Deployment
abbrev Valid := BranchProbe.LocalSource.Allowed
abbrev Opening := RawLocalOpening.Source
abbrev Parameters := RawLocalOpening.KeySource
abbrev StartHost := RawLocalOpening.ReferenceHost

/-- The selected opening and actual checked cut, with the original immutable
notice and its checked parent. This does not assume a prepared block, a
positive response or even a valid candidate. -/
structure Pending (sdk : Deployment) (parent : State) (input : Input) where
  providers : Providers
  selected : BranchProbe.LocalSource.StartupSelection sdk providers
  run : SelectionProbe.Session
  rank : Nat
  notice : Selection.Notice
  path : Path
  registered : run.book.notices.lookup rank = some notice
  pending : Selection.findTip run.book rank = none
  association : Selection.AttemptFor notice input
  checkedParent : Selection.findTip run.book notice.parent = some ⟨notice.parent, path⟩
  before : path.state = parent

def Pending.controller {sdk parent input} (site : Pending sdk parent input) : Controller :=
  ⟨site.path, site.run.book.current.generation⟩

private theorem Pending.context {sdk parent input} (site : Pending sdk parent input) :
    let x := BranchProbe.LocalSource.candidate input
    Selection.checkedAt site.run.book site.rank x = .ok (site.controller,x) := by
  simp [Selection.checkedAt, site.pending, site.registered, site.checkedParent, site.association,
    BranchProbe.LocalSource.candidate, controller, pure, Except.pure]

/-- Reference clocks, the diagnostic channel, one issuance, and physical
capacity for the attempt and decision at the reached cursor. Neither append
is assumed to have returned. The private command starts with an empty spool. -/
structure CheckHost {sdk parent input} (site : Pending sdk parent input) where
  context : AttemptContext
  owner : context.owner = [site.run.book.current.generation, site.run.book.revision]
  operation : context.operation = some "workCheck"
  spool : Report.Attempts
  failed : IO.Ref Bool
  world : WorkerReplay.World
  job : Nat
  capacity : Nat
  live : LocalPhase → ReplayState
  refs : LocalDelivery.Host site.providers live
  ready : LocalLive live capacity .ready site.controller [BranchProbe.LocalSource.candidate input] job 0 world
  storage : ∀ (ok : Checked site.controller (BranchProbe.LocalSource.candidate input)) t,
    live (.checked (BranchProbe.LocalSource.candidate input)) site.controller [] (job + 1) 0 t →
    LocalHistory.Observed WorkerLocalExecution.interpretations site.providers (recorded ok) →
    TypedSelection.CheckStorage context spool failed site.run site.rank ok t capacity

/-- The original, parent, actual chosen state and proof inventory all refer
to the same returned value. Only a private contender is installed here. -/
def RetainedOriginal {sdk parent input} (site : Pending sdk parent input) (host : CheckHost site)
    (child : State) : Prop :=
  let x := BranchProbe.LocalSource.candidate input
  At (TypedSelection.runSealed site.providers host.context host.spool host.failed site.run
    (.check site.rank x (some 1))) host.world (fun out _ =>
    ∃ ok : Checked site.controller x, out = (TypedSelection.retained site.run site.rank ok,true) ∧
      (Branch.install ok).active.state = child ∧ site.providers.wireJobs (ok.result.receipts.map (·.job)) = [] ∧
      LocalHistory.Observed WorkerLocalExecution.interpretations site.providers (recorded ok) ∧
      let chosen := selectedInstall site.run.book.current (some site.run) out.1 out.2
      chosen.controller.active = site.run.book.current.active ∧ chosen.committed = false ∧
        ∃ next, chosen.selection = some next ∧
          Selection.findTip next.book site.rank = some ⟨site.rank,(Branch.install ok).active⟩)

theorem validate_complete {sdk parent input child} (source : Valid sdk parent input child)
    (site : Pending sdk parent input) (host : CheckHost site) : RetainedOriginal site host child := by
  have atParent : Valid sdk site.controller.active.state input child := by
    change Valid sdk site.path.state input child
    rwa [site.before]
  obtain ⟨_,t,ran,ok,rfl,ready,state,_,wire,observed⟩ := LocalHistory.one_attempt
    (equihash := false) (limit := site.run.book.current.generation + 1) site.selected host.refs
    atParent host.ready (Nat.lt_succ_self _)
  obtain ⟨u,stored⟩ := TypedSelection.checked_at (budget := some 1) site.context ran
    (host.storage ok t ready observed)
  exact ⟨_,u,stored,ok,rfl,state,wire,observed,TypedSelection.retained_result _ _ ok⟩

/-- A nonempty local comparison set and the admitted incumbent. There is no
assumption of a successful election, replacement, or prior equality with the
winning branch. -/
structure Contest (sdk : Deployment) (root : State) where
  providers : Providers
  selected : BranchProbe.LocalSource.StartupSelection sdk providers
  book : Selection.Book
  source : LocalHistory.RetainedSource sdk providers root book
  incumbent : Selection.Permitted book.limits book.current.active book.current.active
  available : ∃ t, t ∈ Selection.eligible book
  ranks : ∀ a ∈ book.tips, ∀ b ∈ book.tips, a.rank = b.rank → a = b

structure PublishHost {sdk root} (contest : Contest sdk root) where
  context : AttemptContext
  owner : context.owner = [contest.book.current.generation, contest.book.revision]
  operation : context.operation = some "workPublish"
  spool : Report.Attempts
  failed : IO.Ref Bool
  world : WorkerReplay.World
  job : Nat
  capacity : Nat
  live : LocalPhase → ReplayState
  refs : LocalDelivery.Host contest.providers live
  storage : LocalHistory.QuotedStorage live context spool failed capacity
  ready : ∀ tip (picked : Selection.nominate contest.book = .ok tip),
    let quote := LocalHistory.retainedMeasurement context false contest.selected contest.source picked
    let origin := ReplayOrigin.selected contest.book tip job 0 world
    live .ready ⟨quote.base,contest.book.current.generation⟩ origin.blocks job 0 world ∧
    origin.blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job ∧
    quote.rows.quota 0 ≤ capacity ∧
    ∀ t, live .ready (origin.terminal quote.result.book.current.active) [] (job + origin.blocks.length)
        (quote.rows.attempts.foldl rowCharge 0) t →
      ∃ cursor, RowHost spool failed t (quote.rows.attempts.foldl rowCharge 0)
        (fragmentBytes quote.rows.decision) cursor

/-- An eligible greatest-work winner, a freshly checked chronological suffix
from the real cut, and the same book installed after mandatory acknowledgement.
This says nothing about delivery of a later report to a peer. -/
def InstalledWinner {sdk root} (contest : Contest sdk root) (host : PublishHost contest) : Prop :=
  let book := contest.book
  ∃ tip, Selection.plan book = .ok (Selection.ticket book tip) ∧
    let key := Selection.ticket book tip
    let run : SelectionProbe.Session := ⟨book, some key⟩
    At (TypedSelection.runSealed contest.providers host.context host.spool host.failed run
      (.publish key none)) host.world (fun sealed _ =>
      let chosen := selectedInstall book.current (some run) sealed.1 sealed.2
      chosen.committed = true ∧ Selection.Matches chosen.controller.active tip.path ∧
      Selection.Greatest book.tips book.limits book.current.active tip ∧ StateInvariant chosen.controller.active.state ∧
      LocalHistory.SourceSpine (Valid sdk) root chosen.controller.active ∧
      ∃ base fresh, Branch.rewind book.current.generation book.current.active (Selection.handles book tip) = .ok base ∧
        Suffix base fresh chosen.controller.active ∧
        fresh.map Edge.source = (Selection.replacement book tip).map Candidate.source ∧
        ∀ e ∈ fresh, LocalHistory.Observed WorkerLocalExecution.interpretations contest.providers e)

theorem install_complete {sdk root} (contest : Contest sdk root) (host : PublishHost contest) :
    InstalledWinner contest host := by
  obtain ⟨tip,picked⟩ := LocalHistory.nominate_of_eligible contest.incumbent contest.available
  let book := contest.book
  let key := Selection.ticket book tip
  let run : SelectionProbe.Session := ⟨book, some key⟩
  let quote := LocalHistory.retainedMeasurement host.context false contest.selected contest.source picked
  obtain ⟨initial,room,funded,decision⟩ := host.ready tip picked
  obtain ⟨out,t,actual,same,published,retired,matchesTip,greatest,invariant,spine,marked,fresh⟩ :=
    LocalHistory.choose_retained (bytes := 0) (equihash := false) contest.selected host.refs contest.source
      picked initial room funded host.storage
  subst out
  obtain ⟨cursor,ops⟩ := decision t marked.1.1.1
  have best := Selection.choose_best (work := Selection.score) (rank := Selection.Tip.rank)
    (xs := Selection.eligible book) (Selection.nomination picked).1
  have member : tip ∈ book.tips := (Selection.eligible_iff.mp best.1).1
  have unique : ∀ a ∈ book.tips, a.rank = tip.rank → a = tip := fun a ha => contest.ranks a ha tip member
  obtain ⟨u,sealed⟩ := TypedSelection.publish_at (run := run) (capacity := host.capacity)
    (priorBytes := quote.rows.attempts.foldl rowCharge 0) unique picked actual retired ⟨cursor,funded,ops⟩
  have exactResult := WorkerSelected.selectedInstall_exact (run := run) (key := key) published
  refine ⟨tip, by simp only [Selection.plan, picked, Except.map], _,u,sealed,exactResult.2.2,?_⟩
  rw [exactResult.1]
  obtain ⟨edges,suffix,originals,observed⟩ := fresh
  exact ⟨matchesTip,greatest,invariant,spine,quote.base,edges,quote.restored,suffix,originals,observed⟩

open Zcash.Primitives JoinSplitPlan

/-- A nonempty original Sprout occurrence; no selected proof verdict is
part of this condition. Each ordinal is relative to the original block. -/
def HasOriginalPhgr (parent : State) (input : Input) : Prop :=
  ∀ scope, BranchProbe.LocalSource.Preparation parent input scope →
    ∃ target : Target, target.At scope.commitments.projection.view.transactions 0 ∧
      ∃ row ∈ exactProofs Blake2b256.hash scope.prepared target, row.input.revision = .phgr

def CheckedOriginalPhgr {sdk parent input} (site : Pending sdk parent input) : Prop :=
  ∃ scope, BranchProbe.LocalSource.Preparation parent input scope ∧
    ∃ target : Target, target.At scope.commitments.projection.view.transactions 0 ∧
      ∃ row ∈ exactProofs Blake2b256.hash scope.prepared target, row.input.revision = .phgr ∧
        PHGR.checkProof site.selected.phgr row.input.packed row.input.proof = .ok () ∧
        PHGR.HistoricalVerification site.selected.phgr row.input.packed row.input.proof

theorem validate_phgr {sdk parent input child} (source : Valid sdk parent input child)
    (occurrence : HasOriginalPhgr parent input) (site : Pending sdk parent input) (host : CheckHost site) :
    RetainedOriginal site host child ∧ CheckedOriginalPhgr site := by
  refine ⟨validate_complete source site host, ?_⟩
  obtain ⟨scope,_,_,edge⟩ := source
  obtain ⟨target,original,row,member,revision⟩ := occurrence scope edge.preparation
  have proof := (edge.originalRows site.selected.phgr site.selected.groth16).joinSplit.proofs target original row member
  simp only [LocalOriginalRows.ProofEquation, revision] at proof
  exact ⟨scope,edge.preparation,target,original,row,member,revision,
    PHGR.checkProof_iff_historical.mpr proof.2.historical,proof.2.historical⟩

export RedJubjub (historicalCoveredLocal_complete historicalCoveredLocalPrefix_complete
  historicalCoveredLocal_from_genesis)
export LocalHistory (from_genesis checked_prefix choose_retained seal_retained opened_of_publication)

end Zcash.Validator.Historical.Proofs
