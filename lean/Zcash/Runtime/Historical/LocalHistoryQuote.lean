module

public import Zcash.Runtime.Historical.LocalHistoryPublication
public import Zcash.Runtime.Historical.LocalDeliveryNeed
public import Zcash.Runtime.Historical.LocalDeliveryModel
import all Zcash.Runtime.Historical.WorkerDocumentProofs
import all Zcash.Chain.Historical.BranchExec
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerDocument WorkerAttempt WorkerAuthorization WorkerCompletion
open LocalDelivery (Capacity occurrenceCapacity TreeFunded TreeClock)
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement

/-- Quote the sealed value only at the original parent/candidate index of
the source-realized pure finisher. -/
@[no_expose] def quotedChecked {p providers equihash replay c x after}
    (plan : LocalPlan p providers equihash replay c.active.state x after) {out : Finished providers.checkAction}
    (_quoted : finishLocalProofs providers.checkAction providers.actionMode providers.localSapling p.blake
      p.sinsemilla p.pedersen plan.scope plan.finishedRows plan.sprout = .ok out) : Checked c x :=
  Checked.ofLocalProofs out

theorem checked_eq {p providers equihash replay c x after}
    (plan : LocalPlan p providers equihash replay c.active.state x after) {out : Finished providers.checkAction}
    (quoted : finishLocalProofs providers.checkAction providers.actionMode providers.localSapling p.blake
      p.sinsemilla p.pedersen plan.scope plan.finishedRows plan.sprout = .ok out) {ok : Checked c x}
    (same : out.result = ok.result) (sapling : ok.localAuthorization = same ▸ out.sapling)
    (action : ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩)) :
    ok = quotedChecked plan quoted := by
  cases ok
  cases out
  cases same
  simp only [quotedChecked,Checked.ofLocalProofs] at sapling action ⊢
  cases sapling
  cases action
  rfl

/-- A proof-indexed quotation of the exact production attempt serializers.
It is derived before storage using the pure selected source model; it does
not execute an IO attempt, write a receipt or install a predicted state. -/
inductive AttemptQuote (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (context : AttemptContext) :
    Controller → List Candidate → List (List ByteArray) → List Capacity → Controller → Prop where
  | here : AttemptQuote p providers equihash replay context c [] [] [] c
  | next {c x tail rows costs terminal after} (plan : LocalPlan p providers equihash replay c.active.state x after)
      (out : Finished providers.checkAction)
      (quoted : finishLocalProofs providers.checkAction providers.actionMode providers.localSapling p.blake p.sinsemilla
        p.pedersen plan.scope plan.finishedRows plan.sprout = .ok out)
      (ok : Checked c x) (same : out.result = ok.result)
      (sapling : ok.localAuthorization = same ▸ out.sapling)
      (action : ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩))
      (tailQuote : AttemptQuote p providers equihash replay context (install ok) tail rows costs terminal) :
      AttemptQuote p providers equihash replay context c (x :: tail)
        ((AttemptTrace.canonical context c x (.ok ok)).fragments :: rows) (occurrenceCapacity plan :: costs) terminal

theorem AttemptQuote.length {p providers equihash replay context c blocks rows costs terminal}
    (quoted : AttemptQuote p providers equihash replay context c blocks rows costs terminal) : rows.length = blocks.length := by
  induction quoted with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

theorem AttemptQuote.done {p providers equihash replay context c rows costs terminal}
    (quoted : AttemptQuote p providers equihash replay context c [] rows costs terminal) : c = terminal := by
  cases quoted
  rfl

theorem AttemptQuote.noCosts {p providers equihash replay context c rows costs terminal}
    (quoted : AttemptQuote p providers equihash replay context c [] rows costs terminal) : costs = [] := by
  cases quoted
  rfl

theorem AttemptQuote.spool {p providers equihash replay context c blocks rows costs terminal}
    (quoted : AttemptQuote p providers equihash replay context c blocks rows costs terminal) :
    (Capacity.total costs).spool = 0 := by
  induction quoted with
  | here => rfl
  | next plan _ _ _ _ _ _ _ ih =>
    change 0 + (Capacity.total _).spool = 0
    rw [ih]

/-- First obtain the chronology, per-row payload and terminal controller
from independent source plans. Both chosen pure model coordinates fit by
construction and have no influence on the emitted attempt payload. -/
theorem quote_from_source {source p providers equihash replay context c blocks final}
    (route : Itinerary source c.active.state blocks final)
    (realize : ∀ {before input after}, source before input after →
      WorkerAttempt.LocalSource p providers equihash replay before input after) :
    ∃ rows costs terminal, AttemptQuote p providers equihash replay context c blocks rows costs terminal ∧
      terminal.active.state = final := by
  generalize parent : c.active.state = before at route
  induction route generalizing c with
  | here => exact ⟨[],[],c,.here,parent⟩
  | @next before x after tail final first rest ih =>
    obtain ⟨plan⟩ := realize (parent.symm ▸ first)
    obtain ⟨out,ran,same⟩ := LocalDelivery.finish_unindexed plan
    have installed : (install (Checked.ofLocalProofs (c := c) (candidate := x) out)).active.state = after :=
      (congrArg MixedBlockValidation.Accepted.after same).trans plan.after_eq
    obtain ⟨rows,costs,terminal,quote,finalEq⟩ := ih installed
    exact ⟨_,_,terminal,.next plan out ran _ rfl rfl rfl quote,finalEq⟩

/-- A proof-indexed measurement of the actual selected source path.
The implementation is used only in proofs; the executable worker does not
perform a second validation or allocate a second spool. -/
structure AttemptMeasurement (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (context : AttemptContext) (before : Controller) (blocks : List Candidate) (after : State) where
  rows : List (List ByteArray)
  costs : List Capacity
  terminal : Controller
  quote : AttemptQuote p providers equihash replay context before blocks rows costs terminal
  state : terminal.active.state = after

noncomputable def measureRoute {source p providers equihash replay context c blocks final}
    (route : Itinerary source c.active.state blocks final)
    (realize : ∀ {before input after}, source before input after →
      WorkerAttempt.LocalSource p providers equihash replay before input after) :
    AttemptMeasurement p providers equihash replay context c blocks final :=
  Classical.choice (show Nonempty (AttemptMeasurement p providers equihash replay context c blocks final) from by
    obtain ⟨rows,costs,terminal,quote,state⟩ := quote_from_source (context := context) route realize
    exact ⟨⟨rows,costs,terminal,quote,state⟩⟩)

/-- At the origin, account for existing backing and the full exact spool
extent. Work and new backing for the fresh occurrences are reserved in order. -/
def commandOverhead (retained bytes extent : Nat) : Capacity :=
  { retained, spool := extent, output := extent - bytes }

def AttemptMeasurement.need {p providers equihash replay context before blocks after}
    (quote : AttemptMeasurement p providers equihash replay context before blocks after)
    (retained bytes extent : Nat) : Capacity :=
  (commandOverhead retained bytes extent).serial (Capacity.total quote.costs)

theorem AttemptMeasurement.spool {p providers equihash replay context before blocks after}
    (quote : AttemptMeasurement p providers equihash replay context before blocks after)
    (retained bytes extent : Nat) : (quote.need retained bytes extent).spool = extent := by
  change extent + (Capacity.total quote.costs).spool = extent
  rw [quote.quote.spool,Nat.add_zero]

/-- One debit per reached attempt. At a continuation these are the
remaining resources of the original reservation, not a fresh quota. -/
inductive Debit (initial : List Capacity) (available : Capacity) : Nat → List Capacity → Capacity → Prop where
  | start : Debit initial available 0 initial available
  | next {offset cost rest remaining} :
      Debit initial available offset (cost :: rest) remaining →
      cost.Covers remaining → Debit initial available (offset + 1) rest (remaining.spend cost)

/-- The measured physical service concerns only the returned checker row
at this ready cut and its next readiness phase. The quote, rather than a
successful write, establishes the capacity inequality. -/
def QuotedStorage (providers : Providers) (live : LocalPhase → ReplayState) (context : AttemptContext) (spool : Attempts)
    (failed : IO.Ref Bool) (capacity : Nat) (checker : Checker IO) : Prop :=
  ∀ c x tail job bytes (ok : Checked c x) s t next,
    live .ready c (x :: tail) job bytes s → checker c x s = .ok (.ok ok) t →
    live (.checked x) c tail (job + 1) bytes t → TreeClock providers next t →
    let trace := AttemptTrace.canonical context c x (.ok ok)
    rowCharge bytes trace.fragments ≤ capacity →
    ∃ cursor, RowHost spool failed t bytes (attemptDocumentBytes trace) cursor ∧
      ∀ u, persistPublication spool failed (attemptDocument context c x (.ok ok)) t = .ok true u →
        live .ready (install ok) tail (job + 1) (rowCharge bytes trace.fragments) u ∧ TreeClock providers next u

private theorem attemptPrefix_pending_eq {origin rows checker context spool failed pending c rest job bytes world}
    (prior : AttemptPrefix origin rows checker context spool failed pending c rest job bytes world) :
    origin.job ≤ job ∧ pending = rows.drop (job - origin.job) := by
  induction prior with
  | start => simp
  | @next row c x tail job bytes s reached t pending ok prior ran payload saved ih =>
    have le := ih.1
    refine ⟨le.trans (Nat.le_succ _),?_⟩
    have add : job + 1 - origin.job = (job - origin.job) + 1 := by omega
    rw [add, ← List.drop_drop, ← ih.2]
    rfl

/-- The ready phase retains the remaining quote at the exact issued count.
No external stage can issue from the checked-but-unacknowledged world. -/
def QuotedReady (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (live : LocalPhase → ReplayState) (context : AttemptContext) (origin : ReplayOrigin)
    (rows : CommandRows) (costs : List Capacity) (available : Capacity) (terminal : Controller) : ReplayState :=
  fun c rest job bytes world => TreeFunded providers live .ready c rest job bytes world ∧
    ∃ remaining balance, Debit costs available (job - origin.job) remaining balance ∧
      (Capacity.total remaining).Covers balance ∧
      AttemptQuote p providers equihash replay context c rest (rows.attempts.drop (job - origin.job)) remaining terminal

/-- Each row admitted by the precomputed quote is regenerated by the exact
worker, then appended to the reached spool. The append is not permitted
until its real contents agree with the source quotation. -/
theorem quoted_delivery {p providers check sdk live context spool failed equihash replay origin rows terminal
    capacity costs available}
    {source : State → Candidate → State → Prop} {observed : Edge → Prop}
    (selected : LocalDelivery.Selection check sdk providers) (meaning : LocalDelivery.Meaning p)
    (host : LocalDelivery.Host providers live)
    (sourceStep : CheckedDelivery (LocalLive (TreeFunded providers live) (rows.quota origin.bytes) .ready)
      (fun input => LocalLive (TreeFunded providers live) (rows.quota origin.bytes) (.checked input)) source observed origin.limit
      (attemptWith providers origin.limit (configured providers equihash replay)))
    (funded : rows.attempts.foldl rowCharge origin.bytes ≤ capacity)
    (storage : QuotedStorage providers live context spool failed capacity
      (attemptWith providers origin.limit (configured providers equihash replay))) :
    EdgeDelivery (AttemptReady (QuotedReady p providers equihash replay live context origin rows costs available terminal)
      HistoryStaged.jobBound origin rows (attemptWith providers origin.limit (configured providers equihash replay))
      context spool failed) source observed origin.limit
      (persistAttempt context spool failed (attemptWith providers origin.limit (configured providers equihash replay))) := by
  intro c x tail after s job bytes permitted initial room
  obtain ⟨⟨⟨live,_,_,ledger,covered,quote⟩,jobRoom,space⟩,pending,prior⟩ := initial
  have position := attemptPrefix_pending_eq prior
  rw [← position.2] at quote
  cases quote with
  | @next _ _ _ pending costs _ afterQuote plan out pureQuote prediction sameResult predictedSapling predictedAction tailQuote =>
    have charged := (show ((occurrenceCapacity plan).serial (Capacity.total costs)).Covers _ from covered).split
    obtain ⟨ok,t,ran,checked,_,_,_,noteJob,chosen,noteABI,model,same,locSapling,locAction⟩ :=
      LocalDelivery.attempt_exact selected meaning host plan ⟨live,jobRoom,space⟩ room
    rw [LocalDelivery.localModel_unindexed plan jobRoom.next.1 noteABI] at model
    have eq := Except.ok.inj (model.symm.trans pureQuote)
    subst out
    have exactOk := (checked_eq plan pureQuote same locSapling locAction).trans
      (checked_eq plan pureQuote sameResult predictedSapling predictedAction).symm
    subst ok
    obtain ⟨actual,w,other,_,afterEq,seen⟩ := sourceStep c x tail after s job bytes permitted ⟨live,jobRoom,space⟩ room
    rw [ran] at other
    obtain ⟨eq,rfl⟩ := EST.Out.ok.inj other
    cases Except.ok.inj eq
    let trace := AttemptTrace.canonical context c x (.ok prediction)
    have quotedFit : rowCharge bytes trace.fragments ≤ rows.attempts.foldl rowCharge origin.bytes :=
      prior.attempt_charge_le (rows := rows)
    have fits : rowCharge bytes trace.fragments ≤ rows.quota origin.bytes := quotedFit.trans (Nat.le_add_right _ _)
    obtain ⟨checkedPhase,clock,clockReads,clockRoom⟩ := checked.1
    obtain ⟨cursor,physical,ack⟩ := storage c x tail job bytes prediction s t clock live.1 ran checkedPhase clockReads
      (quotedFit.trans funded)
    have space : RowPrimitives spool failed capacity t bytes (attemptDocumentBytes trace) cursor :=
      ⟨by simpa only [rowCharge,attemptDocumentBytes] using quotedFit.trans funded,physical⟩
    obtain ⟨u,saved⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
    have next := AttemptPrefix.next prior ran rfl saved
    obtain ⟨acknowledged,clockPreserved⟩ := ack u saved
    refine ⟨_,u,_,persistAttempt_at ran saved,⟨⟨⟨⟨acknowledged,clock,clockPreserved,clockRoom⟩,?_⟩,
      checked.2.1,fits⟩,_,next⟩,afterEq,seen⟩
    refine ⟨_,_,?_,charged.2,?_⟩
    · have h : job + 1 - origin.job = (job - origin.job) + 1 := by have := position.1; omega
      exact h ▸ Debit.next ledger charged.1
    · rw [← (attemptPrefix_pending_eq next).2]
      exact tailQuote

/-- With the source-measured prefix and physical availability, the ordinary
sequential action spools each exact row once. The result carries the
acknowledged size at the real terminal controller. -/
theorem measured_cut {p providers check sdk live context spool failed equihash replay origin rows terminal final costs}
    {capacity overhead : Capacity}
    {source : State → Candidate → State → Prop} {observed : Edge → Prop} {base}
    (selected : LocalDelivery.Selection check sdk providers) (meaning : LocalDelivery.Meaning p)
    (host : LocalDelivery.Host providers live)
    (cut : rewind origin.before.generation origin.before.active origin.keys = .ok base)
    (route : Itinerary source base.state origin.blocks final)
    (quote : AttemptQuote p providers equihash replay context ⟨base,origin.before.generation⟩
      origin.blocks rows.attempts costs terminal)
    (step : CheckedDelivery (LocalLive (TreeFunded providers live) (rows.quota origin.bytes) .ready)
      (fun input => LocalLive (TreeFunded providers live) (rows.quota origin.bytes) (.checked input)) source observed origin.limit
      (attemptWith providers origin.limit (configured providers equihash replay)))
    (initial : TreeFunded providers live .ready ⟨base,origin.before.generation⟩
      origin.blocks origin.job origin.bytes origin.world)
    (issuances : origin.blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound origin.job)
    (extentCovers : rows.attempts.foldl rowCharge origin.bytes ≤ overhead.spool)
    (funded : (overhead.serial (Capacity.total costs)).Covers capacity)
    (storage : QuotedStorage providers live context spool failed capacity.spool
      (attemptWith providers origin.limit (configured providers equihash replay))) :
    let checker := attemptWith providers origin.limit (configured providers equihash replay)
    let ready := QuotedReady p providers equihash replay live context origin rows costs
      (capacity.spend overhead) terminal
    At (switchM (persistAttempt context spool failed checker) origin.before origin.keys origin.blocks)
      origin.world (fun out t => out.failure = none ∧ out.progress = origin.blocks.length ∧
        out.published.active.state = final ∧ out.published.active = terminal.active ∧
        out.published.generation = origin.before.generation + max origin.blocks.length 1 ∧
        AttemptReady ready HistoryStaged.jobBound origin rows checker context spool failed
          (origin.terminal out.published.active) [] (origin.job + origin.blocks.length)
          (rows.attempts.foldl rowCharge origin.bytes) t ∧
        ∃ fresh, Suffix base fresh out.published.active ∧ fresh.map Edge.source = origin.blocks.map Candidate.source ∧
          ∀ edge ∈ fresh, observed edge) := by
  let checker := attemptWith providers origin.limit (configured providers equihash replay)
  let available := capacity.spend overhead
  let ready := QuotedReady p providers equihash replay live context origin rows costs available terminal
  have spoolFits : rows.attempts.foldl rowCharge origin.bytes ≤ capacity.spool :=
    extentCovers.trans funded.split.1.2.2.2.2.2.1
  have delivery := quoted_delivery (rows := rows) (terminal := terminal) (costs := costs) (available := available)
    selected meaning host step spoolFits storage
  have initialPhase : ready ⟨base,origin.before.generation⟩ origin.blocks origin.job origin.bytes origin.world := by
    refine ⟨initial,costs,available,?_,funded.split.2,?_⟩
    · simpa only [Nat.sub_self] using (Debit.start (initial := costs) (available := available))
    · simpa only [Nat.sub_self,List.drop_zero] using quote
  have start : AttemptReady ready HistoryStaged.jobBound origin rows checker context spool failed
      ⟨base,origin.before.generation⟩ origin.blocks origin.job origin.bytes origin.world :=
    ⟨WorkerResources.initialLive initialPhase issuances (rows.initial_le origin.bytes),_,.start cut⟩
  refine (switch_from_source cut route delivery start (Nat.le_refl _)).weaken ?_
  rintro out t ⟨⟨bytes,done⟩,ok,count,after,generation,fresh,path,originals,seen⟩
  obtain ⟨_,_,_,_,quoted⟩ := done.1.1.2
  have exactTerminal := quoted.done
  obtain ⟨pending,prior⟩ := done.2
  have measured := acknowledged_attempt_bytes (rows := rows) prior rfl quote.length
  have active := congrArg Controller.active exactTerminal
  exact ⟨ok,count,after,active,generation,measured ▸ done,fresh,path,originals,seen⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
