import Zcash.Validator.Historical.PublicationOutcomes

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local syntax "unfoldHistoricalAt " ident " at " ident : tactic
macro_rules
  | `(tactic| unfoldHistoricalAt $n:ident at $hyp:ident) => do
    let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
      `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
    `(tactic| unfold $id:ident at $hyp:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId.eraseMacroScopes)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

/-- The active rank names the same original occurrences and consensus
coordinates, not necessarily the same operational issuance journal. -/
def ActiveRank (i : Index) : Prop :=
  ∃ path, Selection.findTip i.book i.rank = some ⟨i.rank,path⟩ ∧ Selection.Matches i.book.current.active path

/-- Each prefix of a retained contender has a retained rank. Policy can
exclude a retained rank from selection without deleting that rank. -/
def PrefixRanks (i : Index) : Prop :=
  ∀ tip ∈ i.book.tips, ∀ n ≤ tip.path.records.length,
    ∃ rank path, Selection.findTip i.book rank = some ⟨rank,path⟩ ∧
      Selection.originals path = (Selection.originals tip.path).take n

theorem Registry.tipByRank {sdk root i tip} (registry : Registry sdk root i) (member : tip ∈ i.book.tips) :
    Selection.findTip i.book tip.rank = some tip := by
  cases hit : Selection.findTip i.book tip.rank with
  | none =>
    have absent := List.find?_eq_none.mp hit tip member
    simp at absent
  | some other =>
    exact congrArg some (registry.unique other (findTip_member hit) tip member (findTip_rank hit))

theorem ActiveRank.of_same {i j} (before : ActiveRank i) (tips : j.book.tips = i.book.tips)
    (rank : j.rank = i.rank) (active : j.book.current.active = i.book.current.active) : ActiveRank j := by
  simpa only [ActiveRank,Selection.findTip,tips,rank,active] using before

theorem ActiveRank.ofRetains {i j} (before : ActiveRank i) (kept : Retains i j) : ActiveRank j :=
  before.of_same kept.tips kept.rank kept.active

theorem ActiveRank.genesis {i root} (rank : i.rank = 0) (state : i.state = root)
    (records : i.book.current.active.records = []) (hit : Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩) :
    ActiveRank i := by
  have active : i.book.current.active = ⟨root,[]⟩ := by
    have eq (p : Path) : p = ⟨p.state,p.records⟩ := by cases p; rfl
    change i.book.current.active.state = root at state
    exact (eq _).trans ((congrArg (fun s => (⟨s,i.book.current.active.records⟩ : Path)) state).trans
      (congrArg (fun r => (⟨root,r⟩ : Path)) records))
  exact ⟨⟨root,[]⟩,by simpa only [rank] using hit,by rw [active]; exact ⟨rfl, ConsensusEq.refl _⟩⟩

theorem ActiveRank.ready {i} (rank : ActiveRank i)
    (permitted : Selection.Permitted i.book.limits i.book.current.active i.book.current.active) : SelectionReady i := by
  obtain ⟨path,hit,matched⟩ := rank
  exact ⟨permitted,⟨⟨i.rank,path⟩,findTip_member hit,(Selection.permitted_match matched).mp permitted⟩⟩

theorem ActiveRank.ready_or_refused {i} (rank : ActiveRank i) :
    SelectionReady i ∨ ∃ status, Selection.plan i.book = .error status ∧
      (status = .empty ∨ status = .activeExcluded) := by
  by_cases permitted : Selection.Permitted i.book.limits i.book.current.active i.book.current.active
  · exact .inl (rank.ready permitted)
  · cases winner : Selection.winner i.book with
    | none => exact .inr ⟨.empty,by simp [Selection.plan,Selection.nominate,winner,Except.map],.inl rfl⟩
    | some tip =>
      have excluded := Selection.excluded permitted winner
      exact .inr ⟨.activeExcluded,by simp [Selection.plan,excluded,Except.map],.inr rfl⟩

theorem PrefixRanks.of_same {i j} (prefixes : PrefixRanks i) (tips : j.book.tips = i.book.tips) : PrefixRanks j := by
  simpa only [PrefixRanks,Selection.findTip,tips] using prefixes

theorem PrefixRanks.genesis {i root} (tips : i.book.tips = [⟨0,⟨root,[]⟩⟩]) : PrefixRanks i := by
  intro tip member n bound
  rw [tips] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨0,⟨root,[]⟩,by simp [Selection.findTip,tips],by simp [Selection.originals]⟩

/-- An admitted child adds just the final occurrence of its represented
parent. All shorter prefixes remain findable by the old ranks. -/
theorem PrefixRanks.add {sdk root i j rank path child edge} (prefixes : PrefixRanks i)
    (after : Registry sdk root j)
    (parent : Selection.findTip i.book rank = some ⟨rank,path⟩)
    (tips : j.book.tips = child :: i.book.tips) (records : child.path.records = edge :: path.records) :
    PrefixRanks j := by
  have keep : ∀ tip ∈ i.book.tips, tip ∈ j.book.tips := fun tip mem => by simp [tips, mem]
  have getPrefix (tip : Selection.Tip) (mem : tip ∈ i.book.tips) (n) (bound : n ≤ tip.path.records.length) :
      ∃ rank path, Selection.findTip j.book rank = some ⟨rank,path⟩ ∧
        Selection.originals path = (Selection.originals tip.path).take n := by
    obtain ⟨rank,path,hit,originals⟩ := prefixes tip mem n bound
    exact ⟨rank,path,after.tipByRank (keep _ (findTip_member hit)),originals⟩
  intro tip member n bound
  rw [tips] at member
  rcases List.mem_cons.mp member with rfl | mem
  · by_cases short : n ≤ path.records.length
    · obtain ⟨previous,shorter,hit,originals⟩ := getPrefix ⟨rank,path⟩ (findTip_member parent) n short
      have length : n ≤ (path.records.reverse.map Edge.source).length := by simpa using short
      refine ⟨previous,shorter,hit,?_⟩
      simpa only [Selection.originals,records,List.reverse_cons,List.map_append,List.take_append_of_le_length length]
        using originals
    · have length : n = tip.path.records.length := by simp only [records,List.length_cons] at bound ⊢; omega
      have member : tip ∈ j.book.tips := by simp [tips]
      exact ⟨tip.rank,tip.path,after.tipByRank member,by
        rw [length,← show (Selection.originals tip.path).length = tip.path.records.length by simp [Selection.originals]]
        rw [List.take_length]⟩
  · exact getPrefix tip mem n bound

/-- Source functionality identifies the state at a common occurrence
sequence; it does not identify private replay issuances. -/
theorem CheckedPath.state_eq {sdk provider root a b}
    (selected : BranchProbe.LocalSource.StartupSelection sdk provider)
    (left : CheckedPath sdk provider root a) (right : CheckedPath sdk provider root b)
    (originals : Selection.originals a = Selection.originals b) : a.state = b.state := by
  let candidates := a.records.reverse.map fun e => (⟨e.source,e.result.receipts⟩ : Candidate)
  have route (p : Path) (history : CheckedPath sdk provider root p)
      (same : Selection.originals p = Selection.originals a) :
      LocalHistory.Route (Valid sdk) root candidates p.state :=
    LocalHistory.route_of_suffix history.source.records
      (fun e mem => history.source.accepted e (List.mem_reverse.mp mem)) (by simpa [candidates,Selection.originals,Function.comp_def] using same)
  exact LocalHistory.Route.deterministic (fun l r => l.deterministic r selected)
    (route a left rfl) (route b right originals.symm)

private theorem suffix_at_cut {base fresh tip} (spine : Suffix base fresh tip) (n : Nat)
    (within : n ≤ fresh.length) :
    ∃ cut, Suffix base (fresh.take n) cut ∧ Suffix cut (fresh.drop n) tip := by
  induction spine with
  | here => exact ⟨_, by simpa using Suffix.here (base := base), by simpa using Suffix.here (base := base)⟩
  | @next earlier parent issued input result spine ih =>
    by_cases prior : n ≤ earlier.length
    · obtain ⟨cut,left,right⟩ := ih prior
      rw [List.take_append_of_le_length prior, List.drop_append_of_le_length prior]
      exact ⟨cut,left,.next right⟩
    · have length : n = (earlier ++ [(⟨issued,input,parent.state,result⟩ : Edge)]).length := by
        simp only [List.length_append,List.length_singleton] at within ⊢
        omega
      rw [length,List.take_length,List.drop_length]
      exact ⟨_,.next spine,.here⟩

/-- The actual active journal can be undone to the maximal shared original
prefix. The detached suffix and the surviving checked evidence are exact. -/
structure CommonCut (sdk : Deployment) (root : State) (i : Index) (tip : Selection.Tip) (base : Path) : Prop where
  undo : Branch.rewind i.generation i.book.current.active (Selection.handles i.book tip) = .ok base
  checked : CheckedPath sdk i.provider root base
  length : base.records.length = Selection.cut i.book.current.active tip.path
  originals : Selection.originals base = (Selection.originals tip.path).take (Selection.cut i.book.current.active tip.path)
  detached : Suffix base (i.book.current.active.records.reverse.drop (Selection.cut i.book.current.active tip.path))
    i.book.current.active

theorem Registry.commonCut {sdk root i} (registry : Registry sdk root i) (tip : Selection.Tip) :
    ∃ base, CommonCut sdk root i tip base := by
  let active := i.book.current.active
  let n := Selection.cut active tip.path
  have bound : n ≤ active.records.length := (Selection.cut_bounds active tip.path).1
  obtain ⟨base,prior,detached⟩ := suffix_at_cut registry.active.source.records n (by simpa using bound)
  have records : base.records = (active.records.reverse.take n).reverse := by
    simpa only [List.append_nil] using LocalHistory.records_of_suffix prior
  have subset : ∀ e ∈ base.records, e ∈ active.records := by
    intro e mem
    rw [records] at mem
    exact List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp mem))
  have removed : (active.records.reverse.drop n).reverse = active.records.take (active.records.length - n) := by
    rw [List.reverse_drop,List.reverse_reverse,List.length_reverse]
  have undo := detached.restore_all i.generation
  rw [removed] at undo
  refine ⟨base,undo,⟨⟨?_,fun e mem => registry.active.source.accepted e (subset e mem)⟩,
    fun e mem => registry.active.observed e (subset e mem)⟩,?_,?_,detached⟩
  · simpa only [records,List.reverse_reverse] using prior
  · rw [records,List.length_reverse,List.length_take,List.length_reverse,Nat.min_eq_left bound]
  · calc
      Selection.originals base = (Selection.originals active).take n := by
        simp only [Selection.originals,records,List.reverse_reverse,List.map_take]
      _ = _ := Selection.cut_prefix active tip.path

/-- Under prefix retention, the actual rewind base of a contender is also
addressable by a retained rank, possibly with an earlier issuance journal. -/
theorem LiveAt.retainedCommonCut {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (prefixes : PrefixRanks i) {tip : Selection.Tip} (member : tip ∈ i.book.tips) :
    ∃ base rank path, CommonCut sdk root i tip base ∧ Selection.findTip i.book rank = some ⟨rank,path⟩ ∧
      Selection.originals base = Selection.originals path ∧ base.state = path.state := by
  obtain ⟨base,common⟩ := live.registry.commonCut tip
  obtain ⟨rank,path,hit,originals⟩ := prefixes tip member _ (Selection.cut_bounds _ _).2
  obtain ⟨selected⟩ := live.selection
  have same := common.originals.trans originals.symm
  exact ⟨base,rank,path,common,hit,same,common.checked.state_eq selected (live.registry.tips _ (findTip_member hit)) same⟩

/-- Resolve the common ancestor through the actual public retained lookup.
Its returned capability uses this handle's owner key and names the exact
consensus state of the incumbent's undo cut. -/
theorem retained_commonCut_complete {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (prefixes : PrefixRanks i) {tip : Selection.Tip} (member : tip ∈ i.book.tips) :
    ∃ base rank path, CommonCut sdk root i tip base ∧ Selection.originals base = Selection.originals path ∧
      At (retained h rank) s (fun out t => ∃ value, out = .ok value ∧ value.rank = rank ∧
        value.state = base.state ∧ RetainedAt h i value path ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨base,rank,path,common,hit,originals,same⟩ := live.retainedCommonCut prefixes member
  exact ⟨base,rank,path,common,originals,(retained_complete live hit).weaken (by
    rintro _ _ ⟨value,out,rank,found,after⟩
    exact ⟨value,out,rank,found.child.trans same.symm,found,after⟩)⟩

/-- Readiness for an undo: the source-certified base, rather than a
successful executor or spool result, and the two public policy checks. -/
structure RewindReady (sdk : Deployment) (root : State) (i : Index) (rank : Nat) (path : Path) : Type where
  base : Path
  common : CommonCut sdk root i ⟨rank,path⟩ base
  incumbent : Selection.Permitted i.book.limits i.book.current.active i.book.current.active
  target : Selection.Permitted i.book.limits i.book.current.active path
  ancestor : Selection.cut i.book.current.active path = path.records.length
  same : base.state = path.state

-- The witness contains only the uniquely determined pure cut.
noncomputable def rewindReady_of_ancestor {memory sdk root h i s value path}
    (live : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i value path)
    (incumbent : Selection.Permitted i.book.limits i.book.current.active i.book.current.active)
    (target : Selection.Permitted i.book.limits i.book.current.active path)
    (ancestor : Selection.cut i.book.current.active path = path.records.length) : RewindReady sdk root i value.rank path := by
  let cut := live.registry.commonCut ⟨value.rank,path⟩
  let base := Classical.choose cut
  have common : CommonCut sdk root i ⟨value.rank,path⟩ base := Classical.choose_spec cut
  have originals : Selection.originals base = Selection.originals path := by
    rw [common.originals]
    change (Selection.originals path).take (Selection.cut i.book.current.active path) = _
    rw [ancestor,← show (Selection.originals path).length = path.records.length by simp [Selection.originals],List.take_length]
  exact ⟨base,common,incumbent,target,ancestor, common.checked.state_eq (Classical.choice live.selection)
    (live.registry.tips _ (findTip_member targetAt.hit)) originals⟩

def configureDecision (i : Index) (limits : Limits) : SelectionProbe.Transition :=
  ⟨some {i.run with book := Selection.configure i.book limits},.checked,none,0,false,none⟩

private def rewindBook (i : Index) (base : Path) : Selection.Book :=
  {i.book with current := ⟨base,i.generation + 1⟩}

def rewindDecision (i : Index) (rank : Nat) (base : Path) : SelectionProbe.Transition :=
  ⟨some {i.run with book := rewindBook i base},.checked,some rank,0,decide (base.state.height < i.state.height),none⟩

private theorem RewindReady.matched (ready : RewindReady sdk root i rank path) : Selection.Matches ready.base path := by
  constructor
  · rw [ready.common.originals]
    change (Selection.originals path).take (Selection.cut i.book.current.active path) = _
    rw [ready.ancestor,← show (Selection.originals path).length = path.records.length by simp [Selection.originals],
      List.take_length]
  · rw [ready.same]; exact ConsensusEq.refl _

private theorem RewindReady.reached (ready : RewindReady sdk root i rank path)
    (target : Selection.findTip i.book rank = some ⟨rank,path⟩) :
    Selection.rewindKnown i.book rank = .ok (rewindBook i ready.base) := by
  simp [Selection.rewindKnown,target,Selection.assess_iff.mpr ready.incumbent,
    Selection.assess_iff.mpr ready.target,ready.ancestor,ready.common.undo,ready.matched,rewindBook,pure,Except.pure]

/-- The exact book change and diagnostic from the real policy operation.
The saved ticket is left in the internal slot but its revision is stale. -/
structure ConfiguredAt (i j : Index) (limits : Limits) : Prop where
  book : j.book = Selection.configure i.book limits
  rank : j.rank = i.rank
  provider : j.provider = i.provider
  saved : j.run.saved = i.run.saved
  nomination : j.nomination = i.nomination
  report : ∃ delivery, ReportedAt i j (.configure limits) false 0 delivery

def nominationAfter (command : SelectionProbe.Command) (invocation nomination : Nat) : Nat :=
  match command with | .plan => invocation | _ => nomination

/-- Mandatory decision failure preserves the incumbent, ranks, limits and
revision, and clears the saved ticket while retiring the old generation. -/
structure DecisionWithheldAt (i j : Index) (command : SelectionProbe.Command) : Prop where
  kept : Retains i j
  generation : j.generation = i.generation + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  saved : j.run.saved = none
  report : ∃ delivery, ReportedAt i j command false 0 delivery
  nomination : j.nomination = nominationAfter command i.invocation i.nomination

/-- Failure of the one mandatory row of a no-attempt decision. -/
def DecisionDenial (memory : Memory) (entry : World) (h : Handle) (i : Index) (command : SelectionProbe.Command)
    (step : SelectionProbe.Transition) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∀ row, selectionEvidence i.book.current (some i.run) context.operation
      (historicalOutcome context.invocation context.owner context.operation) step = some row →
      DecisionDenied spool failed row t

def DecisionService (memory : Memory) (entry : World) (h : Handle) (i : Index) (command : SelectionProbe.Command)
    (step : SelectionProbe.Transition) (saved : Bool) : Prop :=
  if saved then DecisionStorage memory entry h i command step else DecisionDenial memory entry h i command step

private theorem decision_seal {entry} {memory h i command step saved s spool failed ctx t}
    (host : DecisionService memory entry h i command step saved) (held : CommandLock memory h entry s)
    (started : Started s i.provider i.invocation [i.generation,i.revision] command spool failed ctx t)
    (execute : TypedSelection.execute i.provider ctx spool failed i.run command t = .ok step t)
    (required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row) :
    ∃ u, TypedSelection.runSealed i.provider ctx spool failed i.run command t = .ok (step,saved) u := by
  obtain ⟨row,need⟩ := required
  cases saved
  · obtain ⟨u,denied⟩ := (host s spool failed ctx t held started row need).returned
    exact ⟨u,by simp [TypedSelection.runSealed,sealSelected,bindIO,EST.bind,execute,need,denied,pureIO]⟩
  · obtain ⟨_,_,space⟩ := host s spool failed ctx t held started
    let trace := SelectionDecisionTrace.canonical i.book.current
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step
    obtain ⟨u,stored⟩ := space.record (fun w _ => selectionEvidence_append (trace := trace) need w)
    exact ⟨u,sealSelected_at execute need stored⟩

def decisionSession (i : Index) (next : SelectionProbe.Session) (saved : Bool) : SelectionProbe.Session :=
  if saved then next else ⟨{i.book with current := rollback i.book.current next.book.current},none⟩

structure DecisionFinished (i j : Index) (after : RawLive) (command : SelectionProbe.Command)
    (step : SelectionProbe.Transition) (saved : Bool) (delivery : Delivery) : Prop where
  selected : SelectedAt j after
  provider : j.provider = i.provider
  rank : j.rank = if saved && step.committed then step.rank.getD i.rank else i.rank
  nomination : j.nomination = nominationAfter command i.invocation i.nomination
  report : ReportedAt i j command (saved && step.committed) step.progress delivery

theorem performDecision_at {entry} {memory h i live s command step next saved}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Delivery → Except Error α}
    (old : SelectedAt i live) (available : memory.available s) (held : CommandLock memory h entry s)
    (storage : DecisionService memory entry h i command step saved) (finalize : Finalize memory entry h i command)
    (proposed : step.next = some next)
    (execute : ∀ spool failed ctx t, TypedSelection.execute i.provider ctx spool failed i.run command t = .ok step t)
    (required : ∀ ctx : AttemptContext, ctx.operation = some command.name →
      ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row) :
    At ((historical% perform) live i.run command answer) s (fun (after,out) t =>
      WriteAt memory (handleCell h).mutex live after t ∧ ∃ j delivery, j.run = decisionSession i next saved ∧
        DecisionFinished i j after command step saved delivery ∧
        out = answer after j.run step saved delivery) := by
  let certified := fun (pair : RawLive × Except Error α) =>
    ∃ j delivery, j.run = decisionSession i next saved ∧
      DecisionFinished i j pair.1 command step saved delivery ∧
      pair.2 = answer pair.1 j.run step saved delivery
  refine perform_at (post := certified) available old.2.1 old.2.2 (fun spool failed ctx t started => ?_)
  have provider : i.provider = live.provider := congrArg Index.provider old.1
  have invocation : i.invocation = live.invocation := congrArg Index.invocation old.1
  have physical : Started s i.provider i.invocation [i.generation,i.revision] command spool failed ctx t := by
    simpa only [provider,invocation] using started
  obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
  have op : ctx.operation = some command.name := congrArg AttemptContext.operation contextEq
  obtain ⟨w,sealed⟩ := decision_seal storage held physical (execute spool failed ctx t) (required ctx op)
  obtain ⟨output,services⟩ := finalize live old s spool failed ctx t held physical (step,saved) w sealed
  let run := decisionSession i next saved
  let after := finishCommand live command ctx step saved output
  let j := indexOf after run
  have chosen : (selectedInstall live.actor.controller live.actor.selection step saved).selection = some run := by
    cases saved <;> simp [selectedInstall,old.2.1,old.2.2,proposed,run,decisionSession]
  have coords := finishCoordinates (command := command) (context := ctx) (output := output) chosen
  have rankEq : j.rank = if saved && step.committed then step.rank.getD i.rank else i.rank := by
    change (if saved && step.committed then step.rank.getD live.rank else live.rank) = _
    rw [show live.rank = i.rank from (congrArg Index.rank old.1).symm]
  have nominationEq : j.nomination = nominationAfter command i.invocation i.nomination := by
    change nominationAfter command live.invocation live.nomination = _
    rw [← invocation, ← show i.nomination = live.nomination from congrArg Index.nomination old.1]
  refine ⟨(step,saved),w,?_,output,services,run,chosen,j,outputDelivery output,rfl,
    ⟨coords,provider.symm,rankEq,nominationEq,finishReported old coords op (congrArg AttemptContext.invocation contextEq)⟩,rfl⟩
  simpa only [provider] using sealed

theorem DecisionFinished.live {memory sdk root h i j s t after command step saved delivery}
    (done : DecisionFinished i j after command step saved delivery) (before : LiveAt memory sdk root h i s)
    (stored : memory.cell (handleCell h) (some after) t) (registry : Registry sdk root j) :
    LiveAt memory sdk root h j t :=
  (sessionPrivate% LiveAt.mk) ⟨after,stored,done.selected⟩ (done.provider.symm ▸ before.selection) registry

private theorem Registry.ofCut {sdk root i j base} (before : Registry sdk root i)
    (provider : j.provider = i.provider) (tips : j.book.tips = i.book.tips)
    (notices : j.book.notices = i.book.notices) (active : j.book.current.active = base)
    (path : CheckedPath sdk i.provider root base) : Registry sdk root j := by
  refine ⟨before.invariant,before.work,?_,?_,?_,?_⟩
  · rw [provider,active]; exact path
  · rw [provider,tips]; exact before.tips
  · rw [tips,notices]; exact before.bounded
  · rw [tips]; exact before.unique

theorem DecisionFinished.withheld {i j after command next step delivery}
    (done : DecisionFinished i j after command step false delivery)
    (run : j.run = decisionSession i next false)
    (generation : next.book.current.generation ≤ i.generation + 1) (progress : step.progress = 0) :
    DecisionWithheldAt i j command := by
  have book : j.book = {i.book with current := ⟨i.book.current.active,i.generation + 1⟩} := by
    change j.run.book = _
    rw [run]
    simp [decisionSession,rollback,Nat.max_eq_left generation]
  exact ⟨⟨done.provider,by rw [book],by rw [book],by rw [book],by rw [book],done.rank⟩,
    congrArg (·.current.generation) book,by change j.book.revision = i.book.revision; rw [book],
    by rw [book],congrArg SelectionProbe.Session.saved run,
    ⟨delivery, by simpa only [Bool.false_and,progress] using done.report⟩,done.nomination⟩

private theorem configure_at {memory sdk root h i s limits saved}
    (current : LiveAt memory sdk root h i s)
    (host : DecisionService memory s h i (.configure limits) (configureDecision i limits) saved)
    (finalize : Finalize memory s h i (.configure limits)) :
    At (configure h limits) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      if saved then out = .ok () ∧ ConfiguredAt i j limits
      else out = .error (.operational .spool "mandatory spool") ∧ DecisionWithheldAt i j (.configure limits)) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  let cmd : SelectionProbe.Command := .configure limits
  let next : SelectionProbe.Session := {i.run with book := Selection.configure i.book limits}
  let step := configureDecision i limits
  let answer := fun (_ : RawLive) (selected : SelectionProbe.Session) (step : SelectionProbe.Transition)
      (saved : Bool) (_ : Delivery) =>
    if saved then (historical% configureResult) selected step else .error (.operational .spool "mandatory spool")
  unfold configure
  refine (withLive_entry cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock available
  unfoldHistorical checked
  have execute spool failed ctx t : TypedSelection.execute i.provider ctx spool failed i.run cmd t =
      .ok step t := by rfl
  have required (ctx : AttemptContext) (_ : ctx.operation = some cmd.name) :
      ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
    simp [selectionEvidence,step,configureDecision,Selection.configure,bne]
  refine (performDecision_at (answer := answer) (next := next) ⟨coordinates,session,controller⟩ available lock.direct
    host finalize rfl execute required).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,delivery,run,done,returned⟩
  refine ⟨held,fun _ stored _ => ?_⟩
  cases saved
  · have footprint := done.withheld run (show i.generation ≤ i.generation + 1 by omega) rfl
    exact ⟨j,done.live current stored (current.registry.ofRetains footprint.kept),returned,footprint⟩
  · have book : j.book = Selection.configure i.book limits := congrArg SelectionProbe.Session.book run
    have registry := current.registry.ofCut done.provider (by rw [book,Selection.configure])
      (by rw [book,Selection.configure]) (by rw [book,Selection.configure]) current.registry.active
    exact ⟨j,done.live current stored registry,returned,book,done.rank,done.provider,
      congrArg SelectionProbe.Session.saved (a₂ := decisionSession i next true) run,
      done.nomination,delivery,done.report⟩

theorem configure_complete {memory sdk root h i s limits}
    (current : LiveAt memory sdk root h i s)
    (host : DecisionStorage memory s h i (.configure limits) (configureDecision i limits))
    (finalize : Finalize memory s h i (.configure limits)) :
    At (configure h limits) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      out = .ok () ∧ ConfiguredAt i j limits) :=
  configure_at (saved := true) current host finalize

theorem configure_spool_denied {memory sdk root h i s limits}
    (current : LiveAt memory sdk root h i s)
    (host : DecisionDenial memory s h i (.configure limits) (configureDecision i limits))
    (finalize : Finalize memory s h i (.configure limits)) :
    At (configure h limits) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      out = .error (.operational .spool "mandatory spool") ∧ DecisionWithheldAt i j (.configure limits)) :=
  configure_at (saved := false) current host finalize

theorem ConfiguredAt.activeRank {i j limits} (changed : ConfiguredAt i j limits) (before : ActiveRank i) :
    ActiveRank j :=
  before.of_same (by rw [changed.book,Selection.configure]) changed.rank (by rw [changed.book,Selection.configure])

theorem ConfiguredAt.prefixRanks {i j limits} (changed : ConfiguredAt i j limits) (before : PrefixRanks i) :
    PrefixRanks j := before.of_same (by rw [changed.book,Selection.configure])

/-- An acknowledged rewind installs the actual active prefix, whose whole
state equals the retained target's. At the same height it commits no change
of active rank but still retires all old generation-bound capabilities. -/
structure RewoundAt (sdk : Deployment) (root : State) (i j : Index) (target : Retained) (path : Path)
    (result : Publication) : Prop where
  cut : CommonCut sdk root i ⟨target.rank,path⟩ j.book.current.active
  book : j.book = rewindBook i j.book.current.active
  targetState : j.state = target.state
  matched : Selection.Matches j.book.current.active path
  provider : j.provider = i.provider
  saved : j.run.saved = i.run.saved
  nomination : j.nomination = i.nomination
  refusal : result.refusal = none
  progress : result.progress = 0
  observation : result.installed = j.observation
  committed : result.committed = decide (j.state.height < i.state.height)
  rank : j.rank = if result.committed then target.rank else i.rank
  report : ReportedAt i j (.rewind target.rank) result.committed 0 result.delivery

private theorem rewind_at {memory sdk root h i s target path saved}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (ready : RewindReady sdk root i target.rank path)
    (host : DecisionService memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base) saved)
    (finalize : Finalize memory s h i (.rewind target.rank)) :
    At (rewind h target) s (fun out t => ∃ j result, LiveAt memory sdk root h j t ∧ out = .ok result ∧
      if saved then RewoundAt sdk root i j target path result
      else DecisionWithheldAt i j (.rewind target.rank) ∧ result.committed = false ∧
        result.refusal = some (.operational .spool "mandatory spool") ∧ result.progress = 0 ∧
        result.installed = j.observation ∧ ReportedAt i j (.rewind target.rank) false 0 result.delivery) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  let cmd : SelectionProbe.Command := .rewind target.rank
  let next : SelectionProbe.Session := {i.run with book := rewindBook i ready.base}
  let step := rewindDecision i target.rank ready.base
  let answer := fun after selected (step : SelectionProbe.Transition) saved delivery =>
    Except.ok (ε := Error) ((historical% publicationResult) cmd after selected step saved delivery)
  unfold rewind
  refine (withLive_entry cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock available
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) available
  have same : ((handleKey h).ptrEq ((historical% Retained.key) target) : IO Bool) u = .ok true v := by
    rw [targetAt.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte]
  unfoldHistorical publish
  have execute spool failed ctx t : TypedSelection.execute i.provider ctx spool failed i.run cmd t =
      .ok step t := by
    simp [TypedSelection.execute,SelectionProbe.perform,cmd,ready.reached targetAt.hit,step,rewindDecision,rewindBook,pureIO]
  have required (ctx : AttemptContext) (_ : ctx.operation = some cmd.name) :
      ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
    simp [selectionEvidence,step,rewindDecision,rewindBook,bne]
  refine (performDecision_at (answer := answer) (next := next) ⟨coordinates,session,controller⟩
    (memory.available_of transfer available) (lock.compared key transfer) host finalize rfl execute required).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,delivery,run,done,returned⟩
  let result := (historical% publicationResult) cmd after j.run step saved delivery
  have observation : result.installed = j.observation := by
    change (historical% observation) after j.book = j.observation
    rw [← indexObservation]
    exact (congrArg Index.observation done.selected.1).symm
  refine ⟨held,fun _ stored _ => ?_⟩
  cases saved
  · have footprint := done.withheld run (Nat.le_refl (i.generation + 1)) rfl
    exact ⟨j,result,done.live current stored (current.registry.ofRetains footprint.kept),returned,footprint,
      rfl,rfl,rfl,observation,done.report⟩
  · have book : j.book = rewindBook i ready.base := congrArg SelectionProbe.Session.book run
    have active : j.book.current.active = ready.base := congrArg (·.current.active) book
    have registry := current.registry.ofCut done.provider (by rw [book,rewindBook])
      (by rw [book,rewindBook]) active ready.common.checked
    refine ⟨j,result,done.live current stored registry,returned,active.symm ▸ ready.common,
      ?_,?_,active.symm ▸ ready.matched,done.provider,congrArg SelectionProbe.Session.saved (a₂ := decisionSession i next true) run,
      done.nomination,rfl,rfl,observation,?_,done.rank,done.report⟩
    · rw [active]; exact book
    · change j.book.current.active.state = target.state
      rw [active,ready.same,targetAt.child]
    · change (true && decide (ready.base.state.height < i.state.height)) = decide (j.state.height < i.state.height)
      simp only [Bool.true_and,Index.state,active]

theorem rewind_complete {memory sdk root h i s target path}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (ready : RewindReady sdk root i target.rank path)
    (host : DecisionStorage memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base))
    (finalize : Finalize memory s h i (.rewind target.rank)) :
    At (rewind h target) s (fun out t => ∃ j result, LiveAt memory sdk root h j t ∧ out = .ok result ∧
      RewoundAt sdk root i j target path result) :=
  rewind_at current targetAt ready (saved := true) host finalize

theorem rewind_spool_denied {memory sdk root h i s target path}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (ready : RewindReady sdk root i target.rank path)
    (host : DecisionDenial memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base))
    (finalize : Finalize memory s h i (.rewind target.rank)) :
    At (rewind h target) s (fun out t => ∃ j result, LiveAt memory sdk root h j t ∧ out = .ok result ∧
      DecisionWithheldAt i j (.rewind target.rank) ∧ result.committed = false ∧
      result.refusal = some (.operational .spool "mandatory spool") ∧ result.progress = 0 ∧
      result.installed = j.observation ∧ ReportedAt i j (.rewind target.rank) false 0 result.delivery) :=
  rewind_at current targetAt ready (saved := false) host finalize

theorem RewoundAt.prefixRanks {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result)
    (before : PrefixRanks i) : PrefixRanks j :=
  before.of_same (by rw [rewound.book,rewindBook])

theorem RewoundAt.generation {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.generation = i.generation + 1 :=
  congrArg (·.current.generation) rewound.book

theorem RewoundAt.tips {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.book.tips = i.book.tips :=
  by rw [rewound.book,rewindBook]

theorem RewoundAt.revision {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.revision = i.revision :=
  congrArg Selection.Book.revision (a₂ := rewindBook i j.book.current.active) rewound.book

theorem RewoundAt.notices {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.book.notices = i.book.notices := by rw [rewound.book,rewindBook]

theorem RewoundAt.limits {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.book.limits = i.book.limits := by rw [rewound.book,rewindBook]

theorem RewoundAt.refusals {sdk root i j target path result} (rewound : RewoundAt sdk root i j target path result) :
    j.book.refusals = i.book.refusals := by rw [rewound.book,rewindBook]


/-- Either both policy checks and the ancestor test hold, or an exact
public policy denial applies. The checked spine rules out an unavailable
undo or mismatched state for an otherwise admissible retained ancestor. -/
theorem rewind_ready_or_denied {memory sdk root h i s target path}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path) :
    Nonempty (RewindReady sdk root i target.rank path) ∨ ∃ status, RewindDenial i.book target.rank path status := by
  by_cases incumbent : Selection.assess i.book.limits i.book.current.active i.book.current.active = .checked
  · by_cases policy : Selection.assess i.book.limits i.book.current.active path = .checked
    · by_cases ancestor : Selection.cut i.book.current.active path = path.records.length
      · exact .inl ⟨rewindReady_of_ancestor current targetAt (Selection.assess_iff.mp incumbent)
          (Selection.assess_iff.mp policy) ancestor⟩
      · exact .inr ⟨.wrongContext, .nonAncestor incumbent policy ancestor⟩
    · exact .inr ⟨_, .target incumbent rfl policy⟩
  · exact .inr ⟨.activeExcluded, .incumbent incumbent⟩

private theorem suffix_height {provider : Providers} {base edges tip}
    (spine : Suffix base edges tip) (observed : ∀ e ∈ edges, Evidence provider e) :
    tip.state.height = base.state.height + edges.length := by
  induction spine with
  | here => simp
  | @next earlier parent issued input result _ ih =>
    obtain ⟨out,same,seen⟩ := (observed ⟨issued,input,parent.state,result⟩ (by simp)).1
    have effects := (acceptPrepared_success_state_effects _ _ _ seen.source.installation).1.2.1
    change out.result.after.height = out.result.checked.scope.prepared.before.height + 1 at effects
    rw [seen.source.preparation.binding.1,same] at effects
    change result.after.height = parent.state.height + 1 at effects
    have prior := ih (fun e mem => observed e (List.mem_append_left _ mem))
    change result.after.height = base.state.height + (earlier ++ [_]).length
    simp only [List.length_append,List.length_singleton]
    change parent.state.height = _ at prior
    exact effects.trans (by omega)

theorem CheckedPath.height {sdk provider root path} (checked : CheckedPath sdk provider root path) :
    path.state.height = root.height + path.records.length := by
  have height := suffix_height checked.source.records (fun e mem => checked.observed e (List.mem_reverse.mp mem))
  simpa only [List.length_reverse] using height

theorem LiveAt.genesisActiveRank {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (rank : i.rank = 0) (state : i.state = root) (hit : Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩) :
    ActiveRank i := by
  have height : i.state.height = root.height + i.book.current.active.records.length := live.registry.active.height
  have same := congrArg State.height state
  have length : i.book.current.active.records.length = 0 := by omega
  exact ActiveRank.genesis rank state (List.length_eq_zero_iff.mp length) hit

theorem PrefixRanks.ofValidated {memory sdk root h i j x path child kept t}
    (prefixes : PrefixRanks i) (received : ReceivedAt h i x path)
    (validated : ValidatedAt memory sdk root h i j x path child kept t) : PrefixRanks j := by
  obtain ⟨edge,next,_,_,_,_,_,live,_,records,_,_,_,_,_,_,tips,_,_,_⟩ := validated
  exact prefixes.add live.registry received.parent tips records

theorem ActiveRank.ofValidated {memory sdk root h i j x path child kept t}
    (represented : ActiveRank i) (rank : j.rank = i.rank)
    (validated : ValidatedAt memory sdk root h i j x path child kept t) : ActiveRank j := by
  obtain ⟨_,_,_,_,_,_,_,live,_,_,_,_,_,_,_,active,tips,_,_,_⟩ := validated
  obtain ⟨path,hit,matched⟩ := represented
  have member : (⟨i.rank,path⟩ : Selection.Tip) ∈ j.book.tips := by
    rw [tips]
    exact List.mem_cons_of_mem _ (findTip_member hit)
  exact ⟨path,by simpa only [rank] using live.registry.tipByRank member,by rw [active]; exact matched⟩

/-- The state height test performed by `rewind` is exactly a strict
rollback of original block occurrences, not a comparison of rank numbers. -/
theorem RewoundAt.committed_iff_cut {sdk root i j target path result}
    (rewound : RewoundAt sdk root i j target path result) (before : Registry sdk root i) :
    result.committed = true ↔ Selection.cut i.book.current.active path < i.book.current.active.records.length := by
  have height : j.state.height = root.height + j.book.current.active.records.length := rewound.cut.checked.height
  have prior : i.state.height = root.height + i.book.current.active.records.length := before.active.height
  rw [rewound.committed,decide_eq_true_eq,height,prior,rewound.cut.length]
  change root.height + Selection.cut i.book.current.active path < root.height + i.book.current.active.records.length ↔ _
  omega

/-- An acknowledged rewind to the incumbent's own height retires the
generation but does not replace the incumbent journal. -/
theorem RewoundAt.keeps_incumbent {sdk root i j target path result}
    (rewound : RewoundAt sdk root i j target path result) (before : Registry sdk root i)
    (committed : result.committed = false) : j.book.current.active = i.book.current.active := by
  have noShorter : ¬ Selection.cut i.book.current.active path < i.book.current.active.records.length :=
    fun h => Bool.false_ne_true (committed.symm.trans ((rewound.committed_iff_cut before).mpr h))
  have length : i.book.current.active.records.length ≤ Selection.cut i.book.current.active path := Nat.le_of_not_gt noShorter
  have empty : i.book.current.active.records.reverse.drop (Selection.cut i.book.current.active path) = [] :=
    List.drop_eq_nil_of_le (by simpa using length)
  have empty_eq {a b edges} (s : Suffix a edges b) (empty : edges = []) : a = b := by
    cases s with
    | here => rfl
    | next _ => simp at empty
  exact empty_eq rewound.cut.detached empty

theorem RewoundAt.activeRank {sdk root i j target path result h}
    (rewound : RewoundAt sdk root i j target path result) (targetAt : RetainedAt h i target path)
    (before : Registry sdk root i) (represented : ActiveRank i) : ActiveRank j := by
  cases committed : result.committed with
  | true =>
    have rank : j.rank = target.rank := by simpa [committed] using rewound.rank
    exact ⟨path,by simpa only [Selection.findTip,rewound.tips,rank] using targetAt.hit,rewound.matched⟩
  | false =>
    exact represented.of_same rewound.tips (by simpa [committed] using rewound.rank)
      (rewound.keeps_incumbent before committed)

theorem InstalledAt.activeRank {sdk root i j winner result} (installed : InstalledAt i j winner result)
    (old : Registry sdk root i) (tips : j.book.tips = i.book.tips) : ActiveRank j :=
  ⟨winner.path, by
    have hit := old.tipByRank installed.greatest.1
    simpa only [Selection.findTip,tips,installed.indexRank] using hit, installed.matched⟩

theorem ConfiguredAt.revision {i j limits} (configured : ConfiguredAt i j limits) :
    j.revision = i.revision + 1 :=
  congrArg Selection.Book.revision configured.book

/-- Losing any generation, revision, or nomination coordinate is enough:
neither the presence of the old slot nor a new election of the same rank
makes the old public ticket usable. No worker or report is entered. -/
theorem install_stale_coordinates {memory sdk root h i j s ticket winner}
    (liveAt : LiveAt memory sdk root h j s) (nomination : NominatedAt h i ticket winner)
    (stale : i.generation ≠ j.generation ∨ i.revision ≠ j.revision ∨ i.nomination ≠ j.nomination)
    (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := liveAt.storage
  unfold install
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock available
  have preserve : ∀ w, memory.cell (handleCell h) (some live) w → LiveAt memory sdk root h j w :=
    fun _ stored => (sessionPrivate% LiveAt.mk) ⟨live,stored,coordinates,session,controller⟩ liveAt.selection liveAt.registry
  cases saved : j.run.saved with
  | none => exact At.pure ⟨⟨lock,.keep⟩,fun w stored _ => ⟨rfl,preserve w stored⟩⟩
  | some key =>
    obtain ⟨v,keyAt,transfer⟩ := memory.sameKey (handleKey h) available
    have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true v := by
      rw [nomination.owner]; exact lifted keyAt
    apply bind_at ptr
    have latest : (historical% Live.nomination) live = j.nomination :=
      (congrArg Index.nomination coordinates).symm
    simp only [nomination.invocation,latest,nomination.generation,nomination.revision,Bool.true_and]
    have refused : ((i.nomination == j.nomination) && (i.generation == key.generation) &&
        (i.revision == key.revision) && (ticket.rank == key.rank) &&
        (key.generation == j.generation) && (key.revision == j.revision)) = false := by
      apply Bool.eq_false_iff.mpr
      intro valid
      simp only [Bool.and_eq_true,beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨⟨nom,gen₁⟩,rev₁⟩,_⟩,gen₂⟩,rev₂⟩ := valid
      exact stale.elim (fun h => h (gen₁.trans gen₂)) (fun h => h.elim (fun h => h (rev₁.trans rev₂)) (fun h => h nom))
    simp only [refused,Bool.false_eq_true,↓reduceIte]
    exact At.pure ⟨⟨memory.held_of transfer lock,.keep⟩,fun w stored _ => ⟨rfl,preserve w stored⟩⟩

theorem install_stale_after_configure {memory sdk root h i j s ticket winner limits}
    (live : LiveAt memory sdk root h j s) (configured : ConfiguredAt i j limits)
    (prior : NominatedAt h i ticket winner) (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  install_stale_coordinates live prior (.inr (.inl (by rw [configured.revision]; omega))) budget

/-- A new nomination identifies the invocation even when the previous winner
and the entire selection book did not change. -/
theorem install_stale_after_nominate {memory sdk root h i j s ticket oldWinner}
    (live : LiveAt memory sdk root h j s) (prior : NominatedAt h i ticket oldWinner)
    (different : i.nomination ≠ j.nomination)
    (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  install_stale_coordinates live prior (.inr (.inr different)) budget

/-- A mandatory plan record can fail even when there is a legitimate
winner. In that case no public ticket is issued or retained. -/
theorem nominate_spool_denied {memory sdk root h i s}
    (current : LiveAt memory sdk root h i s)
    (host : DecisionDenial memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      out = .error (.operational .spool "mandatory spool") ∧ DecisionWithheldAt i j .plan ∧
      j.nomination = i.invocation) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  let step := nominationDecision i
  let next : SelectionProbe.Session := match Selection.plan i.book with
    | .error _ => ⟨i.book,none⟩
    | .ok key => ⟨i.book,some key⟩
  have nextEq : step.next = some next := by
    cases decision : Selection.plan i.book <;> simp [step,nominationDecision,next,decision]
  have zero : step.progress = 0 := by
    cases decision : Selection.plan i.book <;> simp [step,nominationDecision,decision]
  have execute spool failed ctx t : TypedSelection.execute i.provider ctx spool failed i.run .plan t =
      .ok step t := by
    cases decision : Selection.plan i.book <;>
      simp [TypedSelection.execute,SelectionProbe.perform,step,nominationDecision,decision,pureIO]
  have required (ctx : AttemptContext) (op : ctx.operation = some (SelectionProbe.Command.plan.name)) :
      ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
    simp [selectionEvidence, op,SelectionProbe.Command.name]
  have gen : next.book.current.generation ≤ i.generation + 1 := by
    cases decision : Selection.plan i.book <;> simp [next,decision,Index.generation]
  unfold nominate
  refine (withLive_entry cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock available
  unfoldHistorical checked
  let answer := fun (_ : RawLive) (selected : SelectionProbe.Session) (step : SelectionProbe.Transition)
      (saved : Bool) (_ : Delivery) =>
    if saved then do
      let some issued := selected.saved | throw (refusal step.status)
      return (historical% Ticket.mk) (handleKey h) ((historical% Live.invocation) live) issued.generation
        issued.revision issued.rank issued.ancestor (SelectionProbe.publishAllowance selected.book issued none)
    else Except.error (α := Ticket) (.operational .spool "mandatory spool" : Error)
  refine (performDecision_at (answer := answer) ⟨coordinates,session,controller⟩ available lock.direct
    (saved := false) host finalize nextEq execute required).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,delivery,run,done,returned⟩
  have footprint := done.withheld run gen zero
  exact ⟨held,fun _ stored _ => ⟨j,done.live current stored (current.registry.ofRetains footprint.kept),
    returned,footprint,done.nomination⟩⟩

/-- The actual public nomination was issued at the invoking handle's
counter, even if it picked the same rank as the previous election. -/
private theorem nominate_issued_invocation {memory sdk root h i s t ticket}
    (current : LiveAt memory sdk root h i s) (actual : nominate h s = .ok (.ok ticket) t) :
    (historical% Ticket.nomination) ticket = i.invocation := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold nominate at actual
  obtain ⟨_,_,_,_,available,action⟩ := withLive_readback cell session actual
  unfoldHistoricalAt checked at action
  let answer := fun (_ : RawLive) (selected : SelectionProbe.Session) (step : SelectionProbe.Transition)
      (saved : Bool) (_ : Delivery) =>
    if saved then do
      let some issued := selected.saved | throw (refusal step.status)
      return (historical% Ticket.mk) (handleKey h) ((historical% Live.invocation) live) issued.generation
        issued.revision issued.rank issued.ancestor (SelectionProbe.publishAllowance selected.book issued none)
    else Except.error (α := Ticket) (.operational .spool "mandatory spool" : Error)
  obtain ⟨_,_,_,step,saved,selected,delivery,_,callback⟩ :=
    perform_success_readback (command := .plan) (answer := answer) available controller action
  cases saved
  · cases callback
  · cases key : selected.saved with
    | none => simp [answer,key,throw] at callback
    | some k =>
      let value := (historical% Ticket.mk) (handleKey h) ((historical% Live.invocation) live)
        k.generation k.revision k.rank k.ancestor (SelectionProbe.publishAllowance selected.book k none)
      have ret : Except.ok (ε := Error) value = .ok ticket := by
        simpa [answer,key,pure,Except.pure,value] using callback
      have issued := congrArg (historical% Ticket.nomination) (Except.ok.inj ret)
      exact issued.symm.trans (congrArg Index.invocation coordinates).symm

/-- Re-nominating retires the old public ticket even when the new winner is
the same, provided the old issued counter precedes this invocation. -/
theorem install_stale_after_reissue {memory sdk root h old i j s t ticket fresh oldWinner winner}
    (before : LiveAt memory sdk root h i s) (after : LiveAt memory sdk root h j t)
    (oldTicket : NominatedAt h old ticket oldWinner) (newTicket : NominatedAt h j fresh winner)
    (actual : nominate h s = .ok (.ok fresh) t) (later : old.nomination < i.invocation)
    (budget : Option Nat := none) :
    At (install h ticket budget) t (fun out u => out = .error .stale ∧ LiveAt memory sdk root h j u) := by
  have issued : j.nomination = i.invocation := newTicket.invocation.symm.trans (nominate_issued_invocation before actual)
  exact install_stale_after_nominate after oldTicket (issued ▸ Nat.ne_of_lt later) budget

/-- The selected winner is unique for the book. Its public ticket's cut
and suffix length both refer to the represented tip, not a supplied path. -/
theorem NominatedAt.identity {h i ticket winner sdk root} (nomination : NominatedAt h i ticket winner)
    (registry : Registry sdk root i) :
    Selection.findTip i.book ticket.rank = some winner ∧
      ticket.commonHeight + ticket.required = winner.path.records.length ∧
      Selection.Greatest i.book.tips i.book.limits i.book.current.active winner := by
  have greatest := Selection.greatest_of_eligible_work
    (fun tip member => (registry.tips tip (List.mem_filter.mp member).1).work registry.work)
    (Selection.nomination nomination.chosen).1
  refine ⟨nomination.rank.symm ▸ registry.tipByRank greatest.1,?_,greatest⟩
  rw [nomination.cut,nomination.suffix]
  have bound := (Selection.cut_bounds i.book.current.active winner.path).2
  simp only [Selection.replacement,List.length_map,List.length_drop,List.length_reverse]
  omega

/-- An observed commitment ties the returned coordinates to the very book
chosen by the reached replay and written before the actual final unlock. -/
structure CommittedReplayAt (h : Handle) (i j : Index) (winner : Selection.Tip)
    (budget : Option Nat) (result : Publication) (t : World) : Prop where
  committed : result.committed = true
  refusal : result.refusal = none
  observation : result.installed = j.observation
  rank : j.rank = winner.rank
  progress : result.progress = (Selection.replacement i.book winner).length
  report : ReportedAt i j (.publish (Selection.ticket i.book winner) budget) true result.progress result.delivery
  released : ∃ after v, SelectedAt j after ∧ ReleasedAt h after v t
  greatest : Selection.Greatest i.book.tips i.book.limits i.book.current.active winner
  matched : Selection.Matches j.book.current.active winner.path
  book : j.book = { i.book with current := j.book.current }
  replay : ∃ (ctx : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (chosen : Selection.Result)
      (entry picked sealed : World),
    ctx.invocation = i.invocation ∧ chosen.status = .published ∧ chosen.book = j.book ∧
    chosen.progress = result.progress ∧
    chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
      (i.generation + SelectionProbe.publishAllowance i.book (Selection.ticket i.book winner) budget)
      i.book (Selection.ticket i.book winner) entry = .ok chosen picked ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run (.publish (Selection.ticket i.book winner) budget)
      entry = .ok (publishTransition (Selection.ticket i.book winner) chosen,true) sealed
  fresh : ∃ base edges,
    Branch.rewind i.generation i.book.current.active (Selection.handles i.book winner) = .ok base ∧
    Suffix base edges j.book.current.active ∧
    edges.map Edge.source = (Selection.replacement i.book winner).map Candidate.source

/-- The terminal actor write reached by this nominated `install` call. The
prefix reads the admitted live payload and compares this ticket's actual owner;
the written actor then comes from this invocation's allocation and presentation,
whether or not the decision committed or the report completed. -/
def InstallActorWriteReached (memory : Memory) (h : Handle) (i : Index) (entry : World)
    (ticket : Ticket) (winner : Selection.Tip) (budget : Option Nat) (sink : String → IO Unit)
    (ref : IO.Ref Actor) (written : World) (expected : Actor) : Prop :=
  NominatedAt h i ticket winner ∧ ∃ live start,
    SelectedAt i live ∧
    SelectionCallEntry memory h entry (some ((historical% Ticket.key) ticket)) live start ∧
    SelectionActorWriteReached live i.run (.publish (Selection.ticket i.book winner) budget)
      sink start ref written expected

theorem InstallActorWriteReached.sink_eq {memory h i entry ticket winner budget sink ref written expected}
    (reached : InstallActorWriteReached memory h i entry ticket winner budget sink ref written expected) :
    i.sink = some sink := by
  obtain ⟨_,live,_,⟨coords,_,_⟩,_,write⟩ := reached
  exact (congrArg Index.sink coords).trans write.sink_eq

/-- Primitive readback only of the temporary actor this public call actually
writes. This requires neither a successful read nor a successful publication. -/
def InstallActorReadback (memory : Memory) (h : Handle) (i : Index) (entry : World)
    (ticket : Ticket) (winner : Selection.Tip) (budget : Option Nat) : Prop :=
  ∀ ⦃sink ref written expected read done⦄,
    InstallActorWriteReached memory h i entry ticket winner budget sink ref written expected →
    (ref.get : IO Actor) written = .ok read done → read = expected

theorem InstallActorReadback.of_none {memory h i entry ticket winner budget}
    (mode : i.sink = none) : InstallActorReadback memory h i entry ticket winner budget := by
  intro _ _ _ _ _ _ reached _
  exact (Option.some_ne_none _ (reached.sink_eq.symm.trans mode)).elim

theorem InstallActorReadback.of_some {memory h i entry ticket winner budget sink}
    (mode : i.sink = some sink)
    (readback : ∀ ⦃ref written expected read done⦄,
      InstallActorWriteReached memory h i entry ticket winner budget sink ref written expected →
      (ref.get : IO Actor) written = .ok read done → read = expected) :
    InstallActorReadback memory h i entry ticket winner budget := by
  intro actual _ _ _ _ _ reached read
  obtain rfl := Option.some.inj (reached.sink_eq.symm.trans mode)
  exact readback reached read

/-- Invert a real committed return for its actual allowance and final world.
Only reached temporary-reference readback is needed for a configured sink;
no publisher adequacy, spool capacity or successful delivery is assumed. -/
theorem install_committed_replay {memory sdk root h i s t ticket winner budget result}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (reads : InstallActorReadback memory h i s ticket winner budget)
    (actual : install h ticket budget s = .ok (.ok result) t) (commit : result.committed = true) :
    ∃ j, CommittedReplayAt h i j winner budget result t := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  let key := Selection.ticket i.book winner
  let cmd := SelectionProbe.Command.publish key budget
  unfold install at actual
  obtain ⟨u,v,after,locked,available,action,released⟩ := withLive_released_readback cell session actual
  obtain ⟨w,keyAt,transfer⟩ := memory.sameKey (handleKey h) available
  have compared : (handleKey h).ptrEq (m := BaseIO) ((historical% Ticket.key) ticket) u = .mk true w := by
    rw [nomination.owner]; exact keyAt
  have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true w := lifted compared
  have nominated : i.nomination = (historical% Live.nomination) live := congrArg Index.nomination coordinates
  simp only [nomination.saved,bindIO,EST.bind,ptr,nomination.invocation,nominated,nomination.generation,
    nomination.revision,nomination.rank,Selection.ticket,Index.generation,Index.revision,beq_self_eq_true,
    Bool.and_self,↓reduceIte] at action
  let answer := fun after selected (step : SelectionProbe.Transition) saved delivery =>
    Except.ok (ε := Error) ((historical% publicationResult) cmd after selected step saved delivery)
  change (historical% perform) live i.run cmd answer w = .ok (after,.ok result) v at action
  have callEntry := SelectionCallEntry.compared cell locked compared
  have refLaw : ReachedActorReadback memory h s (some ((historical% Ticket.key) ticket)) live i.run cmd := by
    intro start _ _ _ _ _ _ entered write read
    exact reads ⟨nomination,live,start,⟨coordinates,session,controller⟩,entered,write⟩ read
  obtain ⟨spool,failed,context,step,saved,selected,output,entry,sealed,inv,op,raw,selection,afterEq,callback⟩ :=
    perform_finished_readback (command := cmd) (answer := answer)
      (memory.available_of transfer available) controller session callEntry refLaw action
  have returned : (historical% publicationResult) cmd after selected step saved (outputDelivery output) = result :=
    Except.ok.inj callback
  have acknowledged : saved = true ∧ step.committed = true := by
    have both : (saved && step.committed) = true := (congrArg Publication.committed returned).trans commit
    simpa only [Bool.and_eq_true] using both
  obtain ⟨rfl,committed⟩ := acknowledged
  have provider : RawLive.provider live = i.provider := (congrArg Index.provider coordinates).symm
  rw [provider] at raw
  have trace := raw
  unfold TypedSelection.runSealed sealSelected at trace
  obtain ⟨privateStep,_,selectedStep,sealTail⟩ := returned_bind trace
  have sameStep : privateStep = step := by
    cases evidence : selectionEvidence i.run.book.current (some i.run) context.operation
        (historicalOutcome context.invocation context.owner context.operation) privateStep with
    | none =>
      simp only [evidence] at sealTail
      obtain ⟨_,_,_,done⟩ := returned_bind sealTail
      exact (Prod.mk.inj (EST.Out.ok.inj done).1).1
    | some row =>
      simp only [evidence] at sealTail
      obtain ⟨_,_,_,done⟩ := returned_bind sealTail
      exact (Prod.mk.inj (EST.Out.ok.inj done).1).1
  subst privateStep
  change TypedSelection.execute i.provider context spool failed i.run (.publish key budget) entry = _
    at selectedStep
  rw [TypedSelection.execute_publish] at selectedStep
  obtain ⟨chosen,pickedWorld,replayed,tail⟩ := returned_bind selectedStep
  have stepEq : publishTransition key chosen = step := (EST.Out.ok.inj tail).1
  subst step
  have published : chosen.status = .published := by
    change (chosen.status == Selection.Status.published) = true at committed
    cases status : chosen.status <;> first | rfl | rw [status] at committed; cases committed
  obtain ⟨tip,base,fresh,picked,_,matched,cut,suffix,sources,_,length⟩ :=
    Selection.publishM_returned (observed := fun _ => True) (fun _ _ _ _ => trivial) ⟨entry,pickedWorld,replayed⟩ published
  have same := Except.ok.inj (picked.symm.trans nomination.chosen)
  subst tip
  obtain ⟨failure,book⟩ := Selection.publishM_published_fields ⟨entry,pickedWorld,replayed⟩ published
  let next : SelectionProbe.Session := ⟨chosen.book,none⟩
  have selectedEq : next = selected := Option.some.inj selection
  subst selected
  let finished := finishCommand live cmd context (publishTransition key chosen) true output
  have finishedAt : SelectedAt (indexOf finished next) finished :=
    finishCoordinates (acknowledgedSelection rfl)
  let j := indexOf after next
  have selectedAt : SelectedAt j after := by
    change SelectedAt (indexOf after next) after
    rw [afterEq]
    exact finishedAt
  have progress : result.progress = chosen.progress := (congrArg Publication.progress returned).symm
  have delivery : result.delivery = outputDelivery output := (congrArg Publication.delivery returned).symm
  have observation : result.installed = j.observation := (congrArg Publication.installed returned).symm
  have refusal : result.refusal = none := by
    rw [← returned]
    unfoldHistorical publicationResult
    simp [cmd,publishTransition,published,failure]
  have rank : j.rank = winner.rank := by
    simp [j,indexOf,afterEq,finishCommand,RawLive.rank,RawLive.mk,selectedInstall,publishTransition,key,
      Selection.ticket,published,show (Selection.Status.published == Selection.Status.published) = true by rfl]
  have invocation : context.invocation = i.invocation := inv.trans (congrArg Index.invocation coordinates).symm
  have report : ReportedAt i j cmd true result.progress result.delivery := by
    change ReportedAt i (indexOf after next) cmd true result.progress result.delivery
    rw [afterEq,progress,delivery]
    have stepProgress : (publishTransition key chosen).progress = chosen.progress := rfl
    simpa only [Bool.true_and, committed, stepProgress] using
      finishReported ⟨coordinates,session,controller⟩ finishedAt op invocation
  exact ⟨j,commit,refusal,observation,rank,progress.trans length,report,⟨after,v,selectedAt,released⟩,
    (nomination.identity current.registry).2.2,matched,book,
    ⟨context,spool,failed,chosen,entry,pickedWorld,sealed,invocation,published,rfl,progress.symm,replayed,raw⟩,
    base,fresh,cut,suffix,sources⟩

/-- With the existing physical adequacy premises, any actual return
identifies the exact installed index, including on incomplete delivery. -/
theorem install_returned_at {memory sdk root h i s t ticket winner result}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner))
    (actual : install h ticket none s = .ok (.ok result) t) :
    ∃ j, LiveAt memory sdk root h j t ∧ InstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices := by
  obtain ⟨out,u,checked,returned,j,eq,live,installed,tips,notices⟩ :=
    install_complete current nomination host finalize
  have same := EST.Out.ok.inj (checked.symm.trans actual)
  obtain ⟨rfl,rfl⟩ := same
  obtain rfl := Except.ok.inj eq
  exact ⟨j,live,installed,tips,notices⟩

/-- The configured sink tears at the reached report, but reporting and
cleanup return. This provides primitive services, not an install outcome. -/
def TornOutputHost (memory : Memory) (entry : World) (h : Handle) (i : Index)
    (command : SelectionProbe.Command) (sink : String → IO Unit) : Prop :=
  ∀ live, SelectedAt i live →
    ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∀ result u, TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
      ∃ (ref : IO.Ref Actor) (a b v : World), IO.mkRef live.actor u = .mk ref a ∧
        OutputPrimitives sink publicSnapshot ref live.actor context spool result.1 result.2 false a b ∧
        (ref.get : IO Actor) b = .ok (finishActor live.actor context result.1 result.2 (some false)) v ∧
        SpoolClose memory spool v ∧ memory.held (handleCell h).mutex v

theorem TornOutputHost.finalize {memory entry h i command sink}
    (host : TornOutputHost memory entry h i command sink) (configured : i.sink = some sink) :
    Finalize memory entry h i command :=
  Finalize.withSink configured false host

/-- Read the delivery of the actual public command against the primitive
trace at its reached report. The adequate allowance is normalized exactly
as in `install_sufficient_allowance`; it does not change the report world. -/
private theorem install_torn_delivery_of_return {memory sdk root h i s t ticket winner budget result sink}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (sized : ticket.required ≤ budget.getD ticket.required)
    (configured : i.sink = some sink)
    (output : TornOutputHost memory s h i (publicationCommand i winner) sink)
    (actual : install h ticket budget s = .ok (.ok result) t) :
    result.delivery = .incomplete := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  let key := Selection.ticket i.book winner
  let cmd := SelectionProbe.Command.publish key budget
  unfold install at actual
  obtain ⟨u,v,after,locked,available,action,_⟩ := withLive_released_readback cell session actual
  obtain ⟨w,keyAt,transfer⟩ := memory.sameKey (handleKey h) available
  have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true w := by
    rw [nomination.owner]; exact lifted keyAt
  have nominated : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  simp only [nomination.saved,bindIO,EST.bind,ptr,nomination.invocation,nominated,nomination.generation,
    nomination.revision,nomination.rank,Selection.ticket,Index.generation,Index.revision,beq_self_eq_true,
    Bool.and_self,↓reduceIte] at action
  let answer := fun after selected (step : SelectionProbe.Transition) saved delivery =>
    Except.ok (ε := Error) ((historical% publicationResult) cmd after selected step saved delivery)
  change (historical% perform) live i.run cmd answer w = .ok (after,.ok result) v at action
  unfoldHistoricalAt perform at action
  obtain ⟨spool,start,_,allocated,ready,body⟩ :=
    withAttempts_readback (memory.available_of transfer available) action
  obtain ⟨failed,x,failedAt,first⟩ := memory.allocate ready false .failed
  obtain ⟨diag,y,diagAt,_⟩ := memory.allocate (memory.available_of first ready) (none : Option Document) .diagnostic
  let ctx : AttemptContext := ⟨live.invocation,[i.generation,i.revision],some cmd.name,modeSeries live.provider,diag⟩
  have provider : live.provider = i.provider := (congrArg Index.provider coordinates).symm
  have invocation : live.invocation = i.invocation := (congrArg Index.invocation coordinates).symm
  have started : Started w i.provider i.invocation [i.generation,i.revision]
      (publicationCommand i winner) spool failed ctx y := by
    refine ⟨start,x,diag,allocated,failedAt,diagAt,?_⟩
    simp only [ctx,invocation,provider]
    rfl
  simp only [controller,bindIO,EST.bind,lifted failedAt,lifted diagAt] at body
  change (TypedSelection.runSealed live.provider ctx spool failed i.run cmd >>= _) y = _ at body
  obtain ⟨⟨step,saved⟩,z,sealed,remains⟩ := returned_bind body
  have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
    fun a ha rank => current.registry.unique a ha winner (nomination.identity current.registry).2.2.1 rank
  have execution : TypedSelection.execute i.provider ctx spool failed i.run cmd =
      TypedSelection.execute i.provider ctx spool failed i.run (publicationCommand i winner) := by
    change TypedSelection.execute i.provider ctx spool failed i.run (.publish key budget) =
      TypedSelection.execute i.provider ctx spool failed i.run (.publish key none)
    rw [TypedSelection.execute_publish, TypedSelection.execute_publish,
      publishAllowance_default (book := i.book) unique nomination.chosen]
    cases budget with
    | none => rw [publishAllowance_default (book := i.book) unique nomination.chosen]
    | some budget =>
      rw [SelectionProbe.publishAllowance, chooseRetained_budget_eq nomination.chosen (nomination.suffix ▸ sized)]
  have standard : TypedSelection.runSealed i.provider ctx spool failed i.run
      (publicationCommand i winner) y = .ok (step,saved) z := by
    unfold TypedSelection.runSealed at sealed ⊢
    rw [provider,execution] at sealed
    exact sealed
  obtain ⟨ref,a,b,done,allocate,report,read,_,_⟩ :=
    output live ⟨coordinates,session,controller⟩ w spool failed ctx y
      (locked.compared keyAt transfer) started (step,saved) z standard
  let actor := finishActor live.actor ctx step saved (some false)
  have torn : (historical% deliverSelection) live ctx spool step saved
      (selectedInstall live.actor.controller live.actor.selection step saved) z =
        .ok (actor,.incomplete) done := by
    have mode : live.sink = some sink := (congrArg Index.sink coordinates).symm.trans configured
    simp only [RawLive.sink] at mode
    unfoldHistorical deliverSelection
    rw [mode]
    simp only [bindIO,EST.bind,lifted allocate,report.ran,read,finishActor_has_delivery,pureIO]
    rfl
  change ((historical% deliverSelection) live ctx spool step saved
    (selectedInstall i.run.book.current live.actor.selection step saved) >>= _) z = _ at remains
  rw [← controller] at remains
  simp only [bindIO,EST.bind,torn] at remains
  cases selected : actor.selection with
  | none =>
    simp only [selected,pureIO] at remains
    cases (Prod.mk.inj (EST.Out.ok.inj remains).1).2
  | some run =>
    simp only [selected,pureIO] at remains
    exact congrArg Publication.delivery (Except.ok.inj (Prod.mk.inj (EST.Out.ok.inj remains).1).2).symm

/-- A torn report and successful installation refer to the same committed
invocation. The incomplete record is also the latest delivery record. -/
structure TornInstalledAt (i j : Index) (winner : Selection.Tip) (result : Publication) : Prop where
  installed : InstalledAt i j winner result
  delivery : result.delivery = .incomplete
  incomplete : result.installed.incomplete = some
    ⟨i.invocation,some (publicationCommand i winner).name,j.generation,true,result.progress,.incomplete⟩
  last : result.installed.last = result.installed.incomplete

/-- Healthy replay and mandatory storage commit even when the configured
sink tears. The returned live index is the installed index, including its
delivery diagnostics, and can be used for subsequent `observe` and `current`. -/
theorem install_torn_sufficient_allowance {memory sdk root h i s ticket winner sink} {budget : Option Nat}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (sized : ticket.required ≤ budget.getD ticket.required)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (configured : i.sink = some sink)
    (output : TornOutputHost memory s h i (publicationCommand i winner) sink) :
    At (install h ticket budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ TornInstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices) := by
  obtain ⟨out,t,actual,result,j,rfl,live,installed,tips,notices⟩ :=
    install_sufficient_allowance current nomination sized host (output.finalize configured)
  have torn := install_torn_delivery_of_return current nomination sized configured output actual
  have same : result.installed.last = result.installed.incomplete := by
    rw [installed.observation]
    change j.last = j.incomplete
    rw [installed.report.incomplete]
    simp only [torn,↓reduceIte]
  exact ⟨.ok result,t,actual,result,j,rfl,live,⟨installed,torn,installed.tornObservation torn,same⟩,tips,notices⟩

/-- The default measured allowance needs no explicit budget premise. -/
theorem install_torn_complete {memory sdk root h i s ticket winner sink}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (configured : i.sink = some sink)
    (output : TornOutputHost memory s h i (publicationCommand i winner) sink) :
    At (install h ticket) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ TornInstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices) :=
  install_torn_sufficient_allowance current nomination (Nat.le_refl _) host configured output

end Zcash.Validator.Historical.Proofs
