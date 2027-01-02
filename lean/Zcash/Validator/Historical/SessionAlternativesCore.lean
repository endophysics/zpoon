import Zcash.Validator.Historical.Canonical

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId)
local macro "facade%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)

abbrev HasSupply (memory : Memory) (sdk : Deployment) (s : World) (owner : Owner)
    {α : Type} (act : IO (Except Error α)) : Prop :=
  ∃ effect, Supply memory sdk s owner act effect

/-- Physical append or denial of the one reached decision row.
`saves` describes the storage device, not the command's verdict. -/
structure DecisionMedia (memory : Memory) (s : World) (h : Handle) (i : Index)
    (cmd : SelectionProbe.Command) (step : SelectionProbe.Transition) where
  saves : Bool
  rows : DecisionService memory s h i cmd step saves
  finish : Finalize memory s h i cmd

private theorem DecisionMedia.storage {memory s h i cmd step} (media : DecisionMedia memory s h i cmd step)
    (ok : media.saves = true) : DecisionStorage memory s h i cmd step := by
  simpa only [DecisionService, ok, ↓reduceIte] using media.rows

private theorem DecisionMedia.denial {memory s h i cmd step} (media : DecisionMedia memory s h i cmd step)
    (bad : media.saves = false) : DecisionDenial memory s h i cmd step := by
  simpa only [DecisionService, bad, Bool.false_eq_true, ↓reduceIte] using media.rows

/-- Reporting without an attempted or mandatory decision row. -/
abbrev FlagServices (memory : Memory) (s : World) (h : Handle) (i : Index)
    (cmd : SelectionProbe.Command) : Prop :=
  FlagRead memory s h i cmd ∧ Finalize memory s h i cmd

/-- Reception reaches reporting only after ownership, size and time checks.
Bad framing and an existing receipt read the flag but do not append. -/
def ReceiveServices (memory : Memory) (s : World) (h : Handle) (i : Index)
    (parent : Retained) (input : Input) : Prop :=
  ∀ path, RetainedAt h i parent path →
    input.raw.size ≤ Zcash.Types.maxBlockBytes → input.receivedAt < 2 ^ 64 →
    let cmd := SelectionProbe.Command.receive ⟨parent.rank,input⟩ wireRefusal
    match Zcash.Block.Supported.decodeExact (LocalSource.cursor input) with
    | .error _ => FlagServices memory s h i cmd
    | .ok _ =>
      match Selection.first i.book ⟨parent.rank,input⟩ with
      | some _ => FlagServices memory s h i cmd
      | none => Nonempty (DecisionMedia memory s h i cmd (receiveDecision i parent.rank input))

theorem ReceiveServices.oversize {memory s h i parent input}
    (large : Zcash.Types.maxBlockBytes < input.raw.size) :
    ReceiveServices memory s h i parent input :=
  fun _ _ size _ => (Nat.not_le_of_lt large size).elim

theorem ReceiveServices.clock_refused {memory s h i parent input}
    (unrepresentable : 2 ^ 64 ≤ input.receivedAt) :
    ReceiveServices memory s h i parent input :=
  fun _ _ _ clock => (Nat.not_lt_of_ge unrepresentable clock).elim

theorem ReceiveServices.foreign {memory s h old i j parent path}
    (issued : RetainedAt old i parent path) (apart : SeparateOwners h old) :
    ReceiveServices memory s h j parent input :=
  fun _ current _ _ => (apart (current.key.symm.trans issued.key)).elim

theorem ReceiveServices.framed_fresh {memory s h i parent input}
    (framed : Framed input) (unseen : Selection.first i.book ⟨parent.rank,input⟩ = none)
    (media : DecisionMedia memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input)) :
    ReceiveServices memory s h i parent input := by
  obtain ⟨_,view,decoded⟩ := framed
  intro path retained size clock
  simp only [decoded,unseen]
  exact ⟨media⟩

/-- On receipt and rewind, a same-key retained token denotes an admitted
original occurrence of the current handle. Foreign tokens need no source
certificate: pointer comparison, not this domain, rejects them. -/
def RetainedDomain (h : Handle) (i : Index) (token : Retained) : Prop :=
  (historical% Retained.key) token = (historical% Handle.key) h → ∃ path, RetainedAt h i token path

/-- Where a fresh token's rank still has a compatible notice, bind that
notice to the token's original parent and the append-only receipt ordinal.
This does not require the token to be fresh, pending, unique, or valid. -/
def SubmissionDomain (h : Handle) (i : Index) (x : Submission) : Prop :=
  SubmissionFresh h i x → Selection.findTip i.book x.rank = none →
    ∀ notice, i.book.notices.lookup x.rank = some notice →
    Selection.AttemptFor notice x.source →
    notice.parent = x.parent ∧ Selection.first i.book ⟨x.parent,x.source⟩ = some x.rank ∧
      x.rank ≤ i.book.notices.length

/-- The caller can reuse an actual retained/current-issued capability;
it is not necessary to supply a judgment about its next command. -/
theorem retainedDomain_of_issued {h i token path} (issued : RetainedAt h i token path) :
    RetainedDomain h i token := fun _ => ⟨path,issued⟩

theorem retainedDomain_of_current {memory sdk root h i s token}
    (issued : CurrentAt h i token) (live : LiveAt memory sdk root h i s) (active : ActiveRank i) :
    RetainedDomain h i token := by
  obtain ⟨path,retained,_⟩ := issued.atActiveRank live active
  exact retainedDomain_of_issued retained

/-- Policy changes and restored incumbents do not invalidate retained
ranks when the raw retained and notice tables are unchanged. -/
theorem retainedDomain_of_registry {h i j token path} (issued : RetainedAt h i token path)
    (tips : j.book.tips = i.book.tips) (notices : j.book.notices = i.book.notices) :
    RetainedDomain h j token :=
  retainedDomain_of_issued ((facade% RetainedAt.mk) issued.key
    (by simpa only [Selection.findTip,tips] using issued.hit) issued.child issued.source
    (by simpa only [notices] using issued.parent))

theorem retainedDomain_of_foreign {h old i j token path} (issued : RetainedAt old i token path)
    (apart : SeparateOwners h old) : RetainedDomain h j token :=
  fun own => (apart (own.symm.trans issued.key)).elim

/-- A successful registration (including an eligible retry) provides the
notice association required later by the raw check partition. -/
theorem submissionDomain_of_received {h i x path} (issued : ReceivedAt h i x path) :
    SubmissionDomain h i x := by
  intro _ _ notice found _
  obtain ⟨original,registered,_⟩ := issued.registered
  have same := Option.some.inj (found.symm.trans registered)
  exact ⟨congrArg Selection.Notice.parent same,issued.identity,issued.position⟩

theorem submissionDomain_of_stale {h i x} (stale : ¬ SubmissionFresh h i x) : SubmissionDomain h i x :=
  fun fresh => (stale fresh).elim

/-- Parent interpretation, independent of the submitted block's verdict.
For a reachable registry this is supplied by the parent-readback theorem. -/
def CheckDomain (i : Index) : Prop :=
  ∀ rank path, Selection.findTip i.book rank = some ⟨rank,path⟩ →
    ∀ input, ParentRead path.state input

/-- Storage and cleanup at one attempted check, at the exact allowance.
The physical write mode is independent of the worker's actual return.
No positive reservation is assumed in this open-dispatch model. -/
structure CheckMedia (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) (budget : Nat) where
  denied : Option CheckSpoolStage
  cleanup : 0 < budget → CheckCleanup memory s h i x path budget
  rows : CheckRows memory s h i x path budget denied
  finish : Finalize memory s h i (checkWith x budget)

/-- A mismatched submission never reaches reporting. A fresh duplicate or
check-at refusal only reads the flag; attempts require their own rows. -/
structure ValidateServices (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (budget : Nat) : Prop where
  duplicate : SubmissionFresh h i x → ∀ tip, Selection.findTip i.book x.rank = some tip →
    FlagServices memory s h i (checkWith x budget)
  guard : SubmissionFresh h i x → ∀ status, CheckAtGuard i.book x.rank x.source status →
    FlagServices memory s h i (checkWith x budget)
  attempt : ∀ path, ReceivedAt h i x path → Nonempty (CheckMedia memory s h i x path budget)

theorem ValidateServices.stale {memory s h i x budget} (stale : ¬ SubmissionFresh h i x) :
    ValidateServices memory s h i x budget := by
  refine ⟨fun issued => (stale issued).elim,fun issued => (stale issued).elim,?_⟩
  intro path received
  exact (stale ⟨received.key,received.generation,received.revision⟩).elim

private theorem retained_context {memory h i token} (domain : RetainedDomain h i token) :
    (∃ path, RetainedAt h i token path) ∨ ForeignRetained memory h token := by
  by_cases owner : (historical% Retained.key) token = (historical% Handle.key) h
  · exact .inl (domain owner)
  · exact .inr (fun _ ready => memory.differentKey (Ne.symm owner) ready)

private theorem fresh_of_first_none {i : Index} {parent input}
    (unseen : Selection.first i.book ⟨parent,input⟩ = none) : i.fresh parent input := by
  unfold Selection.first at unseen
  cases hit : i.book.notices.find? (fun row => decide (row.2.key = (⟨parent,input⟩ : Selection.Notice).key)) with
  | none =>
    intro entry mem eq
    have no := List.find?_eq_none.mp hit entry mem
    exact no (decide_eq_true eq)
  | some row => simp [hit] at unseen

private theorem validate_ordinal {h i x} (issued : SubmissionFresh h i x)
    (journal : SubmissionDomain h i x) (pending : Selection.findTip i.book x.rank = none) :
    (∃ path, ReceivedAt h i x path) ∨ ∃ status, CheckAtGuard i.book x.rank x.source status := by
  classical
  cases found : i.book.notices.lookup x.rank with
  | none => exact .inr ⟨_, .unknownParent pending found⟩
  | some notice =>
    by_cases associated : Selection.AttemptFor notice x.source
    · obtain ⟨parent,identity,bounded⟩ := journal issued pending notice found associated
      cases retained : Selection.findTip i.book notice.parent with
      | none => exact .inr ⟨_, .pending pending found associated retained⟩
      | some tip =>
        obtain ⟨rank,path⟩ := tip
        have rankEq := findTip_rank retained
        dsimp only at rankEq
        subst rank
        obtain ⟨p,original⟩ := notice
        change p = x.parent at parent
        subst p
        exact .inl ⟨path,(facade% ReceivedAt.mk) issued.owner issued.generation issued.revision
          ⟨original,found,associated⟩ identity pending retained bounded⟩
    · exact .inr ⟨_, .stale pending found associated⟩

/-- A returned occurrence can name a pending check or a repeated notice
whose old rank is already occupied. Neither case promises a fresh check. -/
def ReceiptOrigin (h : Handle) (j : Index) (x : Submission) : Prop :=
  (∃ path, ReceivedAt h j x path) ∨
    SubmissionFresh h j x ∧ Selection.first j.book ⟨x.parent,x.source⟩ = some x.rank

/-- Preserve ownership even on errors. On success bind the value
actually returned, not an arbitrary matching capability. -/
def Delivered {α : Type} (root : State) (h : Handle) (issued : Index → α → Prop)
    (out : Except Error α) (next : Owner) : Prop :=
  ∃ j, next = .live root h j ∧ ∀ value, out = .ok value → issued j value

theorem Delivered.error {α root h i} {issued : Index → α → Prop} {e : Error} :
    Delivered root h issued (.error e) (.live root h i) :=
  ⟨i,rfl,by intro _ impossible; cases impossible⟩

theorem Delivered.ok {α root h i} {issued : Index → α → Prop} {x}
    (result : issued i x) : Delivered root h issued (.ok x) (.live root h i) :=
  ⟨i,rfl,by intro _ eq; cases eq; exact result⟩

abbrev Supplies (memory : Memory) (sdk : Deployment) (s : World) (owner : Owner)
    {α : Type} (act : IO (Except Error α)) (post : Except Error α → Owner → Prop) : Prop :=
  ∃ effect, Supply memory sdk s owner act effect ∧
    ∀ out next t, effect out next t → post out next

private theorem repeated_supply {memory sdk s root h i parent input path rank view}
    (retained : RetainedAt h i parent path)
    (size : input.raw.size ≤ Zcash.Types.maxBlockBytes) (clock : input.receivedAt < 2 ^ 64)
    (decoded : Zcash.Block.Supported.decodeExact (LocalSource.cursor input) = .ok view)
    (sameRank : Selection.first i.book ⟨parent.rank,input⟩ = some rank)
    (report : FlagServices memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    Supplies memory sdk s (.live root h i) (receive h parent input) (Delivered root h (ReceiptOrigin h)) := by
  classical
  have repeated : Supplies memory sdk s (.live root h i) (receive h parent input)
      (Delivered root h (ReceiptOrigin h)) := by
    refine ⟨_,.receive_existing retained size clock (.repeated decoded sameRank) report.1 report.2,?_⟩
    rintro _ _ _ ⟨j,rfl,stable,x,rfl,fresh,parentEq,source,rankEq⟩
    have book : j.book = i.book := congrArg SelectionProbe.Session.book stable.run
    exact .ok (.inr ⟨fresh,by rw [book,parentEq,source,rankEq]; exact sameRank⟩)
  cases found : i.book.notices.lookup rank with
  | none => exact repeated
  | some notice =>
    obtain ⟨oldParent,oldInput⟩ := notice
    by_cases sameParent : oldParent = parent.rank
    · subst oldParent
      by_cases pending : Selection.findTip i.book rank = none
      · by_cases atOriginal : Selection.AttemptFor ⟨parent.rank,oldInput⟩ input
        · by_cases bounded : rank ≤ i.book.notices.length
          · refine ⟨_,.receive_again retained ⟨size,view,decoded⟩ atOriginal sameRank found pending bounded
              report.1 report.2,?_⟩
            rintro _ _ _ ⟨_,_,rfl,_,_,_,_,rfl,issued,_⟩
            exact .ok (.inl ⟨_,issued⟩)
          · exact repeated
        · by_cases earlier : input.raw = oldInput.raw ∧ input.receivedAt < oldInput.receivedAt
          · refine ⟨_,.receive_earlier retained ⟨size,view,decoded⟩ clock ⟨sameRank,pending,oldInput,found,earlier⟩
              report.1 report.2,?_⟩
            rintro _ _ _ ⟨_,_,rfl,_,_,_,rfl,_,fresh,prior⟩
            exact .ok (.inr ⟨fresh,prior.sameRank⟩)
          · exact repeated
      · exact repeated
    · exact repeated

theorem receive_supply {memory sdk s root h i parent input}
    (_live : LiveAt memory sdk root h i s)
    (domain : RetainedDomain h i parent) (services : ReceiveServices memory s h i parent input) :
    Supplies memory sdk s (.live root h i) (receive h parent input) (Delivered root h (ReceiptOrigin h)) := by
  obtain ⟨path,retained⟩ | foreign := retained_context (memory := memory) domain
  · by_cases size : input.raw.size ≤ Zcash.Types.maxBlockBytes
    · by_cases clock : input.receivedAt < 2 ^ 64
      · let cmd := SelectionProbe.Command.receive ⟨parent.rank,input⟩ wireRefusal
        have report := services path retained size clock
        cases decoded : Zcash.Block.Supported.decodeExact (LocalSource.cursor input) with
        | error f =>
          obtain ⟨flag,finish⟩ : FlagServices memory s h i cmd := by simpa only [decoded] using report
          refine ⟨_,.receive_existing retained size clock (.wire decoded) flag finish,?_⟩
          rintro _ _ _ ⟨_,rfl,_,eq⟩
          unfold ExistingResponse at eq
          simp only at eq
          rw [eq]
          exact .error
        | ok view =>
          cases previous : Selection.first i.book ⟨parent.rank,input⟩ with
          | some rank =>
            exact repeated_supply retained size clock decoded previous (by simpa only [decoded,previous] using report)
          | none =>
            have fresh := fresh_of_first_none previous
            obtain ⟨media⟩ : Nonempty (DecisionMedia memory s h i cmd (receiveDecision i parent.rank input)) :=
              by simpa only [decoded,previous] using report
            cases saves : media.saves with
            | false =>
              refine ⟨_,.receive_spool_denied retained ⟨size,view,decoded⟩ clock fresh
                (media.denial saves) media.finish,?_⟩
              rintro _ _ _ ⟨_,rfl,rfl,_⟩
              exact .error
            | true =>
              refine ⟨_,.receive_framed retained ⟨size,view,decoded⟩ clock fresh
                (media.storage saves) media.finish,?_⟩
              rintro _ _ _ ⟨_,_,rfl,_,_,_,rfl,issued,_⟩
              exact .ok (.inl ⟨_,issued⟩)
      · exact ⟨_,.receive_clock_refused retained size (Nat.le_of_not_gt clock),
          by rintro _ _ _ ⟨rfl,rfl⟩; exact .error⟩
    · exact ⟨_,.receive_oversize retained (Nat.lt_of_not_ge size),by rintro _ _ _ ⟨rfl,rfl⟩; exact .error⟩
  · exact ⟨_,.receive_foreign foreign input,by rintro _ _ _ ⟨rfl,rfl⟩; exact .error⟩

set_option maxHeartbeats 800000 in
theorem validate_supply {memory sdk s root h i x budget}
    (_live : LiveAt memory sdk root h i s) (journal : SubmissionDomain h i x)
    (domain : CheckDomain i) (services : ValidateServices memory s h i x budget) :
    Supplies memory sdk s (.live root h i) (validate h x budget) (Delivered root h (RetainedDomain h)) := by
  classical
  by_cases issued : SubmissionFresh h i x
  · cases hit : Selection.findTip i.book x.rank with
    | some tip =>
      obtain ⟨flag,finish⟩ := services.duplicate issued tip hit
      exact ⟨_,.validate_duplicate issued hit budget flag finish,by rintro _ _ _ ⟨_,rfl,_,rfl⟩; exact .error⟩
    | none =>
      obtain ⟨path,received⟩ | ⟨status,guard⟩ := validate_ordinal issued journal hit
      · obtain ⟨check⟩ := services.attempt path received
        cases budget with
        | zero =>
          have ran : ∀ t, attemptWith i.provider (i.generation + 0) (configured i.provider false false)
              (parentController i path) (LocalSource.candidate x.source) t = .ok (.error .attemptBudget) t := by
            intro t
            simp [attemptWith,parentController,pureIO]
          cases stage : check.denied with
          | none =>
            refine ⟨_,.validate_zero_budget received ?_ check.finish,by rintro _ _ _ ⟨_,rfl,rfl,_⟩; exact .error⟩
            intro start spool failed ctx t locked started
            simpa only [stage,AttemptRows] using check.rows start spool failed ctx t locked started _ t (ran t)
          | some stage' =>
            refine ⟨_,.validate_zero_budget_spool_denied (stage := stage') received ?_ check.finish,
              by rintro _ _ _ ⟨_,rfl,rfl,_⟩; exact .error⟩
            intro start spool failed ctx t locked started
            simpa only [stage,AttemptRows] using check.rows start spool failed ctx t locked started _ t (ran t)
        | succ n =>
          have parent := domain x.parent path received.parent x.source
          refine ⟨_,.validate_reached received parent (check.cleanup (Nat.zero_lt_succ n)) check.rows check.finish,?_⟩
          rintro _ _ _ ⟨_,rfl,outcome⟩
          unfold CheckDispatchOutcome at outcome
          split at outcome
          · rcases outcome with ⟨_,rfl,checked⟩ | ⟨_,rfl,_⟩
            · obtain ⟨_,_,retained,_⟩ := checked.original
              exact .ok (retainedDomain_of_issued retained)
            · exact .error
          · obtain ⟨_,rfl,_⟩ := outcome
            exact .error
      · obtain ⟨flag,finish⟩ := services.guard issued status guard
        exact ⟨_,.validate_checkAt_guard issued guard budget flag finish,
          by rintro _ _ _ ⟨_,rfl,_,rfl⟩; exact .error⟩
  · exact ⟨_,.validate_stale issued budget,by rintro _ _ _ ⟨rfl,rfl⟩; exact .error⟩

private theorem ready_of_nominate {i winner} (wins : Selection.nominate i.book = .ok winner) : SelectionReady i := by
  have election := Selection.nomination wins
  have selected := Selection.choose_best (work := Selection.score) (rank := Selection.Tip.rank)
    (xs := Selection.eligible i.book) election.1
  exact ⟨election.2,winner,Selection.eligible_iff.mp selected.1⟩

abbrev NominateServices (memory : Memory) (s : World) (h : Handle) (i : Index) : Prop :=
  Nonempty (DecisionMedia memory s h i .plan (nominationDecision i))

theorem nominate_supply {memory sdk s root h i} (services : NominateServices memory s h i) :
    Supplies memory sdk s (.live root h i) (nominate h)
      (Delivered root h fun j ticket => ∃ winner, NominatedAt h j ticket winner) := by
  obtain ⟨media⟩ := services
  cases saves : media.saves with
  | false => exact ⟨_,.nominate_spool_denied (media.denial saves) media.finish,
      by rintro _ _ _ ⟨_,rfl,rfl,_⟩; exact .error⟩
  | true =>
    cases elected : Selection.nominate i.book with
    | ok winner =>
      refine ⟨_,.nominate_complete (ready_of_nominate elected) (media.storage saves) media.finish,?_⟩
      rintro _ _ _ ⟨_,_,_,rfl,_,rfl,issued,_⟩
      exact .ok ⟨_,issued⟩
    | error status => exact ⟨_,.nominate_refused (status := status) (by simp [Selection.plan,elected,Except.map])
        (media.storage saves) media.finish,by rintro _ _ _ ⟨_,rfl,rfl,_⟩; exact .error⟩

abbrev ConfigureServices (memory : Memory) (s : World) (h : Handle) (i : Index) (limits : Limits) : Prop :=
  Nonempty (DecisionMedia memory s h i (.configure limits) (configureDecision i limits))

theorem configure_supply {memory sdk s root h i limits} (services : ConfigureServices memory s h i limits) :
    HasSupply memory sdk s (.live root h i) (configure h limits) := by
  obtain ⟨media⟩ := services
  cases saves : media.saves with
  | false => exact ⟨_,.configure_spool_denied (media.denial saves) media.finish⟩
  | true => exact ⟨_,.configure_complete (media.storage saves) media.finish⟩

/-- Only an owned retained target reaches reporting, and only a permitted
undo issues a decision append. -/
structure RewindServices (memory : Memory) (s : World) (sdk : Deployment) (root : State)
    (h : Handle) (i : Index) (target : Retained) : Prop where
  refused : ∀ path, RetainedAt h i target path → ∀ status, RewindDenial i.book target.rank path status →
    FlagServices memory s h i (.rewind target.rank)
  ready : ∀ path, RetainedAt h i target path → ∀ ready : RewindReady sdk root i target.rank path,
    Nonempty (DecisionMedia memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base))

theorem RewindServices.foreign {memory s sdk root h old i j target path}
    (issued : RetainedAt old i target path) (apart : SeparateOwners h old) :
    RewindServices memory s sdk root h j target :=
  ⟨fun _ current => (apart (current.key.symm.trans issued.key)).elim,
    fun _ current => (apart (current.key.symm.trans issued.key)).elim⟩

theorem rewind_supply {memory sdk s root h i target} (live : LiveAt memory sdk root h i s)
    (domain : RetainedDomain h i target) (services : RewindServices memory s sdk root h i target) :
    HasSupply memory sdk s (.live root h i) (rewind h target) := by
  obtain ⟨path,retained⟩ | foreign := retained_context (memory := memory) domain
  · obtain readyExists | ⟨status,refused⟩ := rewind_ready_or_denied live retained
    · obtain ⟨ready⟩ := readyExists
      obtain ⟨media⟩ := services.ready path retained ready
      cases saves : media.saves with
      | false => exact ⟨_,.rewind_spool_denied retained ready (media.denial saves) media.finish⟩
      | true => exact ⟨_,.rewind_complete retained ready (media.storage saves) media.finish⟩
    · obtain ⟨flag,finish⟩ := services.refused path retained status refused
      exact ⟨_,.rewind_refused retained refused flag finish⟩
  · exact ⟨_,.rewind_foreign foreign⟩

end Zcash.Validator.Historical.Proofs.Session
