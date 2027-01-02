import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Validator.Historical.SessionGuards
import Zcash.Validator.Historical.Capacity
import Zcash.Validator.Historical.Coordinates
import Zcash.Validator.Historical.DecisionLoss

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report Zcash.Primitives

/-- Ghost resource threaded through one sequential public session. No
constructor exports a cell, writes a book or manufactures a checked cut. -/
inductive Owner where
  | start
  | live (root : State) (h : Handle) (i : Index)
  | cut (root : State) (cut : CheckedCut) (i : Index)
  | closed (h : Handle)
  | disposed (cut : CheckedCut)

def Owns (memory : Memory) (sdk : Deployment) : Owner → World → Prop
  | .start, _ => True
  | .live root h i, s => LiveAt memory sdk root h i s
  | .cut root cut i, s => CutAt memory sdk root cut i s
  | .closed h, s => HandleSpent memory h s
  | .disposed cut, s => CutSpent memory cut s

theorem Owns.frame {memory sdk owner s t} (before : Owns memory sdk owner s) (same : memory.unchanged s t) :
    Owns memory sdk owner t := by
  cases owner with
  | start => trivial
  | live => exact LiveAt.frame before same
  | cut => exact CutAt.frame before same
  | closed => exact memory.cell_of same before
  | disposed => exact memory.cell_of same before

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local notation "handleCell" => (historical% Handle.cell)

/-- The two physical refusal rows reached by a zero-budget check, not a
hypothesis that the validator detects the quota condition. -/
def ZeroStorage (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission) (path : Path) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x 0) spool failed context t →
    RefusalRows i x path .attemptBudget context spool failed t

abbrev Effect (α : Type) := Except Error α → Owner → World → Prop

/-- The selected command and its independent footprint. Only public
operations can occur here. Entries require source/capability evidence and
reached services, not an equation for the requested IO action. -/
inductive Supply (memory : Memory) (sdk : Deployment) (s : World) :
    Owner → {α : Type} → IO (Except Error α) → Effect α → Prop where
  | openGenesis_oversize (cfg : Config) (raw : ByteArray) (large : Zcash.Types.maxBlockBytes < raw.size) :
      Supply memory sdk s .start (openGenesis cfg raw)
        (fun out next t => out = .error (.malformed .caller "genesis bytes") ∧ next = .start ∧ t = s)
  | openGenesis_configuration_refused {cfg : Config} {raw : ByteArray} {cause}
      (size : raw.size ≤ Zcash.Types.maxBlockBytes)
      (bad : cfg.execution.checkProfile cfg.profile = .error cause) :
      Supply memory sdk s .start (openGenesis cfg raw)
        (fun out next t => out = .error (.unsupported .deployment (LocalStartupError.configuration cause).message) ∧
          next = .start ∧ t = s)
  | openGenesis_genesis_refused {cfg : Config} {raw : ByteArray} {cause}
      (size : raw.size ≤ Zcash.Types.maxBlockBytes)
      (selected : cfg.execution.checkProfile cfg.profile = .ok ())
      (bad : LocalHeader.initializeGenesis cfg.profile raw = .error cause) :
      Supply memory sdk s .start (openGenesis cfg raw)
        (fun out next t => out = .error (genesisRefusal cause) ∧ next = .start ∧ t = s)
  | openGenesis_cache_refused {cfg : Config} {raw : ByteArray} {initial cause}
      (size : raw.size ≤ Zcash.Types.maxBlockBytes)
      (selected : cfg.execution.checkProfile cfg.profile = .ok ())
      (genesis : LocalHeader.initializeGenesis cfg.profile raw = .ok initial)
      (bad : CacheRefusal cfg cause) :
      Supply memory sdk s .start (openGenesis cfg raw)
        (fun out next t => out = .error (.unsupported .deployment cause.message) ∧ next = .start ∧ t = s)
  | receive_earlier {root h i parent path input rank}
      (parentAt : RetainedAt h i parent path) (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
      (earlier : EarlierReceipt i rank parent.rank input)
      (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
      (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => ∃ x j, out = .ok x ∧ x.parent = parent.rank ∧ x.source = input ∧ x.rank = rank ∧
          next = .live root h j ∧ ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧
          SubmissionFresh h j x ∧ EarlierReceipt j x.rank x.parent x.source)
  | validate_checkAt_guard {root h i x status}
      (issued : SubmissionFresh h i x) (guard : CheckAtGuard i.book x.rank x.source status) (budget : Nat)
      (flag : FlagRead memory s h i (checkWith x budget)) (finish : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, next = .live root h j ∧ ReportOnly i j (checkWith x budget) ∧
          out = .error (statusError status))
  | install_required {root h i ticket winner}
      (nomination : NominatedAt h i ticket winner)
      (host : ∀ registry : Registry sdk root i,
          PublishHost memory s sdk root h i winner registry nomination.chosen)
      (finalize : Finalize memory s h i (publicationCommand i winner)) :
      Supply memory sdk s (.live root h i) (install h ticket (some ticket.required))
        (fun out next _ => ∃ result j, out = .ok result ∧ next = .live root h j ∧
          InstalledAt i j winner result ∧ j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices)
  | install_sufficient_allowance {root h i ticket winner budget}
      (nomination : NominatedAt h i ticket winner)
      (adequate : ticket.required ≤ budget)
      (host : ∀ registry : Registry sdk root i,
          PublishHost memory s sdk root h i winner registry nomination.chosen)
      (finalize : Finalize memory s h i (publicationCommand i winner)) :
      Supply memory sdk s (.live root h i) (install h ticket (some budget))
        (fun out next _ => ∃ result j, out = .ok result ∧ next = .live root h j ∧
          InstalledAt i j winner result ∧ j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices)
  | observe_transferred {owner h} (spent : HandleSpent memory h s) (frame : HandleFrame memory h s) :
      Supply memory sdk s owner (observe h)
        (fun out next t => out = .error .closed ∧ next = owner ∧ HandleSpent memory h t)
  | current_transferred {owner h} (spent : HandleSpent memory h s) (frame : HandleFrame memory h s) :
      Supply memory sdk s owner (current h)
        (fun out next t => out = .error .closed ∧ next = owner ∧ HandleSpent memory h t)
  | openCut_transferred {owner cut} (spent : CutSpent memory cut s) (frame : CutFrame memory cut s) :
      Supply memory sdk s owner (openCut cut)
        (fun out next t => out = .error .closed ∧ next = owner ∧ CutSpent memory cut t)
  | openGenesis_complete {cfg raw}
      (source : Opening sdk cfg.profile raw)
      (execution : cfg.execution = .local sdk)
      (keys : Parameters)
      (refs : StartHost)
      (physical : refs.live 9 s)
      (allocation : ∀ p root t, RawLocalOpening.Opened refs keys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
      Supply memory sdk s .start (openGenesis cfg raw)
        (fun out next _ => ∃ h i root,
          out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
          LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
          Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧
          (∀ input, i.fresh 0 input) ∧ i.sink = cfg.sink ∧ i.book.limits = cfg.limits ∧
          next = .live root h i ∧ RankCoordinates i)
  | observe_complete {root h i} :
      Supply memory sdk s (.live root h i) (observe h)
        (fun out next _ => out = .ok i.observation ∧ next = .live root h i)
  | current_complete {root h i} :
      Supply memory sdk s (.live root h i) (current h)
        (fun out next _ => ∃ value,
          out = .ok value ∧ CurrentAt h i value ∧ next = .live root h i)
  | retained_complete {root h i rank path}
      (represented : Selection.findTip i.book rank = some ⟨rank,path⟩) :
      Supply memory sdk s (.live root h i) (retained h rank)
        (fun out next _ => ∃ value,
          out = .ok value ∧ value.rank = rank ∧ RetainedAt h i value path ∧ next = .live root h i)
  | retained_absent {root h i rank}
      (absent : Selection.findTip i.book rank = none) :
      Supply memory sdk s (.live root h i) (retained h rank)
        (fun out next _ => out = .error (.selection .unknownParent) ∧ next = .live root h i)
  | receive_framed {root h i parent path input}
      (parentAt : RetainedAt h i parent path)
      (framed : Framed input)
      (clock : input.receivedAt < 2 ^ 64)
      (fresh : i.fresh parent.rank input)
      (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
        (receiveDecision i parent.rank input))
      (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => ∃ submitted j,
          out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧ j.state = i.state ∧
          next = .live root h j ∧
          ReceivedAt h j submitted path ∧
          j.provider = i.provider ∧
          j.book.tips = i.book.tips ∧
          j.book.current = i.book.current ∧ j.rank = i.rank ∧
          RegisteredAt i j parent.rank input submitted)
  | receive_spool_denied {root h i parent path input}
      (parentAt : RetainedAt h i parent path)
      (framed : Framed input)
      (clock : input.receivedAt < 2 ^ 64)
      (fresh : i.fresh parent.rank input)
      (host : DecisionDenial memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
        (receiveDecision i parent.rank input))
      (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ out = .error (.operational .spool "mandatory spool") ∧
          DecisionWithheldAt i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧ j.nomination = i.nomination)
  | receive_again {root h i parent path input original rank}
      (parentAt : RetainedAt h i parent path)
      (framed : Framed input)
      (attempt : Selection.AttemptFor ⟨parent.rank,original⟩ input)
      (seen : Selection.first i.book ⟨parent.rank,input⟩ = some rank)
      (registered : i.book.notices.lookup rank = some ⟨parent.rank,original⟩)
      (pending : Selection.findTip i.book rank = none)
      (position : rank ≤ i.book.notices.length)
      (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
      (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => ∃ submitted j,
          out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧ submitted.rank = rank ∧
          j.book = i.book ∧
          next = .live root h j ∧
          ReceivedAt h j submitted path ∧
          j.provider = i.provider ∧ j.rank = i.rank ∧
          ∃ delivery, ReportedAt i j (.receive ⟨parent.rank,input⟩ wireRefusal) false 0 delivery)
  | receive_existing {root h i parent path status rank cause input}
      (retained : RetainedAt h i parent path)
      (size : input.raw.size ≤ Zcash.Types.maxBlockBytes)
      (clock : input.receivedAt < 2 ^ 64)
      (existing : ExistingReceipt i parent input status rank cause)
      (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
      (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧ ExistingResponse h j parent input status rank cause out)
  | receive_foreign {root h i parent}
      (foreign : ForeignRetained memory h parent)
      (input : Input) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => out = .error .stale ∧ next = .live root h i)
  | receive_clock_refused {root h i parent path input}
      (parentAt : RetainedAt h i parent path)
      (size : input.raw.size ≤ Zcash.Types.maxBlockBytes)
      (unrepresentable : 2^64 ≤ input.receivedAt) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => out = .error (.malformed .caller "receipt time") ∧ next = .live root h i)
  | receive_oversize {root h i parent path input}
      (retained : RetainedAt h i parent path)
      (large : Zcash.Types.maxBlockBytes < input.raw.size) :
      Supply memory sdk s (.live root h i) (receive h parent input)
        (fun out next _ => out = .error (.malformed .caller "block bytes") ∧ next = .live root h i)
  | residual_local {root h i}
      (x : Submission) :
      Supply memory sdk s (.live root h i) (residual h x)
        (fun out next _ => ResidualAt h i x out ∧ next = .live root h i)
  | validateHybrid_nonempty {root h i x receipts}
      (nonempty : receipts ≠ [])
      (budget : Nat) :
      Supply memory sdk s (.live root h i) (validateHybrid h x receipts budget)
        (fun out next _ =>
          ((SubmissionFresh h i x → out = .error (.unsupported .mode "external receipts")) ∧
            (¬ SubmissionFresh h i x → out = .error .stale)) ∧
          next = .live root h i)
  | validate_positive_budget {root h i x path child budget}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (source : Valid sdk path.state x.source child)
      (host : BudgetCheckHost memory s sdk h i x path child source budget)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ r j,
          out = .ok r ∧ next = .live root h j ∧ BudgetValidatedAt sdk h i j x path child budget r)
  | validate_tree_job_stop_budget {root h i x path scope budget f}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (prior : LocalSource.TreeJobPrefix sdk i.provider path.state x.source scope)
      (host : TreeJobRefusalHost memory s h i x path budget f)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, (f = .resource ∨ f = .provider) ∧ out = .error (checkError budget f) ∧
          next = .live root h j ∧ RefusedAt i j x budget f)
  | validate_unsupported_deployment {root h i x path budget}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (unsupported : i.provider.rejectsNextEra path.state = true)
      (storage : GuardRefusalStorage memory s h i x path budget .signatureDeployment)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.unsupported .deployment "historical signature deployment") ∧
          next = .live root h j ∧ RefusedAt i j x budget .signatureDeployment)
  | validate_empty_admission {root h i x path budget}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (source : LocalSource.EmptyAdmission sdk path.state x.source)
      (host : RefusalHost memory s h i x path LocalSource.emptyAdmissionCause budget)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.rejected LocalSource.emptyAdmissionCause) ∧
          (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
          next = .live root h j ∧ RefusedAt i j x budget LocalSource.emptyAdmissionCause)
  | validate_empty_admission_spool_denied {root h i x path budget stage}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (source : LocalSource.EmptyAdmission sdk path.state x.source)
      (host : NegativeCheckDenialHost memory s h i x path budget LocalSource.emptyAdmissionCause stage
        (LocalSource.IssueAt i.provider))
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error LocalSource.emptyAdmissionCause))
  | validate_clock_deferral_spool_denied {root h i x path era commitments budget stage}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (deployment : LocalSource.SupportedDeployment sdk path.state era)
      (reached : LocalSource.HeaderPrefix path.state x.source era commitments)
      (clock : LocalSource.DeferredClock path.state x.source commitments.projection.block)
      (host : NegativeCheckDenialHost memory s h i x path budget LocalSource.headerClockCause stage
        (LocalSource.IssueAt i.provider))
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error LocalSource.headerClockCause))
  | validate_reached_header_budget {root h i x path f budget}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (source : ReachedHeader sdk path.state x.source f)
      (host : RefusalHost memory s h i x path f budget)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (checkError budget f) ∧
          next = .live root h j ∧ RefusedAt i j x budget f)
  | validate_refused_source_budget {root h i x path f budget}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (source : RefusedSource sdk i.provider path.state x.source f)
      (host : RefusedSource.Support memory s h i x path sdk f budget)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.rejected f) ∧ next = .live root h j ∧ RefusedAt i j x budget f)
  | validate_joinsplit_proof_budget {root h i x path budget}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (source : JoinSplitProofSource sdk i.provider path.state x.source)
      (host : JoinSplitRejectionHost memory s h i x path budget)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j f, out = .error (.rejected f) ∧
          ApplicableRejection sdk i.provider path.state x.source f ∧
          next = .live root h j ∧ RefusedAt i j x budget f)
  | validate_no_allowed_budget {root h i x path era commitments budget}
      (received : ReceivedAt h i x path) (positive : 0 < budget)
      (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
      (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
      (host : BudgetDecisionRefusalHost memory s h i x path budget)
      (finalize : Finalize memory s h i (checkWith x budget))
      (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j f, out = .error (.rejected f) ∧ DecisionRejection path.state x.source commitments f ∧
          next = .live root h j ∧ RefusedAt i j x budget f)
  | validate_tree_job_spool_denied {root h i x path scope budget f stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (prior : LocalSource.TreeJobPrefix sdk i.provider path.state x.source scope)
      (host : TreeJobDenialHost memory s h i x path budget f stage)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error f))
  | validate_unsupported_deployment_spool_denied {root h i x path budget stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (unsupported : i.provider.rejectsNextEra path.state = true)
      (host : DeploymentDenialHost memory s h i x path budget stage)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error .signatureDeployment))
  | validate_zero_budget_spool_denied {root h i x path stage}
      (received : ReceivedAt h i x path)
      (host : ZeroCheckDenialHost memory s h i x path stage)
      (finalize : Finalize memory s h i (checkWith x 0)) :
      Supply memory sdk s (.live root h i) (validate h x 0)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path 0 stage (.error .attemptBudget))
  | validate_positive_budget_spool_denied {root h i x path child budget stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (source : Valid sdk path.state x.source child)
      (host : BudgetCheckDenialHost memory s sdk h i x path child source budget stage)
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ (j : Index) (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider),
          let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
          out = .error (.operational .spool "mandatory spool") ∧ next = .live root h j ∧
          BudgetWithheldAt i j x path budget stage (.ok quote.checked))
  | validate_invalid_budget_spool_denied {root h i x path f budget stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
      (host : NegativeCheckDenialHost memory s h i x path budget f stage (BranchProbe.LocalSource.IssueAt i.provider))
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error f))
  | validate_late_invalid_spool_denied {root h i x path f budget stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget) (source : BranchProbe.LocalSource.LateInvalid sdk i.provider path.state x.source f)
      (host : NegativeCheckDenialHost memory s h i x path budget f stage (BranchProbe.LocalSource.FinishIssueAt i.provider))
      (finalize : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ BudgetWithheldAt i j x path budget stage (.error f))
  | validate_no_allowed_spool_denied {root h i x path era commitments budget stage}
      (received : ReceivedAt h i x path)
      (positive : 0 < budget)
      (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
      (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
      (host : DecisionCheckDenialHost memory s h i x path budget stage)
      (finalize : Finalize memory s h i (checkWith x budget))
      (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j f, out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ DecisionRejection path.state x.source commitments f ∧
          BudgetWithheldAt i j x path budget stage (.error f))
  | validate_prepared_no_allowed_semantic {root h i x path era commitments scope}
      (received : ReceivedAt h i x path)
      (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
      (prep : LocalSource.Preparation path.state x.source scope)
      (fields : ActionReadbackDomain path.state x.source) (parent : ParentRead path.state x.source)
      (rules : PreparedSemanticDomain i.provider scope)
      (host : HealthyPreparedHost memory s h i x path scope)
      (finalize : Finalize memory s h i (checkCommand x))
      (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j f stage, out = .error (.rejected f) ∧
          next = .live root h j ∧ RefusedAt i j x 1 f ∧
          PreparedRejectionReadback sdk i.provider path.state x.source scope stage f)
  | validate_decision_partition {root h i x path era commitments}
      (received : ReceivedAt h i x path)
      (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
      (parent : ParentRead path.state x.source)
      (host : DecisionDispatchHost memory s h i x path)
      (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
        CheckHost memory s sdk h i x path child source)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next t => ∃ j, next = .live root h j ∧
          ((∃ child r, out = .ok r ∧ ValidatedAt memory sdk root h i j x path child r t ∧
               BudgetValidatedAt sdk h i j x path child 1 r) ∨
           (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
             ∃ f, out = .error (checkError 1 f) ∧ RefusedAt i j x 1 f ∧
               ReachedDecisionFailure sdk i.provider path.state x.source commitments f))
  | validate_complete {root h i x path child}
      (received : ReceivedAt h i x path)
      (source : Valid sdk path.state x.source child)
      (host : CheckHost memory s sdk h i x path child source)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next t => ∃ retained j,
          out = .ok retained ∧
          next = .live root h j ∧
          ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank)
  | validate_no_allowed {root h i x path era commitments}
      (received : ReceivedAt h i x path)
      (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
      (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
      (host : DecisionRefusalHost memory s h i x path)
      (finalize : Finalize memory s h i (checkCommand x))
      (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j f,
          out = .error (.rejected f) ∧ DecisionRejection path.state x.source commitments f ∧
          next = .live root h j ∧
          RefusedAt i j x 1 f)
  | validate_spool_denied {root h i x path child stage}
      (received : ReceivedAt h i x path)
      (source : Valid sdk path.state x.source child)
      (host : CheckDeniedHost memory s sdk h i x path child source stage)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j,
          out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ CheckWithheldAt i j x stage)
  | validate_invalid_spool_denied {root h i x path f stage}
      (received : ReceivedAt h i x path)
      (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
      (host : ∀ start spool failed ctx t, CommandLock memory h s start →
        Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t →
        (∃ job, BranchProbe.LocalSource.IssueAt i.provider job t) ∧
        ∀ u, attemptWith i.provider (i.generation + 1) (configured i.provider false false)
          (parentController i path) (BranchProbe.LocalSource.candidate x.source) t = .ok (.error f) u →
          CheckDeniedRows stage i x path (.error f) ctx spool failed u)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j,
          out = .error (.operational .spool "mandatory spool") ∧
          next = .live root h j ∧ CheckWithheldAt i j x stage)
  | validate_refused_source {root h i x path f}
      (received : ReceivedAt h i x path)
      (source : RefusedSource sdk i.provider path.state x.source f)
      (host : RefusedSource.Support memory s h i x path sdk f)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j,
          out = .error (.rejected f) ∧ next = .live root h j ∧
          RefusedAt i j x 1 f)
  | validate_reached_header {root h i x path f}
      (received : ReceivedAt h i x path)
      (source : ReachedHeader sdk path.state x.source f)
      (host : RefusalHost memory s h i x path f)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j,
          out = .error (checkError 1 f) ∧ next = .live root h j ∧
          RefusedAt i j x 1 f)
  | validate_joinsplit_proof {root h i x path scope}
      (received : ReceivedAt h i x path)
      (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider)
      (reached : BranchProbe.LocalSource.AuthorizationPrefix sdk path.state x.source scope)
      (action : LocalOriginalGates.ActionSource scope)
      (state : (LocalOriginalRows.selectedPlan i.provider scope).InputSource)
      (source : LocalOriginalFailuresJoinSplit.ProofFailure selected.phgr selected.groth16 scope
        (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
          (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))))
      (host : JoinSplitRejectionHost memory s h i x path)
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j call detail,
          out = .error (.rejected (.finish (.joinSplitInputs detail))) ∧
          LocalOriginalFailuresJoinSplit.ReachedProof selected.phgr selected.groth16 scope
            (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
              (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))) call ∧
          LocalOriginalFailuresJoinSplit.ProofCause call detail ∧
          next = .live root h j ∧
          RefusedAt i j x 1 (.finish (.joinSplitInputs detail)))
  | validate_joinsplit_signature {root h i x path scope proof call}
      (received : ReceivedAt h i x path)
      (reached : BranchProbe.LocalSource.AuthorizationPrefix sdk path.state x.source scope)
      (action : LocalOriginalGates.ActionSource scope)
      (state : (LocalOriginalRows.selectedPlan i.provider scope).InputSource)
      (proofs : JoinSplitPlan.ProofRoute.Source scope
        (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
          (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))) i.provider.proofRoute [] proof)
      (source : LocalOriginalFailuresJoinSplit.SignatureFailure sdk scope
        (externalJobs i.provider.state (i.provider.receiptMode.jobs scope)) proof call)
      (host : RefusalHost memory s h i x path (joinSplitSignatureCause sdk scope call))
      (finalize : Finalize memory s h i (checkCommand x)) :
      Supply memory sdk s (.live root h i) (validate h x)
        (fun out next _ => ∃ j,
          out = .error (.rejected (joinSplitSignatureCause sdk scope call)) ∧
          next = .live root h j ∧
          RefusedAt i j x 1 (joinSplitSignatureCause sdk scope call))
  | validate_zero_budget {root h i x path}
      (received : ReceivedAt h i x path)
      (storage : ZeroStorage memory s h i x path)
      (finalize : Finalize memory s h i (checkWith x 0)) :
      Supply memory sdk s (.live root h i) (validate h x 0)
        (fun out next _ => ∃ j,
          out = .error (.quota ⟨.attemptBudget,some 1,some 0,some 0⟩) ∧
          next = .live root h j ∧
          RefusedAt i j x 0 .attemptBudget)
  | validate_stale {root h i x}
      (stale : ¬ SubmissionFresh h i x)
      (budget : Nat) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => out = .error .stale ∧ next = .live root h i)
  | validate_duplicate {root h i x tip}
      (issued : SubmissionFresh h i x)
      (present : Selection.findTip i.book x.rank = some tip)
      (budget : Nat)
      (flag : FlagRead memory s h i (checkWith x budget))
      (finish : Finalize memory s h i (checkWith x budget)) :
      Supply memory sdk s (.live root h i) (validate h x budget)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ ReportOnly i j (checkWith x budget) ∧ out = .error (.selection .duplicate))
  | nominate_complete {root h i}
      (policy : SelectionReady i)
      (storage : DecisionStorage memory s h i .plan (nominationDecision i))
      (finalize : Finalize memory s h i .plan) :
      Supply memory sdk s (.live root h i) (nominate h)
        (fun out next _ => ∃ ticket j winner,
          out = .ok ticket ∧
          j.book = i.book ∧
          next = .live root h j ∧ NominatedAt h j ticket winner ∧
          Selection.Greatest i.book.tips i.book.limits i.book.current.active winner ∧
          j.rank = i.rank ∧ j.nomination = i.invocation ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery)
  | nominate_refused {root h i status}
      (policy : Selection.plan i.book = .error status)
      (storage : DecisionStorage memory s h i .plan (nominationDecision i))
      (finalize : Finalize memory s h i .plan) :
      Supply memory sdk s (.live root h i) (nominate h)
        (fun out next _ => ∃ j,
          out = .error (refusal status) ∧
          next = .live root h j ∧
          j.book = i.book ∧ j.run.saved = none ∧ Retains i j ∧
          ∃ delivery, ReportedAt i j .plan false 0 delivery)
  | nominate_spool_denied {root h i}
      (host : DecisionDenial memory s h i .plan (nominationDecision i))
      (finalize : Finalize memory s h i .plan) :
      Supply memory sdk s (.live root h i) (nominate h)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ out = .error (.operational .spool "mandatory spool") ∧
          DecisionWithheldAt i j .plan ∧ j.nomination = i.invocation)
  | install_complete {root h i ticket winner}
      (nomination : NominatedAt h i ticket winner)
      (host : ∀ registry : Registry sdk root i,
          PublishHost memory s sdk root h i winner registry nomination.chosen)
      (finalize : Finalize memory s h i (publicationCommand i winner)) :
      Supply memory sdk s (.live root h i) (install h ticket)
        (fun out next _ => ∃ result j,
          out = .ok result ∧
          next = .live root h j ∧ InstalledAt i j winner result ∧
          j.book.tips = i.book.tips ∧
          j.book.notices = i.book.notices)
  | install_torn {root h i ticket winner sink}
      (nomination : NominatedAt h i ticket winner)
      (host : ∀ registry : Registry sdk root i,
          PublishHost memory s sdk root h i winner registry nomination.chosen)
      (configured : i.sink = some sink)
      (output : TornOutputHost memory s h i (publicationCommand i winner) sink) :
      Supply memory sdk s (.live root h i) (install h ticket)
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ TornInstalledAt i j winner result ∧
          j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices)
  | install_spool_denied {root h i ticket winner}
      (nomination : NominatedAt h i ticket winner)
      (host : ∀ registry : Registry sdk root i,
          PublishDeniedHost memory s sdk root h i winner registry nomination.chosen)
      (finalize : Finalize memory s h i (publicationCommand i winner)) :
      Supply memory sdk s (.live root h i) (install h ticket)
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ WithheldAt i j winner result)
  | install_decision_denied_with_allowance {root h i ticket winner} {budget : Option Nat}
      (nomination : NominatedAt h i ticket winner)
      (adequate : ticket.required ≤ budget.getD ticket.required)
      (host : ∀ registry : Registry sdk root i,
          PublishDeniedHost memory s sdk root h i winner registry nomination.chosen)
      (finalize : Finalize memory s h i (.publish (Selection.ticket i.book winner) budget)) :
      Supply memory sdk s (.live root h i) (install h ticket budget)
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ PublicationDecisionDeniedAt i j winner budget result)
  | install_quota_row_denied {root h i ticket winner n}
      (nomination : NominatedAt h i ticket winner)
      (short : n < (Selection.replacement i.book winner).length)
      (host : ∀ registry : Registry sdk root i,
          QuotaRowDeniedHost memory s sdk root h i winner n registry nomination.chosen)
      (finalize : Finalize memory s h i (quotaRowDeniedCommand i winner n)) :
      Supply memory sdk s (.live root h i) (install h ticket (some n))
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ QuotaRowDeniedAt i j winner n result)
  | install_quota_decision_denied {root h i ticket winner n}
      (nomination : NominatedAt h i ticket winner)
      (short : n < (Selection.replacement i.book winner).length)
      (host : ∀ registry : Registry sdk root i,
          QuotaDecisionDeniedHost memory s sdk root h i winner n registry nomination.chosen)
      (finalize : Finalize memory s h i (quotaDecisionDeniedCommand i winner n)) :
      Supply memory sdk s (.live root h i) (install h ticket (some n))
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ QuotaDecisionDeniedAt i j winner n result)
  | install_tree_job_interrupted {root h i ticket winner n allowance writes}
      (nomination : NominatedAt h i ticket winner)
      (short : n < (Selection.replacement i.book winner).length) (room : n < allowance)
      (host : ∀ registry : Registry sdk root i,
          TreeJobInterruptedHost memory s sdk root h i winner n allowance writes registry nomination.chosen)
      (finalize : Finalize memory s h i (treeJobInterruptedCommand i winner allowance)) :
      Supply memory sdk s (.live root h i) (install h ticket (some allowance))
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ TreeJobInterruptedAt i j winner n allowance writes result)
  | install_reached_interruption {root h i ticket winner} {mode : LocalHistory.InterruptionCase}
      (nomination : NominatedAt h i ticket winner)
      (short : mode.ordinal < (Selection.replacement i.book winner).length) (allowed : mode.hasAllowance)
      (host : ∀ registry : Registry sdk root i,
          ReachedInterruptionHost memory s sdk root h i winner mode registry nomination.chosen)
      (finalize : Finalize memory s h i (reachedInterruptionCommand i winner mode)) :
      Supply memory sdk s (.live root h i) (install h ticket mode.budget)
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ ReachedInterruptionAt i j winner mode result)
  | install_interrupted {root h i ticket winner stop}
      (nomination : NominatedAt h i ticket winner)
      (short : stop.ordinal < (Selection.replacement i.book winner).length)
      (host : ∀ registry : Registry sdk root i,
          InterruptedHost memory s sdk root h i winner stop registry nomination.chosen)
      (finalize : Finalize memory s h i (interruptionCommand i winner stop)) :
      Supply memory sdk s (.live root h i) (install h ticket stop.budget)
        (fun out next _ => ∃ result j,
          out = .ok result ∧ next = .live root h j ∧ InterruptedAt i j winner stop result)
  | install_stale_without_nomination {root h i}
      (empty : i.run.saved = none)
      (ticket : Ticket)
      (budget : Option Nat) :
      Supply memory sdk s (.live root h i) (install h ticket budget)
        (fun out next _ => out = .error .stale ∧ next = .live root h i)
  | install_stale_coordinates {root h i j ticket winner}
      (nomination : NominatedAt h i ticket winner)
      (stale : i.generation ≠ j.generation ∨ i.revision ≠ j.revision ∨ i.nomination ≠ j.nomination)
      (budget : Option Nat) :
      Supply memory sdk s (.live root h j) (install h ticket budget)
        (fun out next _ => out = .error .stale ∧ next = .live root h j)
  | install_foreign {root h old i j ticket winner}
      (different : SeparateOwners h old)
      (prior : NominatedAt old i ticket winner)
      (budget : Option Nat) :
      Supply memory sdk s (.live root h j) (install h ticket budget)
        (fun out next _ => out = .error .stale ∧ next = .live root h j)
  | rewind_complete {root h i target path}
      (targetAt : RetainedAt h i target path)
      (ready : RewindReady sdk root i target.rank path)
      (host : DecisionStorage memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base))
      (finalize : Finalize memory s h i (.rewind target.rank)) :
      Supply memory sdk s (.live root h i) (rewind h target)
        (fun out next _ => ∃ j result,
          next = .live root h j ∧ out = .ok result ∧ RewoundAt sdk root i j target path result)
  | rewind_refused {root h i target path status}
      (targetAt : RetainedAt h i target path)
      (denial : RewindDenial i.book target.rank path status)
      (flag : FlagRead memory s h i (.rewind target.rank))
      (finalize : Finalize memory s h i (.rewind target.rank)) :
      Supply memory sdk s (.live root h i) (rewind h target)
        (fun out next _ => ∃ result j,
          out = .ok result ∧
          next = .live root h j ∧ j.run = i.run ∧
          j.rank = i.rank ∧ j.nomination = i.nomination ∧ result.committed = false ∧
          result.refusal = some (refusal status) ∧ result.progress = 0 ∧
          result.installed = j.observation ∧
          ReportedAt i j (.rewind target.rank) false 0 result.delivery)
  | rewind_spool_denied {root h i target path}
      (targetAt : RetainedAt h i target path)
      (ready : RewindReady sdk root i target.rank path)
      (host : DecisionDenial memory s h i (.rewind target.rank) (rewindDecision i target.rank ready.base))
      (finalize : Finalize memory s h i (.rewind target.rank)) :
      Supply memory sdk s (.live root h i) (rewind h target)
        (fun out next _ => ∃ j result,
          next = .live root h j ∧ out = .ok result ∧
          DecisionWithheldAt i j (.rewind target.rank) ∧ result.committed = false ∧ result.refusal = some (.operational .spool "mandatory spool") ∧ result.progress = 0 ∧
          result.installed = j.observation ∧
          ReportedAt i j (.rewind target.rank) false 0 result.delivery)
  | rewind_foreign {root h i target}
      (foreign : ForeignRetained memory h target) :
      Supply memory sdk s (.live root h i) (rewind h target)
        (fun out next _ => out = .error .stale ∧ next = .live root h i)
  | configure_complete {root h i limits}
      (host : DecisionStorage memory s h i (.configure limits) (configureDecision i limits))
      (finalize : Finalize memory s h i (.configure limits)) :
      Supply memory sdk s (.live root h i) (configure h limits)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ out = .ok () ∧ ConfiguredAt i j limits)
  | configure_spool_denied {root h i limits}
      (host : DecisionDenial memory s h i (.configure limits) (configureDecision i limits))
      (finalize : Finalize memory s h i (.configure limits)) :
      Supply memory sdk s (.live root h i) (configure h limits)
        (fun out next _ => ∃ j,
          next = .live root h j ∧ out = .error (.operational .spool "mandatory spool") ∧
          DecisionWithheldAt i j (.configure limits))
  | checkpoint_complete {root h i} :
      Supply memory sdk s (.live root h i) (checkpoint h)
        (fun out next t => ∃ cut j,
          out = .ok cut ∧
          j.book = i.book ∧
          j.rank = i.rank ∧
          j.provider = i.provider ∧
          next = .cut root cut j ∧ HandleSpent memory h t ∧ j.observation = i.observation ∧
          j.sink = i.sink)
  | openCut_complete {root cut i} :
      Supply memory sdk s (.cut root cut i) (openCut cut)
        (fun out next t => ∃ h,
          out = .ok h ∧
          next = .live root h i ∧ CutSpent memory cut t ∧ ∀ old, ReopenKeySupply memory cut s old → SeparateOwners h old)
  | close_live {root h i}
      (host : HandleCloseHost memory h i s) :
      Supply memory sdk s (.live root h i) (close h)
        (fun out next _ => ∃ result,
          ClosedWith result out ∧ next = .closed h)
  | close_cut {root cut i}
      (host : CutCloseHost memory cut i s) :
      Supply memory sdk s (.cut root cut i) (CheckedCut.close cut)
        (fun out next _ => ∃ result,
          ClosedWith result out ∧ next = .disposed cut)
  | observe_spent {h}
      (release : HandleRelease memory h s) :
      Supply memory sdk s (.closed h) (observe h)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | current_spent {h}
      (release : HandleRelease memory h s) :
      Supply memory sdk s (.closed h) (current h)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | retained_spent {h}
      (release : HandleRelease memory h s)
      (rank : Nat) :
      Supply memory sdk s (.closed h) (retained h rank)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | receive_spent {h}
      (release : HandleRelease memory h s)
      (parent : Retained)
      (input : Input) :
      Supply memory sdk s (.closed h) (receive h parent input)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | residual_spent {h}
      (release : HandleRelease memory h s)
      (x : Submission) :
      Supply memory sdk s (.closed h) (residual h x)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | validate_spent {h}
      (release : HandleRelease memory h s)
      (x : Submission)
      (budget : Nat) :
      Supply memory sdk s (.closed h) (validate h x budget)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | validateHybrid_spent {h}
      (release : HandleRelease memory h s)
      (x : Submission)
      (receipts : List Zcash.Primitives.Historical.Receipt)
      (budget : Nat) :
      Supply memory sdk s (.closed h) (validateHybrid h x receipts budget)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | nominate_spent {h}
      (release : HandleRelease memory h s) :
      Supply memory sdk s (.closed h) (nominate h)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | install_spent {h}
      (release : HandleRelease memory h s)
      (ticket : Ticket)
      (budget : Option Nat) :
      Supply memory sdk s (.closed h) (install h ticket budget)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | rewind_spent {h}
      (release : HandleRelease memory h s)
      (target : Retained) :
      Supply memory sdk s (.closed h) (rewind h target)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | configure_spent {h}
      (release : HandleRelease memory h s)
      (limits : Limits) :
      Supply memory sdk s (.closed h) (configure h limits)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | checkpoint_spent {h}
      (release : HandleRelease memory h s) :
      Supply memory sdk s (.closed h) (checkpoint h)
        (fun out next _ => out = .error .closed ∧ next = .closed h)
  | close_spent {h}
      (release : HandleRelease memory h s) :
      Supply memory sdk s (.closed h) (close h)
        (fun out next _ => out = .ok () ∧ next = .closed h)
  | openCut_spent_at {cut}
      (release : CutRelease memory cut s) :
      Supply memory sdk s (.disposed cut) (openCut cut)
        (fun out next _ => out = .error .closed ∧ next = .disposed cut)
  | close_cut_spent {cut}
      (release : CutRelease memory cut s) :
      Supply memory sdk s (.disposed cut) (CheckedCut.close cut)
        (fun out next _ => out = .ok () ∧ next = .disposed cut)

/-- Adequacy is a theorem for every case, never a premise to a command. -/
theorem Supply.run {memory sdk s owner α} {command : IO (Except Error α)} {effect}
    (supply : Supply memory sdk s owner command effect) (owned : Owns memory sdk owner s) :
    At command s (fun out t => ∃ next, effect out next t ∧ Owns memory sdk next t) := by
  cases supply with
  | openGenesis_oversize cfg raw large =>
    exact (Proofs.openGenesis_oversize cfg raw s large).weaken fun _ _ h => ⟨.start,⟨h.1,rfl,h.2⟩,trivial⟩
  | openGenesis_configuration_refused size bad =>
    exact (Proofs.openGenesis_configuration_refused size bad).weaken fun _ _ h => ⟨.start,⟨h.1,rfl,h.2⟩,trivial⟩
  | openGenesis_genesis_refused size selected bad =>
    exact (Proofs.openGenesis_genesis_refused size selected bad).weaken fun _ _ h => ⟨.start,⟨h.1,rfl,h.2⟩,trivial⟩
  | openGenesis_cache_refused size selected genesis bad =>
    exact (Proofs.openGenesis_cache_refused size selected genesis bad).weaken fun _ _ h => ⟨.start,⟨h.1,rfl,h.2⟩,trivial⟩
  | @receive_earlier root h i parent path input rank parentAt framed clock earlier flag finish =>
    refine (Proofs.receive_earlier owned parentAt framed clock earlier flag finish).weaken ?_
    rintro _ _ ⟨x,j,p,q,r,e,cert,info⟩
    exact ⟨.live root h j,⟨x,j,p,q,r,e,rfl,info⟩,cert⟩
  | @validate_checkAt_guard root h i x status issued guard budget flag finish =>
    refine (Proofs.validate_checkAt_guard owned issued guard budget flag finish).weaken ?_
    rintro _ _ ⟨j,cert,report⟩
    exact ⟨.live root h j,⟨j,rfl,report⟩,cert⟩
  | @install_required root h i ticket winner nomination host finalize =>
    refine (Proofs.install_with_allowance (budget := some ticket.required) owned nomination (.inr rfl)
      (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_sufficient_allowance root h i ticket winner budget nomination adequate host finalize =>
    refine (Proofs.install_sufficient_allowance (budget := some budget) owned nomination adequate
      (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | observe_transferred spent frame =>
    refine (Proofs.observe_transferred spent frame).weaken ?_
    rintro _ _ ⟨ret,same⟩
    exact ⟨_,⟨ret,rfl,memory.cell_of same spent⟩,Owns.frame owned same⟩
  | current_transferred spent frame =>
    refine (Proofs.current_transferred spent frame).weaken ?_
    rintro _ _ ⟨ret,same⟩
    exact ⟨_,⟨ret,rfl,memory.cell_of same spent⟩,Owns.frame owned same⟩
  | openCut_transferred spent frame =>
    refine (Proofs.openCut_transferred spent frame).weaken ?_
    rintro _ _ ⟨ret,same⟩
    exact ⟨_,⟨ret,rfl,memory.cell_of same spent⟩,Owns.frame owned same⟩
  | @openGenesis_complete cfg raw source execution keys refs physical allocation =>
    refine (Proofs.openGenesis_complete_coordinates source execution keys refs physical allocation).weaken ?_
    rintro _ _ ⟨h,i,root,out,state,rank,generation,source,derived,hit,fresh,sink,limits,cert,tips⟩
    exact ⟨.live root h i,⟨h,i,root,out,state,rank,generation,source,derived,hit,fresh,sink,limits,
      rfl,RankCoordinates.genesis cert rank state tips⟩,cert⟩
  | @observe_complete root h i =>
    refine (Proofs.observe_complete owned).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @current_complete root h i =>
    refine (Proofs.current_complete owned).weaken ?_
    rintro _ _ ⟨value,p0,p1,cert⟩
    exact ⟨.live root h i,⟨value,p0,p1,rfl⟩,cert⟩
  | @retained_complete root h i rank path represented =>
    refine (Proofs.retained_complete owned represented).weaken ?_
    rintro _ _ ⟨value,p0,p1,p2,cert⟩
    exact ⟨.live root h i,⟨value,p0,p1,p2,rfl⟩,cert⟩
  | @retained_absent root h i rank absent =>
    refine (Proofs.retained_absent owned absent).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @receive_framed root h i parent path input parentAt framed clock fresh storage finalize =>
    refine (Proofs.receive_framed_coordinates owned parentAt framed clock fresh storage finalize).weaken ?_
    rintro _ _ ⟨submitted,j,p0,p1,p2,p3,cert,p5,p6,p7,p8⟩
    exact ⟨.live root h j,⟨submitted,j,p0,p1,p2,p3,rfl,p5,p6,p7,p8⟩,cert⟩
  | @receive_spool_denied root h i parent path input parentAt framed clock fresh host finalize =>
    refine (Proofs.receive_spool_denied owned parentAt framed clock fresh host finalize).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2,p3⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2,p3⟩,cert⟩
  | @receive_again root h i parent path input original rank parentAt framed attempt seen registered pending position flag finalize =>
    refine (Proofs.receive_again_coordinates owned parentAt framed attempt seen registered pending position flag finalize).weaken ?_
    rintro _ _ ⟨submitted,j,p0,p1,p2,p3,p4,cert,p6,p7,p8⟩
    exact ⟨.live root h j,⟨submitted,j,p0,p1,p2,p3,p4,rfl,p6,p7,p8⟩,cert⟩
  | @receive_existing root h i parent path status rank cause input retained size clock existing flag finish =>
    refine (Proofs.receive_existing owned retained size clock existing flag finish).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2⟩,cert⟩
  | @receive_foreign root h i parent foreign input =>
    refine (Proofs.receive_foreign owned foreign input).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @receive_clock_refused root h i parent path input parentAt size unrepresentable =>
    refine (Proofs.receive_clock_refused owned parentAt size unrepresentable).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @receive_oversize root h i parent path input retained large =>
    refine (Proofs.receive_oversize owned retained large).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @residual_local root h i x =>
    refine (Proofs.residual_local owned x).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @validateHybrid_nonempty root h i x receipts nonempty budget =>
    refine (Proofs.validateHybrid_nonempty owned nonempty budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @validate_positive_budget root h i x path child budget received positive source host finalize =>
    refine (Proofs.validate_positive_budget owned received positive source host finalize).weaken ?_
    rintro _ _ ⟨r,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨r,j,ret,rfl,info⟩,cert⟩
  | @validate_tree_job_stop_budget root h i x path scope budget f received positive prior host finalize =>
    refine (Proofs.validate_tree_job_stop owned received positive prior host finalize).weaken ?_
    rintro _ _ ⟨j,kind,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,kind,ret,rfl,info⟩,cert⟩
  | @validate_unsupported_deployment root h i x path budget received positive unsupported storage finalize =>
    refine (Proofs.validate_unsupported_deployment owned received positive unsupported storage finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_empty_admission root h i x path budget received positive source host finalize =>
    refine (Proofs.validate_empty_admission owned received source host finalize positive).weaken ?_
    rintro _ _ ⟨j,reported,excluded,cert,refused⟩
    exact ⟨.live root h j,⟨j,reported,excluded,rfl,refused⟩,cert⟩
  | @validate_empty_admission_spool_denied root h i x path budget stage received positive source host finalize =>
    refine (Proofs.validate_empty_admission_spool_denied owned received positive source host finalize).weaken ?_
    rintro _ _ ⟨j,reported,excluded,cert,withheld⟩
    exact ⟨.live root h j,⟨j,reported,excluded,rfl,withheld⟩,cert⟩
  | @validate_clock_deferral_spool_denied root h i x path era commitments budget stage received positive deployment reached clock host finalize =>
    refine (Proofs.validate_clock_deferral_spool_denied owned received positive deployment reached clock host finalize).weaken ?_
    rintro _ _ ⟨j,reported,cert,withheld⟩
    exact ⟨.live root h j,⟨j,reported,rfl,withheld⟩,cert⟩
  | @validate_reached_header_budget root h i x path f budget received positive source host finalize =>
    refine (Proofs.validate_reached_header owned received source host finalize positive).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_refused_source_budget root h i x path f budget received positive source host finalize =>
    refine (Proofs.validate_refused_source owned received source host finalize positive).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_joinsplit_proof_budget root h i x path budget received positive source host finalize =>
    obtain ⟨selected,scope,reached,action,state,failed⟩ := source
    refine (Proofs.validate_joinsplit_proof owned received selected reached action state failed host finalize positive).weaken ?_
    rintro _ _ ⟨j,call,detail,ret,original,matching,cert,info⟩
    exact ⟨.live root h j,⟨j,_,ret,.inr ⟨selected,scope,reached,action,state,call,detail,original,matching,rfl⟩,
      rfl,info⟩,cert⟩
  | @validate_no_allowed_budget root h i x path era commitments budget received positive domain tail host finalize no =>
    refine (Proofs.validate_no_allowed_budget owned received positive domain tail host finalize no).weaken ?_
    rintro _ _ ⟨j,f,ret,cause,cert,info⟩
    exact ⟨.live root h j,⟨j,f,ret,cause,rfl,info⟩,cert⟩
  | @validate_tree_job_spool_denied root h i x path scope budget f stage received positive prior host finalize =>
    refine (Proofs.validate_tree_job_spool_denied owned received positive prior host finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_unsupported_deployment_spool_denied root h i x path budget stage received positive unsupported host finalize =>
    refine (Proofs.validate_unsupported_deployment_spool_denied owned received positive unsupported host finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_zero_budget_spool_denied root h i x path stage received host finalize =>
    refine (Proofs.validate_zero_budget_spool_denied owned received host finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_positive_budget_spool_denied root h i x path child budget stage received positive source host finalize =>
    refine (Proofs.validate_positive_budget_spool_denied owned received positive source host finalize).weaken ?_
    rintro _ _ ⟨j,selected,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,selected,ret,rfl,info⟩,cert⟩
  | @validate_invalid_budget_spool_denied root h i x path f budget stage received positive source host finalize =>
    refine (Proofs.validate_invalid_budget_spool_denied owned received positive source host finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_late_invalid_spool_denied root h i x path f budget stage received positive source host finalize =>
    refine (Proofs.validate_late_invalid_spool_denied owned received positive source host finalize).weaken ?_
    rintro _ _ ⟨j,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,ret,rfl,info⟩,cert⟩
  | @validate_no_allowed_spool_denied root h i x path era commitments budget stage received positive domain tail host finalize no =>
    refine (Proofs.validate_no_allowed_spool_denied owned received positive domain tail host finalize no).weaken ?_
    rintro _ _ ⟨j,f,ret,cert,info⟩
    exact ⟨.live root h j,⟨j,f,ret,rfl,info⟩,cert⟩
  | @validate_prepared_no_allowed_semantic root h i x path era commitments scope received domain prep fields parent rules host finalize no =>
    refine (Proofs.validate_prepared_no_allowed_semantic owned received domain prep fields parent rules host finalize no).weaken ?_
    rintro _ _ ⟨j,f,stage,rejected,live,refusal,reached⟩
    exact ⟨.live root h j,⟨j,f,stage,rejected,rfl,refusal,reached⟩,live⟩
  | @validate_decision_partition root h i x path era commitments received domain parent host positive finalize =>
    refine (Proofs.validate_decision_partition owned received domain parent host positive finalize).weaken ?_
    rintro out t (⟨child,r,j,ret,checked,budget⟩ | ⟨no,j,f,ret,live,refusal,reached⟩)
    · have ⟨_,_,_,_,_,_,_,cert,_⟩ := checked
      exact ⟨.live root h j,⟨j,rfl,.inl ⟨child,r,ret,checked,budget⟩⟩,cert⟩
    · exact ⟨.live root h j,⟨j,rfl,.inr ⟨no,f,ret,refusal,reached⟩⟩,live⟩
  | @validate_complete root h i x path child received source host finalize =>
    refine (Proofs.validate_complete_coordinates owned received source host finalize).weaken ?_
    rintro _ _ ⟨retained,j,p0,validated,rank⟩
    have cert := validated
    obtain ⟨_,_,_,_,_,_,_,cert,_⟩ := cert
    exact ⟨.live root h j,⟨retained,j,p0,rfl,validated,rank⟩,cert⟩
  | @validate_no_allowed root h i x path era commitments received domain tail host finalize no =>
    refine (Proofs.validate_no_allowed owned received domain tail host finalize no).weaken ?_
    rintro _ _ ⟨j,f,p0,p1,cert,p3⟩
    exact ⟨.live root h j,⟨j,f,p0,p1,rfl,p3⟩,cert⟩
  | @validate_spool_denied root h i x path child stage received source host finalize =>
    refine (Proofs.validate_spool_denied owned received source host finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_invalid_spool_denied root h i x path f stage received source host finalize =>
    refine (Proofs.validate_invalid_spool_denied owned received source host finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_refused_source root h i x path f received source host finalize =>
    refine (Proofs.validate_refused_source owned received source host finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_reached_header root h i x path f received source host finalize =>
    refine (Proofs.validate_reached_header owned received source host finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_joinsplit_proof root h i x path scope received selected reached action state source host finalize =>
    refine (Proofs.validate_joinsplit_proof owned received selected reached action state source host finalize).weaken ?_
    rintro _ _ ⟨j,call,detail,p0,p1,p2,cert,p4⟩
    exact ⟨.live root h j,⟨j,call,detail,p0,p1,p2,rfl,p4⟩,cert⟩
  | @validate_joinsplit_signature root h i x path scope proof call received reached action state proofs source host finalize =>
    refine (Proofs.validate_joinsplit_signature owned received reached action state proofs source host finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_zero_budget root h i x path received storage finalize =>
    refine (Proofs.validate_zero_budget owned received storage finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2⟩,cert⟩
  | @validate_stale root h i x stale budget =>
    refine (Proofs.validate_stale owned stale budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @validate_duplicate root h i x tip issued present budget flag finish =>
    refine (Proofs.validate_duplicate owned issued present budget flag finish).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2⟩,cert⟩
  | @nominate_complete root h i policy storage finalize =>
    refine (Proofs.nominate_complete_coordinates owned policy storage finalize).weaken ?_
    rintro _ _ ⟨ticket,j,winner,p0,p1,cert,p3,p4⟩
    exact ⟨.live root h j,⟨ticket,j,winner,p0,p1,rfl,p3,p4⟩,cert⟩
  | @nominate_refused root h i status policy storage finalize =>
    refine (Proofs.nominate_refused_coordinates owned policy storage finalize).weaken ?_
    rintro _ _ ⟨j,p0,cert,p2,p3,p4⟩
    exact ⟨.live root h j,⟨j,p0,rfl,p2,p3,p4⟩,cert⟩
  | @nominate_spool_denied root h i host finalize =>
    refine (Proofs.nominate_spool_denied owned host finalize).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2,p3⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2,p3⟩,cert⟩
  | @install_complete root h i ticket winner nomination host finalize =>
    refine (Proofs.install_complete owned nomination (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,p0,cert,p2,p3,p4⟩
    exact ⟨.live root h j,⟨result,j,p0,rfl,p2,p3,p4⟩,cert⟩
  | @install_torn root h i ticket winner sink nomination host configured output =>
    refine (Proofs.install_torn_complete owned nomination (host (LiveAt.registry owned)) configured output).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_spool_denied root h i ticket winner nomination host finalize =>
    refine (Proofs.install_spool_denied owned nomination (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨result,j,p0,rfl,p2⟩,cert⟩
  | @install_decision_denied_with_allowance root h i ticket winner budget nomination adequate host finalize =>
    refine (Proofs.install_decision_denied_with_allowance (budget := budget) owned nomination adequate
      (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_quota_row_denied root h i ticket winner n nomination short host finalize =>
    refine (Proofs.install_quota_row_denied owned nomination short (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_quota_decision_denied root h i ticket winner n nomination short host finalize =>
    refine (Proofs.install_quota_decision_denied owned nomination short (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_tree_job_interrupted root h i ticket winner n allowance writes nomination short room host finalize =>
    refine (Proofs.install_tree_job_interrupted owned nomination short room
      (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_reached_interruption root h i ticket winner mode nomination short allowed host finalize =>
    refine (Proofs.install_reached_interruption owned nomination short allowed
      (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @install_interrupted root h i ticket winner stop nomination short host finalize =>
    refine (Proofs.install_interrupted owned nomination short (host (LiveAt.registry owned)) finalize).weaken ?_
    rintro _ _ ⟨result,j,p0,cert,p2⟩
    exact ⟨.live root h j,⟨result,j,p0,rfl,p2⟩,cert⟩
  | @install_stale_without_nomination root h i empty ticket budget =>
    refine (Proofs.install_stale_without_nomination owned empty ticket budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @install_stale_coordinates root h i j ticket winner nomination stale budget =>
    refine (Proofs.install_stale_coordinates owned nomination stale budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h j,⟨p0,rfl⟩,cert⟩
  | @install_foreign root h old i j ticket winner different prior budget =>
    refine (Proofs.install_foreign owned different prior budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h j,⟨p0,rfl⟩,cert⟩
  | @rewind_complete root h i target path targetAt ready host finalize =>
    refine (Proofs.rewind_complete owned targetAt ready host finalize).weaken ?_
    rintro _ _ ⟨j,result,cert,p1,p2⟩
    exact ⟨.live root h j,⟨j,result,rfl,p1,p2⟩,cert⟩
  | @rewind_refused root h i target path status targetAt denial flag finalize =>
    refine (Proofs.rewind_refused owned targetAt denial flag finalize).weaken ?_
    rintro _ _ ⟨result,j,ret,cert,info⟩
    exact ⟨.live root h j,⟨result,j,ret,rfl,info⟩,cert⟩
  | @rewind_spool_denied root h i target path targetAt ready host finalize =>
    refine (Proofs.rewind_spool_denied owned targetAt ready host finalize).weaken ?_
    rintro _ _ ⟨j,result,cert,p1,p2,p3,p4,p5,p6,p7⟩
    exact ⟨.live root h j,⟨j,result,rfl,p1,p2,p3,p4,p5,p6,p7⟩,cert⟩
  | @rewind_foreign root h i target foreign =>
    refine (Proofs.rewind_foreign owned foreign).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.live root h i,⟨p0,rfl⟩,cert⟩
  | @configure_complete root h i limits host finalize =>
    refine (Proofs.configure_complete owned host finalize).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2⟩,cert⟩
  | @configure_spool_denied root h i limits host finalize =>
    refine (Proofs.configure_spool_denied owned host finalize).weaken ?_
    rintro _ _ ⟨j,cert,p1,p2⟩
    exact ⟨.live root h j,⟨j,rfl,p1,p2⟩,cert⟩
  | @checkpoint_complete root h i =>
    refine (Proofs.checkpoint_complete owned).weaken ?_
    rintro _ _ ⟨cut,j,p0,p1,p2,p3,cert,p5,p6,p7⟩
    exact ⟨.cut root cut j,⟨cut,j,p0,p1,p2,p3,rfl,p5,p6,p7⟩,cert⟩
  | @openCut_complete root cut i =>
    refine (Proofs.openCut_complete owned).weaken ?_
    rintro _ _ ⟨h,p0,cert,p2,p3⟩
    exact ⟨.live root h i,⟨h,p0,rfl,p2,p3⟩,cert⟩
  | @close_live root h i host =>
    refine (Proofs.close_live owned host).weaken ?_
    rintro _ _ ⟨result,p0,cert⟩
    exact ⟨.closed h,⟨result,p0,rfl⟩,cert⟩
  | @close_cut root cut i host =>
    refine (Proofs.close_cut owned host).weaken ?_
    rintro _ _ ⟨result,p0,cert⟩
    exact ⟨.disposed cut,⟨result,p0,rfl⟩,cert⟩
  | @observe_spent h release =>
    refine (Proofs.observe_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @current_spent h release =>
    refine (Proofs.current_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @retained_spent h release rank =>
    refine (Proofs.retained_spent owned release rank).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @receive_spent h release parent input =>
    refine (Proofs.receive_spent owned release parent input).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @residual_spent h release x =>
    refine (Proofs.residual_spent owned release x).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @validate_spent h release x budget =>
    refine (Proofs.validate_spent owned release x budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @validateHybrid_spent h release x receipts budget =>
    refine (Proofs.validateHybrid_spent owned release x receipts budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @nominate_spent h release =>
    refine (Proofs.nominate_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @install_spent h release ticket budget =>
    refine (Proofs.install_spent owned release ticket budget).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @rewind_spent h release target =>
    refine (Proofs.rewind_spent owned release target).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @configure_spent h release limits =>
    refine (Proofs.configure_spent owned release limits).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @checkpoint_spent h release =>
    refine (Proofs.checkpoint_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @close_spent h release =>
    refine (Proofs.close_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.closed h,⟨p0,rfl⟩,cert⟩
  | @openCut_spent_at cut release =>
    refine (Proofs.openCut_spent_at owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.disposed cut,⟨p0,rfl⟩,cert⟩
  | @close_cut_spent cut release =>
    refine (Proofs.close_cut_spent owned release).weaken ?_
    rintro _ _ ⟨p0,cert⟩
    exact ⟨.disposed cut,⟨p0,rfl⟩,cert⟩

/-- Finitely many binds. The continuation may branch on the *actual* returned value,
including a refusal or a noncommitting publication. Only services on reached
states are required. No hypothesis about the outcome of the next command. -/
inductive Ready (memory : Memory) (sdk : Deployment) {β : Type}
    (post : β → Owner → World → Prop) : Owner → World → IO β → Prop where
  | done {owner s a} (finish : post a owner s) : Ready memory sdk post owner s (pure a)
  | step {owner s α} {command : IO (Except Error α)} {effect : Effect α} {k : Except Error α → IO β}
      (supply : Supply memory sdk s owner command effect)
      (suffix : ∀ out next t, command s = .ok out t → effect out next t → Owns memory sdk next t →
        Ready memory sdk post next t (k out)) :
      Ready memory sdk post owner s (command >>= k)

/-- Every link records the public action's actual IO equation, its independent
footprint, and the ownership certificate used to justify the next link.
The returned value, installed state and delivery report are never rerun. -/
inductive Trace (memory : Memory) (sdk : Deployment) {β : Type} :
    Owner → World → IO β → β → Owner → World → Prop where
  | done {owner s a} (owned : Owns memory sdk owner s) :
      Trace memory sdk owner s (pure a) a owner s
  | step {owner s α} {command : IO (Except Error α)} {effect : Effect α} {k : Except Error α → IO β}
      {out next t a final u} (owned : Owns memory sdk owner s)
      (supply : Supply memory sdk s owner command effect)
      (ran : command s = .ok out t) (result : effect out next t)
      (tail : Trace memory sdk next t (k out) a final u) :
      Trace memory sdk owner s (command >>= k) a final u

theorem Ready.run {memory sdk owner s β} {program : IO β} {post}
    (ready : Ready memory sdk post owner s program) (owned : Owns memory sdk owner s) :
    At program s (fun a t => ∃ final,
      post a final t ∧ Owns memory sdk final t ∧ Trace memory sdk owner s program a final t) := by
  induction ready with
  | done finish => exact At.pure ⟨_,finish,owned,.done owned⟩
  | step supply _ ih =>
    obtain ⟨out,t,ran,next,result,after⟩ := supply.run owned
    apply bind_at ran
    refine (ih out next t ran result after after).weaken ?_
    rintro a u ⟨final,accepted,cert,tail⟩
    exact ⟨final,accepted,cert,.step owned supply ran result tail⟩

/-- Read back an independently observed evaluation, not an existentially
chosen successful return. A session may end on either side of `Except`. -/
theorem Ready.readback {memory sdk owner s β} {program : IO β} {post a t}
    (ready : Ready memory sdk post owner s program) (owned : Owns memory sdk owner s)
    (observed : program s = .ok a t) :
    ∃ final, post a final t ∧ Owns memory sdk final t ∧ Trace memory sdk owner s program a final t := by
  obtain ⟨_,_,ran,result⟩ := ready.run owned
  rw [observed] at ran
  cases ran
  exact result

theorem Trace.execution {memory sdk owner s β} {program : IO β} {a final t}
    (trace : Trace memory sdk owner s program a final t) :
    Owns memory sdk owner s ∧ program s = .ok a t ∧ Owns memory sdk final t := by
  induction trace with
  | done owned => exact ⟨owned,rfl,owned⟩
  | step owned _ ran _ _ ih =>
    refine ⟨owned,?_,ih.2.2⟩
    simp only [bindIO,EST.bind,ran]
    exact ih.2.1

/-- A nonempty trace with no IO assumptions: rejection happens before any
reference allocation, even if the host offers no usable storage. -/
theorem oversized_trace (memory : Memory) (sdk : Deployment) (cfg : Config) (raw : ByteArray) (s : World)
    (large : Zcash.Types.maxBlockBytes < raw.size) :
    Trace memory sdk .start s (openGenesis cfg raw >>= pure)
      (.error (.malformed .caller "genesis bytes")) .start s := by
  obtain ⟨_,_,ran,rfl,rfl⟩ := Proofs.openGenesis_oversize cfg raw s large
  exact .step trivial (.openGenesis_oversize cfg raw large) ran ⟨rfl,rfl,rfl⟩ (.done trivial)

/-- A live or cut owner can be used in a disjoint spent frame. Startup has
no prior capabilities; closed owners are accessed through `SpentProbe`. -/
inductive WorkingOwner : Owner → SpentInventory → Prop where
  | live {root h i inventory} : WorkingOwner (.live root h i) inventory
  | cut {root c i inventory} : WorkingOwner (.cut root c i) inventory
  | start : WorkingOwner .start []

private theorem WorkingOwner.enter {memory sdk inventory owner s} {laws : memory.FrameLaws}
    (working : WorkingOwner owner inventory) (owned : Owns memory sdk owner s)
    (framed : inventory.Holds memory s) : Owns (inventory.scope memory laws) sdk owner s := by
  cases working with
  | start => trivial
  | live => exact LiveAt.inInventory owned framed
  | cut => exact CutAt.inInventory owned framed

private theorem WorkingOwner.initialInventory {owner inventory}
    (working : WorkingOwner owner inventory) (start : owner = .start) : inventory = [] := by
  cases start
  cases working
  rfl

private theorem Owns.exitInventory {memory sdk inventory owner s} {laws : memory.FrameLaws}
    (owned : Owns (SpentInventory.scope inventory memory laws) sdk owner s)
    (initial : owner = .start → inventory = []) : Owns memory sdk owner s ∧ inventory.Holds memory s := by
  cases owner with
  | start =>
    have empty := initial rfl
    subst inventory
    exact ⟨trivial,SpentInventory.Holds.empty⟩
  | live => exact LiveAt.outInventory owned
  | cut => exact CutAt.outInventory owned
  | closed => exact ⟨owned.1,owned.2.1⟩
  | disposed => exact ⟨owned.1,owned.2.1⟩

private theorem Supply.start_of_start_result {memory sdk owner s α} {command : IO (Except Error α)}
    {effect out t} (supply : Supply memory sdk s owner command effect)
    (result : effect out .start t) : owner = .start := by
  cases supply with
  | observe_transferred | current_transferred | openCut_transferred => exact result.2.1.symm
  | _ => first | rfl | simp at result

private theorem Supply.retired_handle {memory sdk root h i nextRoot cut j s α} {command : IO (Except Error α)}
    {effect out t} (supply : Supply memory sdk s (.live root h i) command effect)
    (result : effect out (.cut nextRoot cut j) t) : HandleSpent memory h t := by
  cases supply with
  | checkpoint_complete =>
    obtain ⟨_,_,_,_,_,_,_,spent,_,_⟩ := result
    exact spent
  | _ => simp at result

private theorem Supply.retired_cut {memory sdk root cut i nextRoot h j s α} {command : IO (Except Error α)}
    {effect out t} (supply : Supply memory sdk s (.cut root cut i) command effect)
    (result : effect out (.live nextRoot h j) t) : CutSpent memory cut t := by
  cases supply with
  | openCut_complete => exact result.choose_spec.2.2.1
  | _ => simp at result

/-- Only capability-consuming commands extend the inventory; ordinary
commands and rejected probes leave it unchanged. -/
def retirement (inventory : SpentInventory) : Owner → Owner → SpentInventory
  | .live _ h _, .cut .. | .live _ h _, .closed .. => .handle h :: inventory
  | .cut _ c _, .live .. | .cut _ c _, .disposed .. => .cut c :: inventory
  | _, _ => inventory

private theorem retirement.extends (inventory : SpentInventory) (owner next : Owner) :
    List.Sublist inventory (retirement inventory owner next) := by
  cases owner <;> cases next <;>
    first | exact List.Sublist.refl _ | exact .cons _ (List.Sublist.refl _)

private theorem Supply.retirement_holds {memory sdk inventory owner next s α} {command : IO (Except Error α)}
    {laws : memory.FrameLaws} {effect out t}
    (supply : Supply (SpentInventory.scope inventory memory laws) sdk s owner command effect)
    (result : effect out next t) (owned : Owns (inventory.scope memory laws) sdk next t)
    (framed : inventory.Holds memory t) : (retirement inventory owner next).Holds memory t := by
  cases owner <;> cases next
  all_goals try exact framed
  · exact framed.pushHandle (supply.retired_handle result).1
  · cases supply with
    | close_live =>
      obtain ⟨_,_,same⟩ := result
      cases same
      exact framed.pushHandle owned.1
    | _ => simp at result
  · exact framed.pushCut (supply.retired_cut result).1
  · cases supply with
    | close_cut =>
      obtain ⟨_,_,same⟩ := result
      cases same
      exact framed.pushCut owned.1
    | _ => simp at result

abbrev FramedEffect (α : Type) := Except Error α → Owner → SpentInventory → World → Prop

/-- Supply for a working owner is the existing command supply instantiated
in the scoped store. A spent probe exercises an inventory entry without
substituting that entry for the current owner. -/
inductive FramedSupply (memory : Memory) (sdk : Deployment) (laws : memory.FrameLaws)
    (inventory : SpentInventory) (s : World) :
    Owner → {α : Type} → IO (Except Error α) → FramedEffect α → Prop where
  | command {owner α} {act : IO (Except Error α)} {effect}
      (working : WorkingOwner owner inventory)
      (supply : Supply (inventory.scope memory laws) sdk s owner act effect) :
      FramedSupply memory sdk laws inventory s owner act
        (fun out next after t => effect out next t ∧ after = retirement inventory owner next)
  | probe {owner capability α} {act : IO (Except Error α)} {answer}
      (member : capability ∈ inventory) (probe : SpentProbe capability act answer) :
      FramedSupply memory sdk laws inventory s owner act
        (fun out next after _ => out = answer ∧ next = owner ∧ after = inventory)

theorem FramedSupply.run {memory sdk laws owner inventory s α} {act : IO (Except Error α)} {effect}
    (supply : FramedSupply memory sdk laws inventory s owner act effect)
    (owned : Owns memory sdk owner s) (framed : inventory.Holds memory s) :
    At act s (fun out t => ∃ next after,
      effect out next after t ∧ Owns memory sdk next t ∧ after.Holds memory t ∧ List.Sublist inventory after) := by
  cases supply with
  | command working supply =>
    refine (supply.run (working.enter owned framed)).weaken ?_
    rintro out t ⟨next,result,localOwned⟩
    have initial : next = .start → inventory = [] := by
      intro same
      subst next
      exact working.initialInventory (supply.start_of_start_result result)
    obtain ⟨baseOwned,kept⟩ := localOwned.exitInventory initial
    exact ⟨next,retirement inventory owner next,⟨result,rfl⟩,baseOwned,
      supply.retirement_holds result localOwned kept,retirement.extends inventory owner next⟩
  | probe member probe =>
    refine (probe.run laws framed member).weaken ?_
    rintro _ _ ⟨closed,same⟩
    exact ⟨owner,inventory,⟨closed,rfl,rfl⟩,owned.frame same,framed.frame same,List.Sublist.refl _⟩

/-- The suffix receives both certificates at the actual command return.
The ledger never discards an entry and may grow across either transfer. -/
inductive FramedReady (memory : Memory) (sdk : Deployment) (laws : memory.FrameLaws) {β : Type}
    (post : β → Owner → SpentInventory → World → Prop) :
    Owner → SpentInventory → World → IO β → Prop where
  | done {owner inventory s a} (finish : post a owner inventory s) :
      FramedReady memory sdk laws post owner inventory s (pure a)
  | step {owner inventory s α} {act : IO (Except Error α)} {effect} {k : Except Error α → IO β}
      (supply : FramedSupply memory sdk laws inventory s owner act effect)
      (suffix : ∀ out next after t, act s = .ok out t → effect out next after t →
        Owns memory sdk next t → after.Holds memory t → FramedReady memory sdk laws post next after t (k out)) :
      FramedReady memory sdk laws post owner inventory s (act >>= k)

/-- Each step records the exact return, the continuing owner, and both
the old and the new inventory. -/
inductive FramedTrace (memory : Memory) (sdk : Deployment) (laws : memory.FrameLaws) {β : Type} :
    Owner → SpentInventory → World → IO β → β → Owner → SpentInventory → World → Prop where
  | done {owner inventory s a} (owned : Owns memory sdk owner s) (framed : inventory.Holds memory s) :
      FramedTrace memory sdk laws owner inventory s (pure a) a owner inventory s
  | step {owner inventory s α} {act : IO (Except Error α)} {effect} {k : Except Error α → IO β}
      {out next after t a final ledger u}
      (owned : Owns memory sdk owner s) (framed : inventory.Holds memory s)
      (supply : FramedSupply memory sdk laws inventory s owner act effect)
      (ran : act s = .ok out t) (result : effect out next after t) (extendsFrame : List.Sublist inventory after)
      (tail : FramedTrace memory sdk laws next after t (k out) a final ledger u) :
      FramedTrace memory sdk laws owner inventory s (act >>= k) a final ledger u

theorem FramedReady.run {memory sdk laws owner inventory s β} {program : IO β} {post}
    (ready : FramedReady memory sdk laws post owner inventory s program)
    (owned : Owns memory sdk owner s) (framed : inventory.Holds memory s) :
    At program s (fun a t => ∃ final ledger, post a final ledger t ∧ Owns memory sdk final t ∧
      ledger.Holds memory t ∧ List.Sublist inventory ledger ∧
        FramedTrace memory sdk laws owner inventory s program a final ledger t) := by
  induction ready with
  | done finish => exact At.pure ⟨_,_,finish,owned,framed,List.Sublist.refl _,.done owned framed⟩
  | step supply _ ih =>
    obtain ⟨out,t,ran,next,after,result,ownsNext,kept,extendsFrame⟩ := supply.run owned framed
    apply bind_at ran
    refine (ih out next after t ran result ownsNext kept ownsNext kept).weaken ?_
    rintro a u ⟨final,ledger,accepted,cert,inventoryAt,monotone,tail⟩
    exact ⟨final,ledger,accepted,cert,inventoryAt,extendsFrame.trans monotone,
      .step owned framed supply ran result extendsFrame tail⟩

theorem FramedTrace.execution {memory sdk laws owner inventory s β} {program : IO β} {a final ledger t}
    (trace : FramedTrace memory sdk laws owner inventory s program a final ledger t) :
    program s = .ok a t ∧ Owns memory sdk final t ∧ ledger.Holds memory t ∧ List.Sublist inventory ledger := by
  induction trace with
  | done owned framed => exact ⟨rfl,owned,framed,List.Sublist.refl _⟩
  | step _ _ _ ran _ extendsFrame _ ih =>
    refine ⟨?_,ih.2.1,ih.2.2.1,extendsFrame.trans ih.2.2.2⟩
    simp only [bindIO,EST.bind,ran]
    exact ih.1

theorem FramedReady.readback {memory sdk laws owner inventory s β} {program : IO β} {post a t}
    (ready : FramedReady memory sdk laws post owner inventory s program)
    (owned : Owns memory sdk owner s) (framed : inventory.Holds memory s) (observed : program s = .ok a t) :
    ∃ final ledger, post a final ledger t ∧ Owns memory sdk final t ∧ ledger.Holds memory t ∧
      List.Sublist inventory ledger ∧ FramedTrace memory sdk laws owner inventory s program a final ledger t := by
  obtain ⟨_,_,ran,result⟩ := ready.run owned framed
  rw [observed] at ran
  cases ran
  exact result

end Zcash.Validator.Historical.Proofs.Session
