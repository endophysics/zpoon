module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8LocalActionPublication
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Runtime.NU8WorkerLedger
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8LocalActionPublication

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch ShieldedState

abbrev WorkerOutput (α : Type) := EST.Out IO.Error IO.RealWorld α

@[expose] def workerExit (result : WorkerOutput α) : World := match result with
  | .ok _ w | .error _ w => w

private abbrev exit {α : Type} := @workerExit α

/-- The selected attempt, including its initial IO world. -/
structure WorkerSite (action : Option NU8Acceptance.ActionCheck := none)
    (record : Option (Report.AttemptRecord → IO Unit) := none) where mkAt ::
  session : Nat
  logs : IO.Ref (Array Json)
  scope : Scope
  start : World

abbrev WorkerSite.mk : Nat → IO.Ref (Array Json) → Scope → World → WorkerSite :=
  @WorkerSite.mkAt none none

/-- A non-owner operation does not change the accounted history other than
through legal interleaving. Both IO exit forms have an after-world. -/
@[expose] def PassiveAt (d : Deployment) (action : IO α) (u : World) : Prop :=
  (d.lock.state u).Continues (d.lock.state (workerExit (action u)))

private def workerObserve (d : Deployment) (config : Configuration) (route : ActionBatch) :
    NU8RedJubjub.Observers :=
  match route with
  | none => config.observe d.providers
  | some _ => { config.observe d.providers with action := none }

def workerFull (d : Deployment) (config : Configuration) (route : ActionBatch := none) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck d.providers (workerObserve d config route)

def workerResidual (d : Deployment) (config : Configuration) (route : ActionBatch := none) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (workerObserve d config route)

def workerActionObserver (config : Configuration) : NU8LocalAction.Observer :=
  NU8Acceptance.actionObserver config.log

/-- The selected wire call before the collector checks its resulting batch
schedule. The local and generic paths share the same lifetime and log cells. -/
def workerWire (d : Deployment) (token : NU8BatchOwner.Token plan)
    (limits : NU8MixedShieldedWire.Limits) (log : IO.Ref (List Json)) (config : Configuration)
    (route : ActionBatch) : IO (Except Failure (List (Batch.Reply plan))) :=
  match route with
  | none => NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) (config.saplingGate d.providers plan)
  | some (check,_) => NU8BatchWire.runLocalAction d.handle token limits d.providers.shielded log
      (workerFull d config route) (workerResidual d config route) (config.saplingGate d.providers plan)
      check (workerActionObserver config)

/-- The selected collector's actual wire call, before interpreting any of its
owner callbacks. Keeping both worlds accommodates subsequent worker failure. -/
structure FailedWireCall (d : Deployment) where
  plan : Parallel.Plan
  token : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  log : IO.Ref (List Json)
  config : Configuration
  route : ActionBatch
  start : World
  finish : World
  result : Except Failure (List (Batch.Reply plan))
  returned : workerWire d token limits log config route start = .ok result finish

abbrev FailedWireCall.action {d : Deployment} (c : FailedWireCall d) :=
  workerWire d c.token c.limits c.log c.config c.route

/-- Reads and updates are restricted to worker log and limit types: neither
the owner mutex state nor the lifetime cell is covered. -/
inductive WorkerRef : Type → Prop where
  | jsonArray : WorkerRef (Array Json)
  | strings : WorkerRef (Array String)
  | fields : WorkerRef (List (String × Json))
  | documents : WorkerRef (List (String × Report.Document))
  | rows : WorkerRef (List Json)
  | limits : WorkerRef NU8MixedShieldedWire.Limits
  | cap : WorkerRef Nat

def workerClose (d : Deployment) : IO Unit := NU8Acceptance.close d.providers

def Configuration.installLifetime (c : Configuration) (d : Deployment) (token : NU8BatchOwner.Token plan) :
    IO Unit := c.lifetime.set (some (lifetimeHooks d.handle token))

/-- Public representation of the two stored actions; neither is run by a
read. The representation places no restriction on the actions themselves. -/
abbrev LifetimeValue := Option (IO Bool × IO Unit)

private def lifetimeValue (value : Option NU8Acceptance.BatchLifetime) : LifetimeValue :=
  value.map fun h => (h.claim, h.retire)

def Configuration.readLifetime (c : Configuration) (u : World) : WorkerOutput LifetimeValue :=
  match (c.lifetime.get : IO _) u with
  | .ok h v => .ok (lifetimeValue h) v
  | .error e v => .error e v

abbrev ownerLifetime (d : Deployment) (token : NU8BatchOwner.Token plan) : LifetimeValue :=
  some (NU8BatchOwner.claim d.handle token, NU8BatchOwner.retire d.handle token)

def workerActionOrdinary (d : Deployment) (check : NU8Acceptance.ActionCheck) (session : Nat)
    (logs : IO.Ref (Array Json)) (scope : Scope)
    (record : Option (Report.AttemptRecord → IO Unit) := none) : IO (Except Failure (Ready scope)) :=
  NU8Acceptance.attemptWithAction d.providers session logs id none (some (check,none)) scope record

/-- The exact non-owner call sites of the opted-in branch, plus the opaque
ordinary worker branch. All are additionally restricted by `WorkerSite.Enters`. -/
inductive NonOwnerOp (d : Deployment) (site : WorkerSite action record) : {α : Type} → IO α → Prop where
  | makeRef (x : α) : NonOwnerOp d site (IO.mkRef x : IO (IO.Ref α))
  | readRef (kind : WorkerRef α) (r : IO.Ref α) : NonOwnerOp d site (r.get : IO α)
  | setRef (kind : WorkerRef α) (r : IO.Ref α) (x : α) : NonOwnerOp d site (r.set x : IO Unit)
  | modifyRef (kind : WorkerRef α) (r : IO.Ref α) (f : α → α) : NonOwnerOp d site (r.modify f : IO Unit)
  | readMode : NonOwnerOp d site (NU8BatchOwner.mode d.handle)
  | report : NonOwnerOp d site (NU8BatchOwner.reportDocument d.handle)
  | collectReport (body : Report.Document) : NonOwnerOp d site (Report.collect body)
  | emitReport (chosen : record = some emit) (row : Report.AttemptRecord) :
      NonOwnerOp d site (emit row)
  | ordinary : NonOwnerOp d site (ordinaryAttemptWithRecord d.providers site.session site.logs record site.scope)
  | actionOrdinary (check : NU8Acceptance.ActionCheck) :
      NonOwnerOp d site (workerActionOrdinary d check site.session site.logs site.scope record)
  | allocateSapling : NonOwnerOp d site d.providers.sapling.allocateJob
  | allocateAction : NonOwnerOp d site d.providers.action.allocateJob
  | close : NonOwnerOp d site (workerClose d)
  | pool (plan) : NonOwnerOp d site (NU8ParallelPool.create plan)
  | poolReport (pool) : NonOwnerOp d site (NU8ParallelPool.Pool.report pool)
  | ordinaryScripts (id packet prepared bound) :
      NonOwnerOp d site (NU8Transparent.collect d.providers.scripts id packet prepared bound)
  | parallelScripts (pool id packet prepared bound) :
      NonOwnerOp d site (NU8ParallelVM.collect pool d.providers.scripts id packet prepared bound)
  | ordinaryRecovery (job trace) :
      NonOwnerOp d site (NU8Recovery.selected d.providers.recoveryMode d.providers.shielded job trace)
  | parallelRecovery (pool job trace) :
      NonOwnerOp d site (NU8ParallelWire.recoverySelected pool d.providers.recoveryMode d.providers.shielded job trace)
  | header (c : Configuration) (route : ActionBatch) (candidate : Block.Result) :
      NonOwnerOp d site (Header.checkM (c.backendWith d.providers site.session d.handle route).ordinary.header site.scope candidate)
  | milestone (c : Configuration) (route : ActionBatch) (step : String) :
      NonOwnerOp d site ((c.backendWith d.providers site.session d.handle route).ordinary.milestone step)
  | trees (c : Configuration) (route : ActionBatch) (candidate : Economics.Candidate) (w : Work) :
      NonOwnerOp d site (let b := (c.backendWith d.providers site.session d.handle route).ordinary
        Trees.run b.sapling b.action (saplingContext site.scope b.treeJob candidate)
          (actionContext site.scope b.treeJob candidate) w.effects.inputs)
  | compare (c : Configuration) (route : ActionBatch) (mmr) :
      NonOwnerOp d site ((c.backendWith d.providers site.session d.handle route).ordinary.compare mmr)

/-- Distinguish the role of a primitive even if its IO action is extensionally
equal to one that serves a different role. -/
inductive WorkerOperationKind where
  | passive | allocate | claim | retire
  | begin (plan : Parallel.Plan)
  | beginSelected (plan : Parallel.Plan) (mode : Mode)
  | wire {plan : Parallel.Plan} (token : NU8BatchOwner.Token plan) (limits : NU8MixedShieldedWire.Limits)
      (log : IO.Ref (List Json)) (config : Configuration) (route : ActionBatch := none)
  | install (config : Configuration) {plan : Parallel.Plan} (token : NU8BatchOwner.Token plan)
  | load (config : Configuration)

abbrev FailedWireCall.operationKind {d : Deployment} (c : FailedWireCall d) : WorkerOperationKind :=
  .wire c.token c.limits c.log c.config c.route

/-- Reached operations other than lifetime reads or writes. Owner primitives
may advance the owner state but must not overwrite the worker's fresh cell. -/
inductive AwayFromLifetime (d : Deployment) (site : WorkerSite action record) :
    WorkerOperationKind → {α : Type} → IO α → Prop where
  | other : NonOwnerOp d site x → AwayFromLifetime d site .passive x
  | begin (p) : AwayFromLifetime d site (.begin p) (NU8BatchOwner.begin d.handle p)
  | beginSelected (p) (mode : Mode) :
      AwayFromLifetime d site (.beginSelected p mode) (NU8BatchOwner.beginSelected d.handle p mode)
  | claim (token : NU8BatchOwner.Token p) : AwayFromLifetime d site .claim (NU8BatchOwner.claim d.handle token)
  | retire (token : NU8BatchOwner.Token p) : AwayFromLifetime d site .retire (NU8BatchOwner.retire d.handle token)
  | wire (token : NU8BatchOwner.Token p) (limits log config route) :
      AwayFromLifetime d site (.wire token limits log config route) (workerWire d token limits log config route)

private abbrev makeLifetime : IO (IO.Ref (Option NU8Acceptance.BatchLifetime)) := IO.mkRef none

private def withHooks (c : Configuration) (empty : IO α)
    (use : NU8Acceptance.BatchLifetime → IO α) : IO α := do
  match ← c.lifetime.get with
  | some hooks => use hooks
  | _ => empty

private theorem io_bind_at (x : IO α) (k : α → IO β) (u : World) :
    (x >>= k) u = match x u with
    | .ok a v => k a v
    | .error e v => .error e v := by
  change EST.bind x k u = _
  unfold EST.bind
  cases x u <;> rfl

/-- The concrete decomposition is indexed by the worker action it interprets,
and by the configuration whose lifetime cell is in scope. No rule takes an
equality of IO actions as permission to add a subprogram to the selected tree. -/
private inductive Program (d : Deployment) (site : WorkerSite action record) :
    Option Configuration → {α : Type} → IO α → Type 1 where
  | pure (a : α) : Program d site life (pure a : IO α)
  | branch (cond : Bool) {yes no : IO α} :
      Program d site life yes → Program d site life no →
        Program d site life (if cond then yes else no)
  | bind {x : IO α} {f : α → IO β} :
      (first : Program d site life x) → (rest : ∀ a, Program d site life (f a)) → Program d site life (x >>= f)
  | skip {a : α} {f : α → IO β} :
      Program d site life (f a) → Program d site life ((pure a : IO α) >>= f)
  | catchIO {x : IO α} {f : IO.Error → IO α} :
      Program d site life x → (∀ e, Program d site life (f e)) →
        Program d site life (try x catch e => f e)
  | finallyIO {x : IO α} {cleanup : IO β} :
      (first : Program d site life x) → (last : Program d site life cleanup) →
        Program d site life (tryFinally x cleanup)
  | passive : NonOwnerOp d site x → Program d site life x
  | begin (p) : Program d site life (NU8BatchOwner.begin d.handle p)
  | beginSelected (p) (mode : Mode) : Program d site life (NU8BatchOwner.beginSelected d.handle p mode)
  | wire (token : NU8BatchOwner.Token p) (limits log config route) :
      Program d site life (workerWire d token limits log config route)
  | allocate {f : IO.Ref (Option NU8Acceptance.BatchLifetime) → IO α}
      (config : IO.Ref (Option NU8Acceptance.BatchLifetime) → Configuration)
      (cell : ∀ ref, (config ref).lifetime = ref)
      (next : ∀ ref, Program d site (some (config ref)) (f ref)) :
      Program d site none (makeLifetime >>= f)
  | install (c : Configuration) (token : NU8BatchOwner.Token p) :
      Program d site (some c) (c.installLifetime d token)
  | claim (c : Configuration) {noHooks : IO α} {next : Bool → IO α}
      (empty : Program d site (some c) noHooks) (claimed : ∀ b, Program d site (some c) (next b)) :
      Program d site (some c) (withHooks c noHooks fun hooks => hooks.claim >>= next)
  | retire (c : Configuration) : Program d site (some c) (withHooks c (pure ()) (·.retire))

variable {d : Deployment} {action : Option NU8Acceptance.ActionCheck}
  {record : Option (Report.AttemptRecord → IO Unit)} {site : WorkerSite action record}

local macro "program_ref" : tactic =>
  `(tactic| first
    | exact Program.passive (.makeRef _)
    | exact Program.passive (.readRef (by constructor) _)
    | exact Program.passive (.setRef (by constructor) _ _)
    | exact Program.passive (.modifyRef (by constructor) _ _))

private def Program.withTransparent {engines : NU8Acceptance.Engines} {logs : NU8Acceptance.Log}
    {next : NU8Transparent.Collected → IO (Except Failure α)}
    (scripts : ∀ id packet prepared bound,
      NonOwnerOp d site (engines.scripts d.providers.scripts id packet prepared bound))
    (tail : ∀ t, Program d site life (next t)) :
    Program d site life (NU8Acceptance.withTransparent engines d.providers session logs candidate next) := by
  unfold NU8Acceptance.withTransparent
  dsimp only
  split
  · apply Program.bind
    case first =>
      unfold NU8Acceptance.logScope
      apply Program.bind (by program_ref); intro _
      program_ref
    intro _
    apply Program.bind (by program_ref); intro bound
    apply Program.bind (Program.passive (scripts _ _ _ bound)); intro answer
    cases answer with
    | error e => cases e <;>
        first | apply Program.bind (by program_ref); intro _; exact .pure _ | exact .pure _
    | ok observed =>
      by_cases empty : observed.old.records.isEmpty = true <;> simp only [empty, ↓reduceIte]
      case' neg => apply Program.bind (by program_ref); intro _
      all_goals
        apply Program.skip
        apply Program.bind
        case first =>
          unfold NU8Acceptance.logTransparent
          apply Program.bind (by program_ref); intro _
          program_ref
        intro _
        split
        · exact .pure _
        · exact tail observed
  · exact .pure _

private noncomputable def Program.collect (config : Configuration) (plan : Parallel.Plan) (route : ActionBatch) :
    Program d site (some config) (NU8Acceptance.collectBatchWithAction d.providers d.handle config.log
      (workerObserve d config route) config.localSapling config.lifetime route plan) := by
  rcases route with _ | ⟨check,mode⟩ <;> unfold NU8Acceptance.collectBatchWithAction <;> dsimp only
  all_goals
    split
    case' h_1 => apply Program.withTransparent NonOwnerOp.ordinaryScripts
    case' h_2 =>
      apply Program.bind (Program.passive (.pool plan)); intro pool
      apply Program.finallyIO
      case last =>
        apply Program.bind (Program.passive (.poolReport pool)); intro _
        program_ref
      apply Program.withTransparent (NonOwnerOp.parallelScripts pool)
    all_goals
      intro t
      apply Program.bind (by program_ref); intro trace
      apply Program.bind (by program_ref); intro limits
      by_cases empty : plan.shielded.isEmpty = true <;> simp only [empty, ↓reduceIte]
      case' neg => apply Program.bind (by program_ref); intro _
      all_goals
        first
        | apply Program.bind (Program.begin plan); intro token
        | apply Program.bind (Program.beginSelected plan mode); intro issued
          cases issued
          case' error => exact .pure _
          rename_i token
        apply Program.bind (Program.install config token); intro _
        first
        | apply Program.bind (Program.wire token limits trace config none); intro result
        | apply Program.bind (Program.wire token limits trace config (some (check,mode))); intro collected
          apply Program.skip
          generalize (collected.bind fun rows => (ActionLocalSelection.checkBatch mode plan rows).map fun _ => rows) = result
        apply Program.bind (by program_ref); intro rows
        cases result with
        | error e =>
          by_cases empty : rows.isEmpty = true <;> simp only [empty, ↓reduceIte]
          · exact .pure _
          · apply Program.bind (by program_ref); intro _
            exact .pure _
        | ok replies =>
          apply Program.bind (by program_ref); intro _
          apply Program.skip
          apply Program.bind (by program_ref); intro recoveryTrace
          apply Program.bind (Program.passive (by first
            | exact .ordinaryRecovery _ recoveryTrace
            | exact .parallelRecovery _ _ recoveryTrace))
          intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          exact .pure _

private theorem Configuration.collect_eq (c : Configuration) (session : Nat) (route : ActionBatch) :
    (c.backendWith d.providers session d.handle route).collect =
      NU8Acceptance.collectBatchWithAction d.providers d.handle c.log (workerObserve d c route)
        c.localSapling c.lifetime route := by
  rcases route with _ | ⟨_,_⟩ <;> rfl

private noncomputable def Program.validate (c : Configuration) (route : ActionBatch) :
    Program d site (some c) (validateBatchM (c.backendWith d.providers site.session d.handle route) site.scope) := by
  unfold validateBatchM validateWithM
  split
  case' h_2 => exact .pure _
  apply Program.bind (Program.passive (.milestone c route "admitted")); intro _
  split
  case' h_1 => exact .pure _
  rename_i _ candidate _
  apply Program.bind (Program.passive (.milestone c route "prepared")); intro _
  apply Program.bind (Program.passive (.header c route _)); intro header
  split
  case' h_1 => exact .pure _
  rename_i _ work _
  apply Program.bind (Program.passive (.milestone c route "planned")); intro _
  apply Program.bind
  case first =>
    unfold readBatch
    dsimp only
    rw [Configuration.collect_eq]
    apply Program.bind (Program.collect c _ route); intro answer
    cases answer with
    | error => exact .pure _
    | ok =>
      apply Program.bind (Program.passive (.milestone c route "collected")); intro _
      exact .pure _
  intro checked
  cases checked with
  | error => exact .pure _
  | ok pair =>
    obtain ⟨auth, assurance⟩ := pair
    apply Program.bind (Program.passive (.milestone c route "authorized")); intro _
    apply Program.bind (Program.passive (.trees c route candidate work)); intro built
    cases built with
    | error => exact .pure _
    | ok trees =>
      apply Program.bind (Program.passive (.milestone c route "built")); intro _
      split
      case' h_1 => exact .pure _
      apply Program.bind (Program.passive (.milestone c route "constructed")); intro _
      apply Program.bind (Program.passive (.compare c route _)); intro answer
      split <;> exact .pure _

private noncomputable def Program.batchRun (c : Configuration) (route : ActionBatch) :
    Program d site (some c) (show IO (Except Failure (Ready site.scope)) from try
      if d.providers.localPedersen then
        ProtocolPedersen.withProfile site.scope
          (validateBatchM (c.backendWith d.providers site.session d.handle route) site.scope)
      else validateBatchM (c.backendWith d.providers site.session d.handle route) site.scope
      catch _ => Pure.pure (.error (.operational "native exchange"))) := by
  apply Program.catchIO _ (fun _ => .pure _)
  split
  · unfold ProtocolPedersen.withProfile
    split
    · exact Program.validate c route
    · split <;> exact .pure _
  · exact Program.validate c route

set_option maxHeartbeats 600000 in
private noncomputable def Program.attempt (route : ActionBatch) :
    Program d site none (NU8Acceptance.attemptWithAction d.providers site.session site.logs id
      (some d.handle) (route.map fun (check,mode) => (check,some mode)) site.scope record) := by
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  apply Program.branch _ (.pure _)
  apply Program.bind (Program.passive .allocateSapling); intro job
  cases job with
  | error =>
    apply Program.bind (Program.passive .close); intro _
    exact .pure _
  | ok job =>
    apply Program.bind (Program.passive .allocateAction); intro paired
    cases paired with
    | error =>
      apply Program.bind (Program.passive .close); intro _
      exact .pure _
    | ok paired =>
      by_cases pairedOk : (job == paired) = true <;> simp only [pairedOk, ↓reduceIte]
      case' neg =>
        apply Program.bind (Program.passive .close); intro _
        exact .pure _
      apply Program.bind (by program_ref); intro sapling
      apply Program.bind (by program_ref); intro action
      apply Program.bind (by program_ref); intro stages
      apply Program.bind
      case first =>
        unfold NU8Acceptance.Log.create
        apply Program.bind (by program_ref); intro _
        apply Program.bind (by program_ref); intro _
        exact .pure _
      intro logs
      apply Program.bind (by program_ref); intro saplingSigs
      apply Program.bind (by program_ref); intro localSapling
      apply Program.bind (by program_ref); intro actionSigs
      apply Program.bind
      case first =>
        unfold NU8Acceptance.planLimits
        apply Program.bind (by program_ref); intro _
        apply Program.bind (by program_ref); intro _
        exact .pure _
      intro limits
      apply Program.allocate (fun lifetime =>
        ⟨job,sapling,action,stages,logs,saplingSigs,localSapling,actionSigs,limits,lifetime⟩)
        (fun _ => rfl)
      intro lifetime
      apply Program.bind
      · apply Program.finallyIO
        case last => exact Program.retire _
        apply Program.bind
        case first =>
          let c : Configuration :=
            ⟨job,sapling,action,stages,logs,saplingSigs,localSapling,actionSigs,limits,lifetime⟩
          rcases route with _ | ⟨check,mode⟩
          · exact Program.batchRun c none
          · exact Program.batchRun c (some (check,mode))
        intro result
        cases result with
        | error => exact .pure _
        | ok ready =>
          apply Program.claim _
          · exact .pure _
          · intro claimed
            split <;> exact .pure _
      · intro terminal
        cases terminal with
        | error => exact .pure _
        | ok checked =>
          simp only [EarlyReturn.runK]
          apply Program.bind (Program.passive .report); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.skip
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          apply Program.bind (by program_ref); intro _
          split
          case' isTrue => apply Program.bind (by program_ref); intro _
          all_goals
            apply Program.skip
            cases checked
            case' error =>
              apply Program.bind (Program.passive .close); intro _
            all_goals
              apply Program.skip
              apply Program.bind (by program_ref); intro _
              split
              · apply Program.bind (Program.passive (.collectReport _)); intro _
                apply Program.bind (by program_ref); intro _
                exact .pure _
              · apply Program.bind (Program.passive (.emitReport rfl _)); intro _
                exact .pure _

private def selectedIO (route : Option NU8Acceptance.ActionCheck) (d : Deployment)
    (session : Nat) (logs : IO.Ref (Array Json)) (q : Scope)
    (record : Option (Report.AttemptRecord → IO Unit) := none) : IO (Except Failure (Ready q)) :=
  match route with
  | none => NU8BatchOwner.mode d.handle >>= fun
    | none => ordinaryAttemptWithRecord d.providers session logs record q
    | some _ => batchAttemptWithRecord d.providers session logs d.handle record q
  | some check =>
    if d.providers.redpallas.isSome then pure (.error (.unsupported "conflicting Action authorization modes"))
    else NU8BatchOwner.mode d.handle >>= fun
      | none => workerActionOrdinary d check session logs q record
      | some mode => NU8Acceptance.attemptWithAction d.providers session logs id (some d.handle)
          (some (check,some mode)) q record

private theorem selected_io {site : WorkerSite} :
    selectedAttempt d.providers site.session site.logs site.scope = selectedIO none d site.session site.logs site.scope := by
  unfold selectedAttempt NU8Acceptance.attemptSelected selectedIO
  rw [d.selected]
  have branch : (fun mode : Option Mode => NU8Acceptance.attemptUsing d.providers site.session site.logs id
      (if mode.isSome then some d.handle else none) site.scope) =
    (fun mode => match mode with
      | none => ordinaryAttempt d.providers site.session site.logs site.scope
      | some _ => batchAttempt d.providers site.session site.logs d.handle site.scope) := by
    funext mode
    cases mode <;> rfl
  exact congrArg (fun next => NU8BatchOwner.mode d.handle >>= next) branch

private theorem selected_action_io {site : WorkerSite (some check)} :
    NU8LocalAction.selectedActionAttempt d.providers check site.session site.logs site.scope =
      selectedIO (some check) d site.session site.logs site.scope := by
  unfold NU8LocalAction.selectedActionAttempt NU8Acceptance.attemptAuthorized selectedIO
  simp only [d.selected]
  by_cases conflict : d.providers.redpallas.isSome = true
  · simp only [conflict,↓reduceIte]
  · simp only [conflict]
    have branch : (fun mode : Option Mode => NU8Acceptance.attemptWithAction d.providers site.session site.logs id
        (if mode.isSome then some d.handle else none) (some (check,mode)) site.scope) =
      (fun mode => match mode with
        | none => workerActionOrdinary d check site.session site.logs site.scope
        | some mode => NU8Acceptance.attemptWithAction d.providers site.session site.logs id (some d.handle)
            (some (check,some mode)) site.scope) := by
      funext mode
      cases mode <;> rfl
    exact congrArg (fun next => NU8BatchOwner.mode d.handle >>= next) branch

private theorem selected_record_io {site : WorkerSite action (some emit)} :
    NU8Acceptance.attemptRecordAuthorized d.providers action site.session site.logs emit id site.scope =
      selectedIO action d site.session site.logs site.scope (some emit) := by
  unfold NU8Acceptance.attemptRecordAuthorized selectedIO
  cases action with
  | none =>
    simp only [Option.isSome,Bool.false_and,Bool.false_eq_true,↓reduceIte,d.selected]
    congr 1
    funext mode
    cases mode <;> rfl
  | some check =>
    simp only [Option.isSome,Bool.true_and,d.selected]
    split
    · rfl
    · congr 1
      funext mode
      cases mode <;> rfl

private noncomputable def Program.selected :
    Program d site none (selectedIO action d site.session site.logs site.scope record) := by
  cases action with
  | none =>
    exact .bind (.passive .readMode) fun
      | none => .passive .ordinary
      | some _ => Program.attempt none
  | some check =>
    apply Program.branch _
      (.pure (.error (.unsupported "conflicting Action authorization modes") : Except Failure (Ready site.scope)))
    exact .bind (.passive .readMode) fun
      | none => .passive (.actionOrdinary check)
      | some mode => Program.attempt (some (check,mode))

/-- The action and world at one primitive occurrence in the selected worker. -/
structure WorkerOperation where
  kind : WorkerOperationKind
  Result : Type
  action : IO Result
  start : World

private def Program.operations {x : IO α} (program : Program d site life x) (u : World) : List WorkerOperation :=
  match program with
  | .pure _ => []
  | .branch cond yes no => if cond then yes.operations u else no.operations u
  | .bind (x := first) head next => head.operations u ++
      match first u with
      | .error .. => []
      | .ok a v => (next a).operations v
  | .skip tail => tail.operations u
  | .catchIO (x := body) first handler => first.operations u ++
      match body u with
      | .ok .. => []
      | .error e v => (handler e).operations v
  | .finallyIO (x := body) first cleanup => first.operations u ++ cleanup.operations (exit (body u))
  | .allocate _ _ next => ⟨.allocate, _, makeLifetime, u⟩ ::
      match makeLifetime u with
      | .error .. => []
      | .ok ref v => (next ref).operations v
  | .claim c empty claimed => ⟨.load c, _, c.lifetime.get, u⟩ ::
      match (c.lifetime.get : IO _) u with
      | .error .. => []
      | .ok none v => empty.operations v
      | .ok (some hooks) v => ⟨.claim, _, hooks.claim, v⟩ ::
          match hooks.claim v with
          | .error .. => []
          | .ok b w => (claimed b).operations w
  | .retire c => ⟨.load c, _, c.lifetime.get, u⟩ ::
      match (c.lifetime.get : IO _) u with
      | .ok (some hooks) v => [⟨.retire, _, hooks.retire, v⟩]
      | _ => []
  | .passive _ => [⟨.passive, _, x, u⟩]
  | .begin plan => [⟨.begin plan, _, x, u⟩]
  | .beginSelected plan mode => [⟨.beginSelected plan mode, _, x, u⟩]
  | .install c token => [⟨.install c token, _, x, u⟩]
  | .wire token limits log config route => [⟨.wire token limits log config route, _, x, u⟩]

private theorem Program.operations_branch (cond : Bool) {x y : IO α}
    (yes : Program d site life x) (no : Program d site life y) (u : World) :
    (Program.branch cond yes no).operations u =
      if cond then yes.operations u else no.operations u := by simp only [Program.operations]

private theorem Program.operations_bind {x : IO α} {f : α → IO β}
    (first : Program d site life x) (rest : ∀ a, Program d site life (f a)) (u : World) :
    (Program.bind first rest).operations u = first.operations u ++
      match x u with
      | .error .. => []
      | .ok a v => (rest a).operations v := by simp only [Program.operations]

/-- The primitive trail is fixed before any frame is supplied. Arguments and
worlds come from the return equations of the selected worker's earlier steps. -/
noncomputable def WorkerSite.operations (s : WorkerSite action record) (d : Deployment) : List WorkerOperation :=
  (Program.selected (d := d) (site := s)).operations s.start

@[expose] def WorkerSite.Enters (s : WorkerSite action record) (d : Deployment) (kind : WorkerOperationKind)
    (x : IO α) (u : World) : Prop :=
  ⟨kind, α, x, u⟩ ∈ s.operations d

/-- A failed Sapling round allocation stops the opted-in worker before any
lifetime or wire operation; cleanup is still entered. -/
theorem WorkerSite.sapling_refusal_operations {d : Deployment} {s : WorkerSite}
    (enabled : NU8BatchOwner.mode d.handle s.start = .ok (some mode) u)
    (compatible : (d.providers.localRedJubjub && d.providers.localSapling.isSome) = false)
    (refused : d.providers.sapling.allocateJob u = .ok (.error reason) v) :
    s.operations d = [⟨.passive, _, NU8BatchOwner.mode d.handle, s.start⟩,
      ⟨.passive, _, d.providers.sapling.allocateJob, u⟩, ⟨.passive, _, workerClose d, v⟩] := by
  unfold WorkerSite.operations Program.selected
  erw [Program.operations_bind, enabled]
  change _ ++ (Program.attempt (d := d) (site := s) none).operations u = _
  unfold Program.attempt
  change _ ++ (Program.branch (d.providers.localRedJubjub && d.providers.localSapling.isSome)
    (.pure (.error (.unsupported "conflicting Sapling authorization modes") : Except Failure (Ready s.scope)))
    (Program.bind (Program.passive (.allocateSapling (d := d) (site := s))) _)).operations u = _
  rw [Program.operations_branch, compatible]
  change _ ++ (Program.bind (Program.passive (.allocateSapling (d := d) (site := s))) _).operations u = _
  erw [Program.operations_bind, refused]
  change [⟨.passive, _, NU8BatchOwner.mode d.handle, s.start⟩] ++
    ([⟨.passive, _, d.providers.sapling.allocateJob, u⟩] ++
      (Program.bind (.passive (.close (d := d) (site := s)))
        (fun _ => .pure (.error (.operational "Sapling round") : Except Failure (Ready s.scope)))).operations v) = _
  rw [Program.operations_bind]
  cases workerClose d v <;> rfl

theorem WorkerSite.sapling_refusal_return {d : Deployment} {s : WorkerSite}
    (enabled : NU8BatchOwner.mode d.handle s.start = .ok (some mode) u)
    (compatible : (d.providers.localRedJubjub && d.providers.localSapling.isSome) = false)
    (refused : d.providers.sapling.allocateJob u = .ok (.error reason) v)
    (closed : workerClose d v = .ok () w) :
    selectedAttempt d.providers s.session s.logs s.scope s.start = .ok (.error (.operational "Sapling round")) w := by
  rw [selected_io (site := s)]
  simp only [selectedIO]
  rw [io_bind_at, enabled]
  change batchAttempt d.providers s.session s.logs d.handle s.scope u = _
  unfold batchAttempt NU8Acceptance.attemptUsing NU8Acceptance.attemptWithAction
  dsimp only
  simp only [compatible,Bool.false_eq_true,↓reduceIte]
  rw [io_bind_at, refused]
  change ((workerClose d >>= fun _ => pure _) : IO (Except Failure (Ready s.scope))) v = _
  rw [io_bind_at, closed]
  rfl

/-- The gaps between reached wire calls consist of legal owner steps, not
assumed preservation of any command-local charge. -/
inductive WireTimeline (d : Deployment) (site : WorkerSite action record) :
    World → List (FailedWireCall d) → World → Prop where
  | passive : (d.lock.state u).Continues (d.lock.state v) → WireTimeline d site u [] v
  | wire (c : FailedWireCall d) (entered : site.Enters d c.operationKind c.action c.start) :
      WireTimeline d site u calls c.start → (d.lock.state c.finish).Continues (d.lock.state v) →
      WireTimeline d site u (calls ++ [c]) v

theorem WireTimeline.entered {d : Deployment} {calls : List (FailedWireCall d)} {c : FailedWireCall d}
    (timeline : WireTimeline d site u calls v) (seen : c ∈ calls) :
    site.Enters d c.operationKind c.action c.start := by
  induction timeline with
  | passive => exact (List.not_mem_nil seen).elim
  | wire next entered _ _ ih =>
    rcases List.mem_append.mp seen with earlier | last
    · exact ih earlier
    · cases List.mem_singleton.mp last
      exact entered

private theorem WireTimeline.after {d : Deployment} {calls : List (FailedWireCall d)}
    (a : WireTimeline d site u calls v)
    (b : (d.lock.state v).Continues (d.lock.state w)) : WireTimeline d site u calls w := by
  cases a with
  | passive past => exact .passive (past.trans b)
  | wire call entered past future => exact .wire call entered past (future.trans b)

private theorem WireTimeline.append {d : Deployment} {xs ys : List (FailedWireCall d)}
    (a : WireTimeline d site u xs v) (b : WireTimeline d site v ys w) :
    WireTimeline d site u (xs ++ ys) w := by
  induction b with
  | passive more => simpa only [List.append_nil] using a.after more
  | wire call entered previous future ih =>
    simpa only [List.append_assoc] using WireTimeline.wire call entered ih future

/-- Reached allocation of the lifetime cell used by this configuration. -/
def Configuration.FreshLifetime (c : Configuration) (d : Deployment) (site : WorkerSite action record)
    (u v : World) : Prop :=
  site.Enters d .allocate makeLifetime u ∧ makeLifetime u = .ok c.lifetime v

/-- Site of an actual read of this configuration's lifetime reference. -/
def Configuration.ReadsLifetime (c : Configuration) (d : Deployment) (site : WorkerSite action record) (u : World) : Prop :=
  site.Enters d (.load c) (c.lifetime.get : IO _) u

/-- Connect the public lifetime observations to IO-reference semantics
without exposing the worker's private payload representation. -/
theorem Configuration.lifetime_reference (c : Configuration) (d : Deployment)
    (action : Option NU8Acceptance.ActionCheck := none) :
    ∃ (α : Type) (ref : IO.Ref α) (initial : α) (decode : α → LifetimeValue),
      decode initial = none ∧
      (∀ {site : WorkerSite action record} {u v}, c.FreshLifetime d site u v ↔
        site.Enters d .allocate (IO.mkRef initial : IO (IO.Ref α)) u ∧
          (IO.mkRef initial : IO (IO.Ref α)) u = .ok ref v) ∧
      (∀ {site : WorkerSite action record} {u}, c.ReadsLifetime d site u ↔ site.Enters d (.load c) (ref.get : IO α) u) ∧
      (∀ u, c.readLifetime u = match (ref.get : IO α) u with
        | .ok value v => .ok (decode value) v
        | .error e v => .error e v) ∧
      (∀ {p} (token : NU8BatchOwner.Token p), ∃ value, decode value = ownerLifetime d token ∧
        c.installLifetime d token = (ref.set value : IO Unit)) := by
  refine ⟨_, c.lifetime, none, lifetimeValue, rfl, fun {_ _ _} => Iff.rfl,
    fun {_ _} => Iff.rfl, fun _ => rfl, ?_⟩
  intro p token
  exact ⟨some (lifetimeHooks d.handle token), rfl, rfl⟩

/-- Allocation/read/write and isolation laws for this invocation's fresh cell.
A model licenses only operations entered by this worker. In particular it says
nothing about reads in other executions, or any intermediate writes by them. -/
structure LifetimeModel (d : Deployment) (site : WorkerSite action record) (c : Configuration) (fresh : World) where
  value : World → LifetimeValue
  initialized : value fresh = none
  isolated : ∀ {kind α} {x : IO α} {u}, AwayFromLifetime d site kind x → site.Enters d kind x u →
    value (workerExit (x u)) = value u
  read : ∀ {u}, c.ReadsLifetime d site u → match c.readLifetime u with
    | .ok h v => h = value u ∧ value v = value u
    | .error _ v => value v = value u
  set : ∀ {p} (token : NU8BatchOwner.Token p) {u}, site.Enters d (.install c token) (c.installLifetime d token) u →
    match c.installLifetime d token u with
    | .ok _ v => value v = ownerLifetime d token
    | .error _ v => value v = value u

abbrev WireVisit (w : FailedWireCall d) :=
  NU8BatchWire.Visit d.handle w.token (workerFull d w.config w.route) (workerResidual d w.config w.route)

abbrev WireVisits (w : FailedWireCall d) :=
  NU8BatchWire.Visits d.handle w.token (workerFull d w.config w.route) (workerResidual d w.config w.route)

/-- Only the observation actually reached within this visit is framed. -/
inductive WireVisitOp {d : Deployment} {w : FailedWireCall d} :
    {r : NU8BatchWire.Request w.plan} → {packet : Json} → {u v : World} →
    {result : Except Failure (Batch.Reply w.plan)} → {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    (visit : WireVisit w r packet u v result calls) → IO (Except Failure Unit) → World → Prop where
  | full {r : NU8BatchWire.Request w.plan} {slot : r.group = none}
      {decoded : NU8MixedShieldedWire.decodeEvidence packet = .ok e}
      {ran : workerFull d w.config w.route r.position r.job e u = .ok decision v} :
      WireVisitOp (w := w) (.fullCheck slot decoded ran) (workerFull d w.config w.route r.position r.job e) u
  | residual {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config w.route r.position r.job e u = .ok (.error f) v} :
      WireVisitOp (w := w) (.residualCheck slot decoded cards associated ran)
        (workerResidual d w.config w.route r.position r.job e) u
  | negative {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config w.route r.position r.job e u = .ok (.ok ()) v}
      {negative : (Batch.Residual.mk e.derived proof binding).accepted = false} :
      WireVisitOp (w := w) (.residualNegative slot decoded cards associated ran negative)
        (workerResidual d w.config w.route r.position r.job e) u
  | owner {r : NU8BatchWire.Request w.plan} {call : NU8BatchWire.OwnerCall d.handle w.token}
      {slot : r.group = some call.group} {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e}
      {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated call.group = true}
      {ran : workerResidual d w.config w.route r.position r.job e u = .ok (.ok ()) call.atWorld}
      {accepted : (Batch.Residual.mk e.derived proof binding).accepted = true} :
      WireVisitOp (w := w) (.owner call slot decoded cards associated ran accepted)
        (workerResidual d w.config w.route r.position r.job e) u

inductive WireVisitsOp {d : Deployment} {w : FailedWireCall d} :
    {steps : List (NU8BatchWire.Request w.plan × Json)} → {u v : World} →
    {result : Except Failure (List (Batch.Reply w.plan))} →
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    (visits : WireVisits w steps u v result calls) → IO (Except Failure Unit) → World → Prop where
  | stop {visit : WireVisit w r packet u v (.error e) calls} {rest : List (NU8BatchWire.Request w.plan × Json)} :
      WireVisitOp (w := w) visit x s → WireVisitsOp (w := w) (.stop (rest := rest) visit) x s
  | first {visit : WireVisit w r packet u v (.ok answer) first} {tail : WireVisits w rest v z result more} :
      WireVisitOp (w := w) visit x s → WireVisitsOp (w := w) (.next visit tail) x s
  | later {visit : WireVisit w r packet u v (.ok answer) first} {tail : WireVisits w rest v z result more} :
      WireVisitsOp (w := w) tail x s → WireVisitsOp (w := w) (.next visit tail) x s

abbrev IncrementalVisit (w : FailedWireCall d) :=
  NU8BatchWire.IncrementalVisit d.handle w.token w.limits d.providers.shielded w.log
    (workerFull d w.config w.route) (workerResidual d w.config w.route)

abbrev IncrementalVisits (w : FailedWireCall d) :=
  NU8BatchWire.IncrementalVisits d.handle w.token w.limits d.providers.shielded w.log
    (workerFull d w.config w.route) (workerResidual d w.config w.route)

/-- Non-owner actions entered by an incremental visit. Framing is scoped
to the one packet that was actually sent, and a local check is scoped to
the original request position. Neither can account for an owner charge. -/
inductive IncrementalVisitOp {d : Deployment} {w : FailedWireCall d} {gate : NU8LocalSapling.Gate} :
    {r : NU8BatchWire.Request w.plan} → {used : Nat} → {rows : Array Json} → {u : World} →
    {used' : Nat} → {rows' : Array Json} → {v : World} →
    {result : Except Failure (Batch.Reply w.plan)} → {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    IncrementalVisit w gate r used rows u used' rows' v result calls → {α : Type} → IO α → World → Prop where
  | localCheck {r : NU8BatchWire.Request w.plan} {slot : r.packet = none}
      {ran : gate r.position r.job u = .ok answer v} :
      IncrementalVisitOp (w := w) (.localRow (used := used) (log := rows) slot ran) (gate r.position r.job) u
  | refusedPacket {r : NU8BatchWire.Request w.plan} {slot : r.packet = some q}
      {ran : NU8BatchWire.receiveNative w.limits d.providers.shielded
        w.log q used rows u = .ok (.error f) v} :
      IncrementalVisitOp (w := w) (gate := gate) (.failed slot ran)
        (NU8BatchWire.receiveNative w.limits d.providers.shielded w.log q used rows) u
  | receivedPacket {r : NU8BatchWire.Request w.plan} {slot : r.packet = some q}
      {ran : NU8BatchWire.receiveNative w.limits d.providers.shielded
        w.log q used rows u = .ok (.ok (packet,used',rows')) mid}
      {visit : WireVisit w r packet mid v result calls} :
      IncrementalVisitOp (w := w) (gate := gate) (.nativeRow slot ran visit)
        (NU8BatchWire.receiveNative w.limits d.providers.shielded w.log q used rows) u
  | checkedPacket {r : NU8BatchWire.Request w.plan} {slot : r.packet = some q}
      {ran : NU8BatchWire.receiveNative w.limits d.providers.shielded
        w.log q used rows u = .ok (.ok (packet,used',rows')) mid}
      {visit : WireVisit w r packet mid v result calls} :
      WireVisitOp visit x s → IncrementalVisitOp (w := w) (gate := gate) (.nativeRow slot ran visit) x s

inductive IncrementalVisitsOp {d : Deployment} {w : FailedWireCall d} {gate : NU8LocalSapling.Gate} :
    {rs : List (NU8BatchWire.Request w.plan)} → {used : Nat} → {rows : Array Json} → {u v : World} →
    {result : Except Failure (List (Batch.Reply w.plan))} →
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    IncrementalVisits w gate rs used rows u v result calls → {α : Type} → IO α → World → Prop where
  | stop {visit : IncrementalVisit w gate r used rows u used' rows' v (.error f) calls}
      {rest : List (NU8BatchWire.Request w.plan)} :
      IncrementalVisitOp visit x s → IncrementalVisitsOp (.stop (rs := rest) visit) x s
  | first {visit : IncrementalVisit w gate r used rows u used' rows' v (.ok answer) first}
      {tail : IncrementalVisits w gate rs used' rows' v z result more} :
      IncrementalVisitOp visit x s → IncrementalVisitsOp (.next visit tail) x s
  | later {visit : IncrementalVisit w gate r used rows u used' rows' v (.ok answer) first}
      {tail : IncrementalVisits w gate rs used' rows' v z result more} :
      IncrementalVisitsOp tail x s → IncrementalVisitsOp (.next visit tail) x s

abbrev PassiveReturn (d : Deployment) {x : IO α} {u : World} {result : α} {v : World}
    (_ : x u = .ok result v) : Prop := PassiveAt d x u

abbrev LocalRow (w : FailedWireCall d) (check : NU8Acceptance.ActionCheck) :=
  NU8BatchWire.LocalRowTrace d.handle w.token check (workerActionObserver w.config)
    (w.config.saplingGate d.providers w.plan)

abbrev LocalVisits (w : FailedWireCall d) (check : NU8Acceptance.ActionCheck) :=
  NU8BatchWire.LocalVisits d.handle w.token w.limits d.providers.shielded w.log
    (workerFull d w.config w.route) (workerResidual d w.config w.route)
    (w.config.saplingGate d.providers w.plan) check (workerActionObserver w.config)

inductive LocalOwnerTailFrame (d : Deployment) {p : Parallel.Plan}
    {check : NU8Acceptance.ActionCheck} {observe : NU8LocalAction.Observer} {r : NU8BatchWire.Request p}
    {g : Batch.Group p} :
    {result : Except Failure (NU8BatchOwner.CheckedSpends g)} → {u v : World} →
    {out : Except Failure (Batch.Reply p)} → NU8BatchWire.LocalOwnerTail p check observe r g result u v out → Prop where
  | ownerRefused : PassiveReturn d logged → LocalOwnerTailFrame d (.ownerRefused logged)
  | rejected {owned : NU8BatchOwner.CheckedSpends g} :
      PassiveReturn d checked → LocalOwnerTailFrame d (.rejected (owned := owned) checked)
  | joinRefused : PassiveReturn d checked → PassiveReturn d logged →
      LocalOwnerTailFrame d (.joinRefused checked joined logged)
  | accepted
      {checked : NU8LocalAction.checkResidual check p.owner.session p.mixed observe r.position r.job u =
        .ok (.ok a) mid}
      {joined : NU8BatchWire.localJoined r g a owned = .ok row}
      {logged : NU8LocalAction.accept observe r.position r.job (NU8BatchWire.localDisposition owned) a mid = .ok () v} :
      PassiveReturn d checked → PassiveReturn d logged → LocalOwnerTailFrame d (.accepted checked joined logged)

inductive LocalRowFrame {d : Deployment} {w : FailedWireCall d} {check : NU8Acceptance.ActionCheck}
    {r : NU8BatchWire.Request w.plan} :
    {u v : World} → {out : Except Failure (Batch.Reply w.plan)} →
    {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)} → LocalRow w check r u v out calls → Prop where
  | individual : PassiveReturn d checked → LocalRowFrame (.individual covered slot checked)
  | owned {call : NU8BatchWire.CheckedOwnerCall d.handle w.token}
      {covered : LocalActionCheck.covers r.job = true} {slot : r.group = some call.group}
      {tail : NU8BatchWire.LocalOwnerTail w.plan check (workerActionObserver w.config) r
        call.group call.result call.afterWorld v out} :
      LocalOwnerTailFrame d tail → LocalRowFrame (.owned call covered slot tail)
  | sapling : PassiveReturn d checked → LocalRowFrame (.sapling uncovered selected checked)
  | schedule : LocalRowFrame (.schedule uncovered selected)

/-- Only the non-owner primitives actually reached by the local wire
need a frame. In particular this supplies no law about any charged step. -/
inductive LocalVisitsFrame {d : Deployment} {w : FailedWireCall d} {check : NU8Acceptance.ActionCheck} :
    {reqs : List (NU8BatchWire.Request w.plan)} → {used : Nat} → {rows : Array Json} → {u v : World} →
    {out : Except Failure (List (Batch.Reply w.plan))} → {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)} →
    LocalVisits w check reqs used rows u v out calls → Prop where
  | nil : LocalVisitsFrame (.nil (used := used) (log := rows) (s := u))
  | stopLocal {r : NU8BatchWire.Request w.plan} {slot : r.packet = none}
      {head : LocalRow w check r u v (.error f) calls} :
      LocalRowFrame head → LocalVisitsFrame (.stopLocal (rs := rest) (used := used) (log := rows) slot head)
  | nextLocal {r : NU8BatchWire.Request w.plan} {slot : r.packet = none}
      {head : LocalRow w check r u mid (.ok row) first}
      {tail : LocalVisits w check rest used rows mid v out later} :
      LocalRowFrame head → LocalVisitsFrame tail → LocalVisitsFrame (.nextLocal slot head tail)
  | failed {r : NU8BatchWire.Request w.plan} {slot : r.packet = some packet}
      {received : NU8BatchWire.receiveNative w.limits d.providers.shielded w.log packet used rows u =
        .ok (.error f) v} :
      PassiveReturn d received → LocalVisitsFrame (.failed (rs := rest) slot received)
  | stopNative {r : NU8BatchWire.Request w.plan} {slot : r.packet = some q}
      {received : NU8BatchWire.receiveNative w.limits d.providers.shielded w.log q used rows u =
        .ok (.ok (packet,used',rows')) mid} {head : WireVisit w r packet mid v (.error f) calls} :
      PassiveReturn d received → (∀ {x s}, WireVisitOp head x s → PassiveAt d x s) →
      LocalVisitsFrame (.stopNative (rs := rest) slot received head)
  | nextNative {r : NU8BatchWire.Request w.plan} {slot : r.packet = some q}
      {received : NU8BatchWire.receiveNative w.limits d.providers.shielded w.log q used rows u =
        .ok (.ok (packet,used',rows')) mid} {head : WireVisit w r packet mid z (.ok row) first}
      {tail : LocalVisits w check rest used' rows' z v out later} :
      PassiveReturn d received → (∀ {x s}, WireVisitOp head x s → PassiveAt d x s) →
      LocalVisitsFrame tail → LocalVisitsFrame (.nextNative slot received head tail)

/-- These laws apply to a particular worker entry only. Native/owner IO must
return normally at the listed boundaries; typed worker failures are allowed.
The lifetime model is constructed only after reaching the actual allocation. -/
structure ScopedFailureFrame (d : Deployment) (site : WorkerSite action record) : Prop where
  passive : ∀ {α} {x : IO α} {u}, NonOwnerOp d site x → site.Enters d .passive x u → PassiveAt d x u
  allocate : ∀ {α} (initial : α) {u}, site.Enters d .allocate (IO.mkRef initial : IO (IO.Ref α)) u →
    PassiveAt d (IO.mkRef initial : IO (IO.Ref α)) u
  lifetime : ∀ (c : Configuration) {u v}, c.FreshLifetime d site u v → Nonempty (LifetimeModel d site c v)
  readLifetime : ∀ (c : Configuration) {u}, c.ReadsLifetime d site u →
    (d.lock.state u).Continues (d.lock.state (workerExit (c.readLifetime u)))
  setLifetime : ∀ (c : Configuration) {p} (token : NU8BatchOwner.Token p) {u},
    site.Enters d (.install c token) (c.installLifetime d token) u → PassiveAt d (c.installLifetime d token) u
  beginReturns : ∀ p {u}, site.Enters d (.begin p) (NU8BatchOwner.begin d.handle p) u →
    ∃ token v, NU8BatchOwner.begin d.handle p u = .ok token v
  beginSelectedReturns : ∀ p mode {u},
    site.Enters d (.beginSelected p mode) (NU8BatchOwner.beginSelected d.handle p mode) u →
    ∃ result v, NU8BatchOwner.beginSelected d.handle p mode u = .ok result v
  claimReturns : ∀ {p} (token : NU8BatchOwner.Token p) {u},
    site.Enters d .claim (NU8BatchOwner.claim d.handle token) u →
    ∃ claimed v, NU8BatchOwner.claim d.handle token u = .ok claimed v
  retireReturns : ∀ {p} (token : NU8BatchOwner.Token p) {u},
    site.Enters d .retire (NU8BatchOwner.retire d.handle token) u →
    ∃ v, NU8BatchOwner.retire d.handle token u = .ok () v
  wireReturns : ∀ {p} (token : NU8BatchOwner.Token p) limits log config {u},
    let x := NU8BatchWire.run d.handle token limits d.providers.shielded log (workerFull d config)
      (workerResidual d config) (config.saplingGate d.providers p)
    site.Enters d (.wire token limits log config) x u → ∃ answer v, x u = .ok answer v
  localWireReturns : ∀ {p} (token : NU8BatchOwner.Token p) limits log config check mode {u},
    let route : ActionBatch := some (check,mode)
    let x := workerWire d token limits log config route
    site.Enters d (.wire token limits log config route) x u → ∃ answer v, x u = .ok answer v
  wireExchange : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {requests}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      PassiveAt d (NU8BatchWire.collectNative w.limits d.providers.shielded requests w.log) w.start
  wireCheck : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {requests packets u calls x s}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      NU8BatchWire.collectNative w.limits d.providers.shielded requests w.log w.start =
        .ok (.ok packets) u →
      ∀ {visits : WireVisits w (requests.zip packets) u w.finish w.result calls},
        WireVisitsOp (w := w) visits x s → PassiveAt d x s
  wireIncremental : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {gate}, w.config.saplingGate d.providers w.plan = some gate →
    ∀ {requests calls α} {x : IO α} {s}, NU8BatchWire.requestsFor w.plan w.limits true = .ok requests →
      ∀ {visits : IncrementalVisits w gate requests 0 #[] w.start w.finish w.result calls},
        IncrementalVisitsOp visits x s → PassiveAt d x s
  wireLocal : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {check mode}, w.route = some (check,mode) →
      ∀ {requests calls},
        NU8BatchWire.localRequestsFor w.plan w.limits (w.config.saplingGate d.providers w.plan).isSome = .ok requests →
        ∀ {visits : LocalVisits w check requests 0 #[] w.start w.finish w.result calls}, LocalVisitsFrame visits

abbrev FailureFrame (d : Deployment) (session : Nat) (logs : IO.Ref (Array Json)) (q : Scope) (u : World) :=
  ScopedFailureFrame d (⟨session, logs, q, u⟩ : WorkerSite)

abbrev ActionFailureFrame (d : Deployment) (check : NU8Acceptance.ActionCheck) (session : Nat)
    (logs : IO.Ref (Array Json)) (q : Scope) (u : World) :=
  ScopedFailureFrame d (⟨session, logs, q, u⟩ : WorkerSite (some check))

/-- A trail made of passive operations needs only their individual history
laws. No return equations are required for operations outside this trail. -/
theorem ScopedFailureFrame.ofPassiveOperations
    (law : ∀ op ∈ site.operations d, op.kind = .passive ∧ PassiveAt d op.action op.start) :
    ScopedFailureFrame d site := by
  have tag {kind α} {x : IO α} {u} (seen : site.Enters d kind x u) : kind = .passive := (law _ seen).1
  refine ⟨fun _ seen => (law _ seen).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ allocated; cases tag allocated.1
  · intro _ _ seen; cases tag seen
  · intro _ _ _ _ seen; cases tag seen
  · intro _ _ seen; cases tag seen
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ _ _ _
    dsimp only
    intro seen
    cases tag seen
  · intro _ _ _ _ _ _ _ _
    dsimp only
    intro seen
    cases tag seen
  · intro _ seen; cases tag seen
  · intro _ seen; cases tag seen
  · intro _ seen; cases tag seen
  · intro _ seen; cases tag seen

/-- The verifier learns lifetime contents from initialization and the actual
installation step, never by assuming that a future read contains owner hooks. -/
private inductive Binding (d : Deployment) : LifetimeValue → Prop where
  | empty : Binding d none
  | installed (token : NU8BatchOwner.Token p) : Binding d (ownerLifetime d token)

private inductive Tracking (d : Deployment) (site : WorkerSite action record) : Option Configuration → Type where
  | before : Tracking d site none
  | lifetime : LifetimeModel d site c fresh → Tracking d site (some c)

private def Tracking.Holds (g : Tracking d site life) (u : World) : Prop :=
  match g with
  | .before => True
  | .lifetime m => Binding d (m.value u)

private theorem Tracking.keep (g : Tracking d site life) (op : AwayFromLifetime d site kind x)
    (entered : site.Enters d kind x u) (h : g.Holds u) : g.Holds (exit (x u)) := by
  cases g with
  | before => trivial
  | lifetime m =>
    change Binding d (m.value (exit (x u)))
    rw [m.isolated op entered]
    exact h

/-- Audit the actual worker while extending its concrete wire timeline. -/
private structure Audit (g : Tracking d site life) (u v : World) where
  calls : List (FailedWireCall d)
  timeline : WireTimeline d site u calls v
  held : g.Holds v

private def Audit.passive {g : Tracking d site life} (h : (d.lock.state u).Continues (d.lock.state v))
    (safe : g.Holds v) : Audit g u v := ⟨[], .passive h, safe⟩

private def Audit.append {g : Tracking d site life} (a : Audit g u v) (b : Audit g v w) : Audit g u w :=
  ⟨a.calls ++ b.calls, a.timeline.append b.timeline, b.held⟩

private def Audit.wire {g : Tracking d site life} (frame : ScopedFailureFrame d site)
    (token : NU8BatchOwner.Token p) limits log config route
    (entered : site.Enters d (.wire token limits log config route) (workerWire d token limits log config route) u)
    (h : g.Holds u) :
    Audit g u (exit (workerWire d token limits log config route u)) := by
  have kept := g.keep (.wire token limits log config route) entered h
  have total : ∃ answer v, workerWire d token limits log config route u = .ok answer v := by
    rcases route with _ | ⟨check,mode⟩
    · exact frame.wireReturns token limits log config entered
    · exact frame.localWireReturns token limits log config check mode entered
  cases ran : workerWire d token limits log config route u with
  | error =>
    exfalso
    obtain ⟨_,_,total⟩ := total
    rw [ran] at total
    cases total
  | ok result v =>
    let call : FailedWireCall d := ⟨p,token,limits,log,config,route,u,v,result,ran⟩
    exact ⟨[call], .wire call entered (.passive .same) .same, by
      simpa only [ran, exit, workerExit] using kept⟩

private def Audit.install (frame : ScopedFailureFrame d site) (m : LifetimeModel d site c fresh)
    (token : NU8BatchOwner.Token p) (entered : site.Enters d (.install c token) (c.installLifetime d token) u)
    (h : (Tracking.lifetime m).Holds u) :
    Audit (.lifetime m) u (exit (c.installLifetime d token u)) := by
  refine .passive (frame.setLifetime c token entered) ?_
  have set := m.set token entered
  cases eq : c.installLifetime d token u <;> simp only [eq, exit, workerExit, Tracking.Holds] at set ⊢
  · exact set ▸ Binding.installed token
  · exact set ▸ h

private def Audit.load (frame : ScopedFailureFrame d site) (m : LifetimeModel d site c fresh)
    (entered : c.ReadsLifetime d site u) (h : (Tracking.lifetime m).Holds u) :
    Audit (.lifetime m) u (exit ((c.lifetime.get : IO _) u)) := by
  have passive := frame.readLifetime c entered
  have read := m.read entered
  refine .passive ?_ ?_ <;> cases eq : (c.lifetime.get : IO _) u <;>
    simp only [Configuration.readLifetime, eq, exit, workerExit, Tracking.Holds] at passive read ⊢
  · exact passive
  · exact passive
  · rw [read.2]; exact h
  · rw [read]; exact h

private theorem loaded_binding (m : LifetimeModel d site c fresh)
    (entered : c.ReadsLifetime d site u) (loaded : (c.lifetime.get : IO _) u = .ok (some hooks) v)
    (h : (Tracking.lifetime m).Holds u) :
    ∃ (p : Parallel.Plan) (token : NU8BatchOwner.Token p), hooks = lifetimeHooks d.handle token := by
  have read := m.read entered
  simp only [Configuration.readLifetime, loaded, lifetimeValue, Option.map_some] at read
  have binding : Binding d (some (hooks.claim, hooks.retire)) := by rw [read.1]; exact h
  generalize eq : some (hooks.claim, hooks.retire) = value at binding
  cases binding with
  | empty => cases eq
  | installed token =>
    have same := Option.some.inj eq
    refine ⟨_,token,?_⟩
    cases hooks
    cases same
    rfl

private def Audit.claim {g : Tracking d site life} (frame : ScopedFailureFrame d site)
    (token : NU8BatchOwner.Token plan) (entered : site.Enters d .claim (NU8BatchOwner.claim d.handle token) u)
    (h : g.Holds u) : Audit g u (exit (NU8BatchOwner.claim d.handle token u)) := by
  refine .passive ?_ (g.keep (.claim token) entered h)
  obtain ⟨_,_,ran⟩ := frame.claimReturns token entered
  simpa only [ran, exit, workerExit] using d.lock.claim_history ran

private def Audit.retire {g : Tracking d site life} (frame : ScopedFailureFrame d site)
    (token : NU8BatchOwner.Token plan) (entered : site.Enters d .retire (NU8BatchOwner.retire d.handle token) u)
    (h : g.Holds u) : Audit g u (exit (NU8BatchOwner.retire d.handle token u)) := by
  refine .passive ?_ (g.keep (.retire token) entered h)
  obtain ⟨_,ran⟩ := frame.retireReturns token entered
  simpa only [ran, exit, workerExit] using d.lock.retire_history ran

private abbrev Covered (d : Deployment) (site : WorkerSite action record) (ops : List WorkerOperation) :=
  ∀ ⦃op⦄, op ∈ ops → op ∈ site.operations d

private theorem Covered.head (h : Covered d site (op :: rest)) : op ∈ site.operations d :=
  h (.head _)

private theorem Covered.tail (h : Covered d site (op :: rest)) : Covered d site rest :=
  fun _ seen => h (.tail _ seen)

private theorem Covered.left {xs ys : List WorkerOperation} (h : Covered d site (xs ++ ys)) : Covered d site xs :=
  fun _ seen => h (List.mem_append_left _ seen)

private theorem Covered.right {xs ys : List WorkerOperation} (h : Covered d site (xs ++ ys)) : Covered d site ys :=
  fun _ seen => h (List.mem_append_right _ seen)

set_option linter.auxLemma false in
private theorem finally_exit (x : IO α) (cleanup : IO β) (u : World) :
    exit (tryFinally x cleanup u) = exit (cleanup (exit (x u))) := by
  change exit (EST.bind _ _ u) = _
  simp only [MonadFinally.tryFinally', instMonadFinallyEIO._aux_1, EST.bind]
  cases x u <;> simp only [exit, workerExit]
  all_goals
    rename_i value w
    cases cleanup w <;> rfl

set_option maxHeartbeats 600000 in
private noncomputable def Program.audit (frame : ScopedFailureFrame d site)
    {x : IO α} (program : Program d site life x) :
    (g : Tracking d site life) → (u : World) →
    Covered d site (program.operations u) → g.Holds u → Audit g u (exit (x u)) :=
  match program with
  | .pure _ => fun _ _ _ h => .passive .same h
  | .branch cond yes no => fun g u covered h => by
    by_cases chosen : cond = true
    · simp only [Program.operations,chosen,↓reduceIte] at covered ⊢
      exact yes.audit frame g u covered h
    · simp only [Program.operations,chosen] at covered ⊢
      exact no.audit frame g u covered h
  | .bind (x := first) (f := next) head tail => fun g u covered h => by
    have ranHead := head.audit frame g u (by
      simp only [Program.operations] at covered
      exact covered.left) h
    change Audit g u (exit (EST.bind first next u))
    cases eq : first u with
    | error e v =>
      simpa only [EST.bind, eq, exit, workerExit] using ranHead
    | ok a v =>
      simp only [eq, exit, workerExit] at ranHead
      simp only [Program.operations, eq] at covered
      simpa only [EST.bind, eq] using ranHead.append ((tail a).audit frame g v covered.right ranHead.held)
  | .skip tail => fun g u covered h => tail.audit frame g u covered h
  | .catchIO (x := action) (f := catchNext) body handler => fun g u covered h => by
    have first := body.audit frame g u (by
      simp only [Program.operations] at covered
      exact covered.left) h
    change Audit g u (exit (EST.tryCatch action catchNext u))
    cases eq : action u with
    | ok a v =>
      simpa only [EST.tryCatch, eq, exit, workerExit] using first
    | error e v =>
      simp only [eq, exit, workerExit] at first
      simp only [Program.operations, eq] at covered
      simpa only [EST.tryCatch, eq] using first.append ((handler e).audit frame g v covered.right first.held)
  | .finallyIO (x := body) first last => fun g u covered h => by
    simp only [Program.operations] at covered
    rw [finally_exit]
    let head := first.audit frame g u covered.left h
    exact head.append (last.audit frame g (exit (body u)) covered.right head.held)
  | .passive op => fun g _ covered h =>
    .passive (frame.passive op covered.head) (g.keep (.other op) covered.head h)
  | .begin p => fun g _ covered h => by
    refine .passive ?_ (g.keep (.begin p) covered.head h)
    obtain ⟨_,_,ran⟩ := frame.beginReturns p covered.head
    simpa only [ran, exit, workerExit] using d.lock.begin_history ran
  | .beginSelected p mode => fun g _ covered h => by
    refine .passive ?_ (g.keep (.beginSelected p mode) covered.head h)
    obtain ⟨_,_,ran⟩ := frame.beginSelectedReturns p mode covered.head
    simpa only [ran, exit, workerExit] using d.lock.beginSelected_history ran
  | .wire token limits log config route => fun _ _ covered h => .wire frame token limits log config route covered.head h
  | .allocate (f := next) config cell tail => fun g u covered h => by
    simp only [Program.operations] at covered
    have entered : site.Enters d .allocate makeLifetime u := covered.head
    have legal := frame.allocate none entered
    change Audit g u (exit (EST.bind makeLifetime next u))
    cases eq : makeLifetime u with
    | error e v =>
      simp only [PassiveAt, eq, EST.bind, exit, workerExit] at legal ⊢
      exact .passive legal (by cases g; trivial)
    | ok ref v =>
      have fresh : (config ref).FreshLifetime d site u v := ⟨entered, by rw [cell]; exact eq⟩
      let m := Classical.choice (frame.lifetime (config ref) fresh)
      have initial : (Tracking.lifetime m).Holds v := by
        change Binding d (m.value v)
        rw [m.initialized]
        exact .empty
      simp only [eq] at covered
      have later := (tail ref).audit frame (.lifetime m) v covered.tail initial
      simp only [PassiveAt, eq, workerExit] at legal
      simp only [EST.bind, eq]
      exact ⟨later.calls, by
        simpa only [List.nil_append] using (.passive legal : WireTimeline d site u [] v).append later.timeline,
        by cases g; trivial⟩
  | .install _ token => fun g _ covered h => by
    cases g with
    | lifetime m => exact .install frame m token covered.head h
  | .claim c empty claimed => fun g u covered h => by
    cases g with
    | lifetime m =>
      simp only [Program.operations] at covered
      have entered : c.ReadsLifetime d site u := covered.head
      have loaded := Audit.load frame m entered h
      cases eq : (c.lifetime.get : IO _) u with
      | error e v =>
        simpa only [withHooks, io_bind_at, eq, exit, workerExit] using loaded
      | ok val v =>
        simp only [eq, exit, workerExit] at loaded
        cases val with
        | none =>
          simp only [eq] at covered
          simpa only [withHooks, io_bind_at, eq] using
            loaded.append (empty.audit frame (.lifetime m) v covered.tail loaded.held)
        | some hooks =>
          let witness := loaded_binding m entered eq h
          let token := witness.choose_spec.choose
          have same : hooks = lifetimeHooks d.handle token := witness.choose_spec.choose_spec
          simp only [eq] at covered
          have reaches : site.Enters d .claim hooks.claim v := covered.tail.head
          have owner : site.Enters d .claim (NU8BatchOwner.claim d.handle token) v := by
            simpa only [same, lifetimeHooks] using reaches
          have tried : Audit (.lifetime m) v (exit (hooks.claim v)) := by
            simpa only [same, lifetimeHooks] using Audit.claim frame token owner loaded.held
          cases ran : hooks.claim v with
          | error e w =>
            simpa only [withHooks, io_bind_at, eq, ran, exit, workerExit] using loaded.append tried
          | ok b w =>
            simp only [ran, exit, workerExit] at tried
            simp only [ran] at covered
            have rest := (claimed b).audit frame (.lifetime m) w covered.tail.tail tried.held
            simpa only [withHooks, io_bind_at, eq, ran] using (loaded.append tried).append rest
  | .retire c => fun g u covered h => by
    cases g with
    | lifetime m =>
      simp only [Program.operations] at covered
      have entered : c.ReadsLifetime d site u := covered.head
      have loaded := Audit.load frame m entered h
      cases eq : (c.lifetime.get : IO _) u with
      | error e v =>
        simpa only [withHooks, io_bind_at, eq, exit, workerExit] using loaded
      | ok val v =>
        simp only [eq, exit, workerExit] at loaded
        cases val with
        | none =>
          simp only [withHooks, io_bind_at, eq]
          exact loaded
        | some hooks =>
          let witness := loaded_binding m entered eq h
          let token := witness.choose_spec.choose
          have same : hooks = lifetimeHooks d.handle token := witness.choose_spec.choose_spec
          simp only [eq] at covered
          have reaches : site.Enters d .retire hooks.retire v := covered.tail.head
          have owner : site.Enters d .retire (NU8BatchOwner.retire d.handle token) v := by
            simpa only [same, lifetimeHooks] using reaches
          have tried : Audit (.lifetime m) v (exit (hooks.retire v)) := by
            simpa only [same, lifetimeHooks] using Audit.retire frame token owner loaded.held
          simpa only [withHooks, io_bind_at, eq] using loaded.append tried
termination_by structural program

private noncomputable def auditWorker (frame : ScopedFailureFrame d site) :
    Audit (Tracking.before (d := d) (site := site)) site.start
      (exit (selectedIO action d site.session site.logs site.scope record site.start)) :=
  Program.selected.audit frame .before site.start (fun _ h => h) trivial

/-- Proof-only projection from the actual worker's IO equations. The
combinators record each reached wire call before following the continuation;
later failure or retirement does not remove it. -/
noncomputable def reachedWorkerWire (frame : FailureFrame d session logs q u) : List (FailedWireCall d) :=
  (auditWorker frame).calls

theorem worker_wire_timeline (frame : FailureFrame d session logs q u)
    {result : Except Failure (Ready q)}
    (ran : selectedAttempt d.providers session logs q u = .ok result v) :
    WireTimeline d (⟨session, logs, q, u⟩ : WorkerSite) u (reachedWorkerWire frame) v := by
  have returned := selected_io (site := (⟨session, logs, q, u⟩ : WorkerSite)) (d := d) ▸ ran
  simpa only [reachedWorkerWire, returned, exit, workerExit] using (auditWorker frame).timeline

noncomputable def reachedActionWorkerWire (frame : ActionFailureFrame d check session logs q u) :
    List (FailedWireCall d) := (auditWorker frame).calls

/-- All typed returns of the actual full-local worker, including rejection
before claim or after earlier checked owner calls. -/
theorem action_worker_wire_timeline (frame : ActionFailureFrame d check session logs q u)
    {result : Except Failure (Ready q)}
    (ran : NU8LocalAction.selectedActionAttempt d.providers check session logs q u = .ok result v) :
    WireTimeline d (⟨session, logs, q, u⟩ : WorkerSite (some check)) u (reachedActionWorkerWire frame) v := by
  have returned := selected_action_io (site := (⟨session, logs, q, u⟩ : WorkerSite (some check))) (d := d) ▸ ran
  simpa only [reachedActionWorkerWire, returned, exit, workerExit] using (auditWorker frame).timeline

/-- Unlike a replay of the reports, this trail includes the owner calls
entered before an observation sink ran, including calls on a failed visit. -/
noncomputable def reachedRecordedWorkerWire {site : WorkerSite action (some emit)}
    (frame : ScopedFailureFrame d site) : List (FailedWireCall d) :=
  (auditWorker frame).calls

theorem recorded_worker_wire_timeline {site : WorkerSite action (some emit)}
    (frame : ScopedFailureFrame d site) :
    WireTimeline d site site.start (reachedRecordedWorkerWire frame)
      (workerExit (recordedAttempt d.providers site.session site.logs emit action site.scope site.start)) := by
  rw [recordedAttempt, selected_record_io (site := site) (d := d)]
  exact (auditWorker frame).timeline

open NU8BatchOwner (Charge ReachedCharges)

private theorem PassiveAt.at_return {d : Deployment} {x : IO α} (frame : PassiveAt d x u)
    (ran : x u = .ok result v) : (d.lock.state u).Continues (d.lock.state v) := by
  simpa only [PassiveAt, ran, workerExit] using frame

/-- Both owner entry points execute the same charging model. -/
inductive OwnerCallCharges (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    NU8BatchWire.ReachedOwnerCall h live → List Charge → Prop where
  | native {c : NU8BatchWire.OwnerCall h live} (reached : ReachedCharges h live c.group c.atWorld xs) :
      OwnerCallCharges h live (.inl c) xs
  | checked {c : NU8BatchWire.CheckedOwnerCall h live} (reached : ReachedCharges h live c.group c.atWorld xs) :
      OwnerCallCharges h live (.inr c) xs

/-- Concatenation of the exact debit trace of each reached owner call, in
wire order, including calls whose returned answers will not be used. -/
inductive OwnerCharges (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    List (NU8BatchWire.ReachedOwnerCall h live) → List Charge → Prop where
  | nil : OwnerCharges h live [] []
  | cons (one : OwnerCallCharges h live c xs)
      (later : OwnerCharges h live calls ys) : OwnerCharges h live (c :: calls) (xs ++ ys)

private theorem OwnerCharges.append {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token plan}
    {a b : List (NU8BatchWire.ReachedOwnerCall h live)} {xs ys : List Charge}
    (one : OwnerCharges h live a xs) (more : OwnerCharges h live b ys) :
    OwnerCharges h live (a ++ b) (xs ++ ys) := by
  induction one with
  | nil => exact more
  | cons reached _ ih => simpa only [List.cons_append, List.append_assoc] using OwnerCharges.cons reached ih

/-- A reached checked call's reservations form a contiguous slice of the
wire's own chronological debits, although other concurrent work may be
interleaved on the lifetime ledger. -/
theorem OwnerCharges.checked_slice {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token plan}
    {calls : List (NU8BatchWire.ReachedOwnerCall h live)} {cs : List Charge}
    {call : NU8BatchWire.CheckedOwnerCall h live}
    (charged : OwnerCharges h live calls cs) (seen : .inr call ∈ calls) :
    ∃ before own after, cs = before ++ own ++ after ∧ ReachedCharges h live call.group call.atWorld own := by
  induction charged with
  | nil => simp at seen
  | @cons _ xs _ _ first later ih =>
    rcases List.mem_cons.mp seen with rfl | tail
    · cases first with
      | checked reached => exact ⟨[],_,_,rfl,reached⟩
    · obtain ⟨before,own,after,rfl,reached⟩ := ih tail
      exact ⟨xs ++ before,own,after,by simp only [List.append_assoc],reached⟩

private theorem visit_charges {d : Deployment} {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)} (visit : WireVisit w r packet u v result calls)
    (framed : ∀ {x s}, WireVisitOp (w := w) visit x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token (calls.map Sum.inl) cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  cases visit with
  | fullDecode | residualDecode | residualCards | residualForeign =>
    exact ⟨[], .nil, .empty .same⟩
  | fullCheck slot decoded asked =>
    exact ⟨[], .nil, .empty ((framed (.full (slot := slot) (decoded := decoded) (ran := asked))).at_return asked)⟩
  | residualCheck slot decoded cards associated asked =>
    exact ⟨[], .nil, .empty ((framed (.residual (slot := slot) (decoded := decoded) (cards := cards)
      (associated := associated) (ran := asked))).at_return asked)⟩
  | residualNegative slot decoded cards associated asked negative =>
    exact ⟨[], .nil, .empty ((framed (.negative (slot := slot) (decoded := decoded) (cards := cards)
      (associated := associated) (ran := asked) (negative := negative))).at_return asked)⟩
  | owner called slot decoded cards associated asked accepted =>
    obtain ⟨cs, reached, charges, _⟩ := d.lock.run_charges called.returned
    exact ⟨cs, by simpa only [List.map_cons,List.map_nil,List.append_nil] using OwnerCharges.cons (.native reached) .nil,
      charges.frame ((framed (.owner (call := called) (slot := slot) (decoded := decoded)
        (cards := cards) (associated := associated) (ran := asked) (accepted := accepted))).at_return asked) .same⟩

private theorem visits_charges {d : Deployment} {w : FailedWireCall d}
    {steps : List (NU8BatchWire.Request w.plan × Json)}
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (List (Batch.Reply w.plan))}
    (visits : WireVisits w steps u v result calls)
    (framed : ∀ {x s}, WireVisitsOp (w := w) visits x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token (calls.map Sum.inl) cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[], .nil, .empty .same⟩
  | stop ended => exact visit_charges ended (fun reached => framed (.stop reached))
  | next step more ih =>
    obtain ⟨xs, first, before⟩ := visit_charges step (fun reached => framed (.first (tail := more) reached))
    obtain ⟨ys, rest, after⟩ := ih (fun reached => framed (.later (visit := step) reached))
    exact ⟨xs ++ ys, by simpa only [List.map_append] using first.append rest, before.append after⟩

private theorem incrementalVisit_charges {d : Deployment} {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)}
    (visit : IncrementalVisit w gate r used rows u used' rows' v result calls)
    (framed : ∀ {α} {x : IO α} {s}, IncrementalVisitOp visit x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token (calls.map Sum.inl) cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  cases visit with
  | localRow slot ran =>
    exact ⟨[],.nil,.empty ((framed (.localCheck (slot := slot) (ran := ran))).at_return ran)⟩
  | failed slot ran =>
    exact ⟨[],.nil,.empty ((framed (.refusedPacket (slot := slot) (ran := ran))).at_return ran)⟩
  | nativeRow slot read step =>
    obtain ⟨cs,actual,charged⟩ := visit_charges step
      (fun checked => framed (.checkedPacket (slot := slot) (ran := read) checked))
    exact ⟨cs,actual,charged.frame
      ((framed (.receivedPacket (slot := slot) (ran := read) (visit := step))).at_return read) .same⟩

private theorem incrementalVisits_charges {d : Deployment} {w : FailedWireCall d}
    {rs : List (NU8BatchWire.Request w.plan)} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (List (Batch.Reply w.plan))}
    (visits : IncrementalVisits w gate rs used rows u v result calls)
    (framed : ∀ {α} {x : IO α} {s}, IncrementalVisitsOp visits x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token (calls.map Sum.inl) cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[],.nil,.empty .same⟩
  | stop ended => exact incrementalVisit_charges ended (fun reached => framed (.stop reached))
  | next step more ih =>
    obtain ⟨xs, first, before⟩ := incrementalVisit_charges step
      (fun reached => framed (.first (tail := more) reached))
    obtain ⟨ys, rest, after⟩ := ih (fun reached => framed (.later (visit := step) reached))
    exact ⟨xs ++ ys, by simpa only [List.map_append] using first.append rest, before.append after⟩

private theorem LocalOwnerTailFrame.history {d : Deployment}
    {tail : NU8BatchWire.LocalOwnerTail p check observe r g result u v out}
    (framed : LocalOwnerTailFrame d tail) : (d.lock.state u).Continues (d.lock.state v) := by
  cases framed with
  | ownerRefused passive | rejected passive => exact passive.at_return (by assumption)
  | joinRefused checked logged | accepted checked logged =>
    exact (checked.at_return (by assumption)).trans (logged.at_return (by assumption))

/-- A reached positive SpendAuth certificate does not prevent an independent
later check from refusing. The checked call still contributes its original
debits and its positive observations stay embedded in the closed experiment. -/
theorem Closed.positive_then_local_refusal {d : Deployment} {owner : OwnedSession cap} {path : owner.Coordinates}
    (closed : Closed d path) {token : NU8BatchOwner.Token p} {g : Batch.Group p} {cert : Positive g}
    (ran : NU8BatchOwner.runChecked d.handle token g s = .ok (.ok (.inr cert)) u)
    {failure : Failure} {tail : NU8BatchWire.LocalOwnerTail p check observe r g (.ok (.inr cert)) u v (.error failure)}
    (framed : LocalOwnerTailFrame d tail)
    (later : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, ReachedCharges d.handle token g s cs ∧ (d.lock.state s).Charges (d.lock.state v) cs ∧
      (∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request) ∧
      ∀ e ∈ cert.entries, e.row.sequence < d.handle.cap ∧ e.observation ∈ path.observations := by
  obtain ⟨cs,reached,debit,positive⟩ := d.lock.runChecked_charges ran
  have continued := framed.history
  have paid := debit.frame .same continued
  refine ⟨cs,reached,paid,fun c mem => closed.charged later (paid.issued c mem).2,?_⟩
  intro e mem
  have seen : e.observation ∈ cert.observations := by
    rw [← cert.entriesExact]
    exact List.mem_map_of_mem mem
  exact closed.embedded ⟨(continued.trans later).hasEntry (positive cert rfl e mem),
    cert.matching _ seen,cert.positive _ seen⟩

/-- The actual checked call contributes its exact reservations before the
later proof/Binding result is used. Even `LocalOwnerTail.rejected` has the
same owner debit, including after a conditional-positive return. -/
theorem LocalRowFrame.charges {d : Deployment} {w : FailedWireCall d}
    {check : NU8Acceptance.ActionCheck} {r : NU8BatchWire.Request w.plan} {u v : World}
    {out : Except Failure (Batch.Reply w.plan)} {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)}
    {visit : LocalRow w check r u v out calls} (framed : LocalRowFrame visit) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  cases framed with
  | individual passive | sapling passive => exact ⟨[],.nil,.empty (passive.at_return (by assumption))⟩
  | schedule => exact ⟨[],.nil,.empty .same⟩
  | owned after =>
    obtain ⟨cs,reached,charged,_⟩ := d.lock.runChecked_charges (NU8BatchWire.CheckedOwnerCall.returned _)
    exact ⟨cs,by simpa only [List.append_nil] using OwnerCharges.cons (.checked reached) .nil,
      charged.frame .same after.history⟩

private theorem LocalVisitsFrame.charges {d : Deployment} {w : FailedWireCall d}
    {check : NU8Acceptance.ActionCheck} {reqs : List (NU8BatchWire.Request w.plan)}
    {used : Nat} {rows : Array Json} {u v : World} {out : Except Failure (List (Batch.Reply w.plan))}
    {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)}
    {visits : LocalVisits w check reqs used rows u v out calls} (framed : LocalVisitsFrame visits) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction framed with
  | nil => exact ⟨[],.nil,.empty .same⟩
  | stopLocal frame => exact frame.charges
  | nextLocal frame _ ih =>
    obtain ⟨xs, first, before⟩ := frame.charges
    obtain ⟨ys, rest, after⟩ := ih
    exact ⟨xs ++ ys, first.append rest, before.append after⟩
  | failed passive => exact ⟨[],.nil,.empty (passive.at_return (by assumption))⟩
  | stopNative passive framed =>
    obtain ⟨cs, actual, charged⟩ := visit_charges _ framed
    exact ⟨cs, actual, charged.frame (passive.at_return (by assumption)) .same⟩
  | nextNative passive framed _ ih =>
    obtain ⟨xs, first, before⟩ := visit_charges _ framed
    obtain ⟨ys, rest, after⟩ := ih
    exact ⟨xs ++ ys, first.append rest, (before.frame (passive.at_return (by assumption)) .same).append after⟩

/-- Connect either exact wire return to all its reached owner calls, not
merely the entries appearing in a successful wire reply. -/
inductive FailedWireCall.Charges {d : Deployment} (w : FailedWireCall d) : List Charge → Prop where
  | native (selected : w.route = none)
      (wire : NU8BatchWire.RunTrace d.handle w.token w.limits d.providers.shielded w.log
        (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
        w.start w.finish w.result calls)
      (charged : OwnerCharges d.handle w.token (calls.map Sum.inl) cs) : Charges w cs
  | localAction (selected : w.route = some (check,mode))
      (wire : NU8BatchWire.LocalRunTrace d.handle w.token w.limits d.providers.shielded w.log
        (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
        check (workerActionObserver w.config) w.start w.finish w.result calls)
      (charged : OwnerCharges d.handle w.token calls cs) : Charges w cs

private theorem FailedWireCall.native_charges {d : Deployment} (frame : ScopedFailureFrame d site)
    (w : FailedWireCall d) (selected : w.route = none) (entered : site.Enters d w.operationKind w.action w.start) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  have ran : NU8BatchWire.run d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
      w.start = .ok w.result w.finish := by
    simpa only [workerWire,selected] using w.returned
  obtain ⟨calls, wire⟩ := NU8BatchWire.wire_returned ran
  suffices ∃ cs, OwnerCharges d.handle w.token (calls.map Sum.inl) cs ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs by
    obtain ⟨cs, actual, holds⟩ := this
    exact ⟨cs, .native selected wire actual, holds⟩
  have exchange {requests} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests) :=
    frame.wireExchange w entered built
  have check {requests packets mid calls x s} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests)
      (received : NU8BatchWire.collectNative w.limits d.providers.shielded requests w.log
        w.start = .ok (.ok packets) mid)
      {visits : WireVisits w (requests.zip packets) mid w.finish w.result calls} (used : WireVisitsOp visits x s) :=
    frame.wireCheck w entered built received used
  have incremental {gate} (selected : w.config.saplingGate d.providers w.plan = some gate)
      {requests calls α} {x : IO α} {s} (built : NU8BatchWire.requestsFor w.plan w.limits true = .ok requests)
      {visits : IncrementalVisits w gate requests 0 #[] w.start w.finish w.result calls}
      (used : IncrementalVisitsOp visits x s) := frame.wireIncremental w entered selected built used
  generalize hg : w.config.saplingGate d.providers w.plan = gate at wire incremental
  generalize he : w.start = u, hv : w.finish = v, hr : w.result = result at wire exchange check incremental ⊢
  cases wire with
  | requests => exact ⟨[],.nil,.empty .same⟩
  | exchange built exchanged =>
    exact ⟨[],.nil,.empty ((exchange built).at_return exchanged)⟩
  | rows built exchanged visits =>
    obtain ⟨cs, actual, paid⟩ := visits_charges visits (check built exchanged)
    exact ⟨cs,actual,paid.frame ((exchange built).at_return exchanged) .same⟩
  | admission => exact ⟨[],.nil,.empty .same⟩
  | incremental built _ visits =>
    exact incrementalVisits_charges visits (fun used => incremental rfl built used)

/-- It is possible to account for a supplied exact reached local trace,
rather than discarding an already-known failed slot and rediscovering it. -/
theorem FailedWireCall.local_trace_charges {d : Deployment} (frame : ScopedFailureFrame d site)
    (w : FailedWireCall d) (selected : w.route = some (check,mode))
    (entered : site.Enters d w.operationKind w.action w.start)
    {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)}
    (wire : NU8BatchWire.LocalRunTrace d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
      check (workerActionObserver w.config) w.start w.finish w.result calls) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  have reached {requests calls}
      (built : NU8BatchWire.localRequestsFor w.plan w.limits (w.config.saplingGate d.providers w.plan).isSome =
        .ok requests) {visits : LocalVisits w check requests 0 #[] w.start w.finish w.result calls} :
      LocalVisitsFrame visits := frame.wireLocal w entered selected built
  generalize he : w.start = u, hv : w.finish = v, hr : w.result = result at wire reached ⊢
  cases wire with
  | requests | admission => exact ⟨[],.nil,.empty .same⟩
  | visited built _ visits => exact (reached built (visits := visits)).charges

private theorem FailedWireCall.local_charges {d : Deployment} (frame : ScopedFailureFrame d site)
    (w : FailedWireCall d) (selected : w.route = some (check,mode))
    (entered : site.Enters d w.operationKind w.action w.start) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  have ran : NU8BatchWire.runLocalAction d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
      check (workerActionObserver w.config) w.start = .ok w.result w.finish := by
    simpa only [workerWire,selected] using w.returned
  obtain ⟨calls,wire⟩ := NU8BatchWire.local_wire_returned ran
  obtain ⟨cs,actual,holds⟩ := w.local_trace_charges frame selected entered wire
  exact ⟨cs,.localAction selected wire actual,holds⟩

theorem FailedWireCall.charges {d : Deployment} (frame : ScopedFailureFrame d site) (w : FailedWireCall d)
    (entered : site.Enters d w.operationKind w.action w.start) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  rcases selected : w.route with _ | ⟨check,mode⟩
  · exact w.native_charges frame selected entered
  · exact w.local_charges frame selected entered

/-- One command trace is the concatenation of the exact wire-call traces
along the observed worker timeline. -/
inductive CommandCharges (d : Deployment) : List (FailedWireCall d) → List Charge → Prop where
  | nil : CommandCharges d [] []
  | wire : CommandCharges d prior xs → c.Charges ys → CommandCharges d (prior ++ [c]) (xs ++ ys)

theorem WireTimeline.charges {d : Deployment} (frame : ScopedFailureFrame d site) {calls : List (FailedWireCall d)}
    (timeline : WireTimeline d site u calls v) :
    ∃ cs, CommandCharges d calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction timeline with
  | passive frame => exact ⟨[], .nil, .empty frame⟩
  | wire c entered _ after ih =>
    obtain ⟨xs, traces, before⟩ := ih
    obtain ⟨ys, trace, paid⟩ := c.charges frame entered
    exact ⟨xs ++ ys, .wire traces trace, before.append (paid.frame .same after)⟩

/-- A failed real selected worker contributes every reservation it issued to
the experiment, at its original index. This includes successful early
chunks/groups and the charged chunk of a late refusal or cancellation.
Neither a positive certificate nor an assumption about the retained
charges of the failed command is needed. -/
theorem Closed.worker_failure_charges {d : Deployment} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) {logs : IO.Ref (Array Json)} {q : Scope}
    (frame : FailureFrame d workerSession logs q u) {failure : Failure}
    (ran : selectedAttempt d.providers workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs, trace, paid⟩ := (worker_wire_timeline frame ran).charges frame
  exact ⟨cs,trace,paid,fun c mem => closed.charged rest (paid.issued c mem).2⟩

/-- A failed full-local worker embeds every actually reached reservation
in the closed owner session, including positive SpendAuth work whose local
proof or Binding check later rejects. -/
theorem Closed.worker_action_failure_charges {d : Deployment} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) {logs : IO.Ref (Array Json)} {q : Scope}
    (frame : ActionFailureFrame d check workerSession logs q u) {failure : Failure}
    (ran : NU8LocalAction.selectedActionAttempt d.providers check workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedActionWorkerWire frame) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs,trace,paid⟩ := (action_worker_wire_timeline frame ran).charges frame
  exact ⟨cs,trace,paid,fun c mem => closed.charged rest (paid.issued c mem).2⟩

/-- Each debit of the recorded visit stays embedded even if the worker
or its report sink fails. The final owner state is independent of whether
that visit's diagnostics were delivered. -/
theorem Closed.recorded_worker_charges {d : Deployment} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) {site : WorkerSite action (some emit)}
    (frame : ScopedFailureFrame d site)
    (rest : (d.lock.state (workerExit (recordedAttempt d.providers site.session site.logs emit
      action site.scope site.start))).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedRecordedWorkerWire frame) cs ∧
      (d.lock.state site.start).Charges
        (d.lock.state (workerExit (recordedAttempt d.providers site.session site.logs emit
          action site.scope site.start))) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs,trace,paid⟩ := (recorded_worker_wire_timeline frame).charges frame
  exact ⟨cs,trace,paid,fun c mem => closed.charged rest (paid.issued c mem).2⟩

end Zcash.Runtime.NU8BatchPublication
