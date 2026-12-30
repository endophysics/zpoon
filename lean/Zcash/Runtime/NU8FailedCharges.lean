module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Runtime.NU8WorkerLedger
public import Zcash.Runtime.NU8BatchWireTrace

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch ShieldedState

abbrev WorkerOutput (α : Type) := EST.Out IO.Error IO.RealWorld α

@[expose] def workerExit (result : WorkerOutput α) : World := match result with
  | .ok _ w | .error _ w => w

private abbrev exit {α : Type} := @workerExit α

/-- The selected attempt, including its initial IO world. -/
structure WorkerSite where
  session : Nat
  logs : IO.Ref (Array Json)
  scope : Scope
  start : World

/-- A non-owner operation does not change the accounted history other than
through legal interleaving. Both IO exit forms have an after-world. -/
@[expose] def PassiveAt (d : Deployment) (action : IO α) (u : World) : Prop :=
  (d.lock.state u).Continues (d.lock.state (workerExit (action u)))

def workerFull (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck d.providers (config.observe d.providers)

def workerResidual (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (config.observe d.providers)

/-- The selected collector's actual wire call, before interpreting any of its
owner callbacks. Keeping both worlds accommodates subsequent worker failure. -/
structure FailedWireCall (d : Deployment) where
  plan : Parallel.Plan
  token : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  log : IO.Ref (List Json)
  config : Configuration
  start : World
  finish : World
  result : Except Failure (List (Batch.Reply plan))
  returned : NU8BatchWire.run d.handle token limits d.providers.shielded log
    (workerFull d config) (workerResidual d config) (config.saplingGate d.providers plan) start = .ok result finish

abbrev FailedWireCall.action {d : Deployment} (c : FailedWireCall d) :=
  NU8BatchWire.run d.handle c.token c.limits d.providers.shielded c.log
    (workerFull d c.config) (workerResidual d c.config) (c.config.saplingGate d.providers c.plan)

/-- Reads and updates are restricted to worker log and limit types: neither
the owner mutex state nor the lifetime cell is covered. -/
inductive WorkerRef : Type → Prop where
  | jsonArray : WorkerRef (Array Json)
  | strings : WorkerRef (Array String)
  | fields : WorkerRef (List (String × Json))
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

/-- The exact non-owner call sites of the opted-in branch, plus the opaque
ordinary worker branch. All are additionally restricted by `WorkerSite.Enters`. -/
inductive NonOwnerOp (d : Deployment) (site : WorkerSite) : {α : Type} → IO α → Prop where
  | makeRef (x : α) : NonOwnerOp d site (IO.mkRef x : IO (IO.Ref α))
  | readRef (kind : WorkerRef α) (r : IO.Ref α) : NonOwnerOp d site (r.get : IO α)
  | setRef (kind : WorkerRef α) (r : IO.Ref α) (x : α) : NonOwnerOp d site (r.set x : IO Unit)
  | modifyRef (kind : WorkerRef α) (r : IO.Ref α) (f : α → α) : NonOwnerOp d site (r.modify f : IO Unit)
  | readMode : NonOwnerOp d site (NU8BatchOwner.mode d.handle)
  | report : NonOwnerOp d site (NU8BatchOwner.report d.handle)
  | ordinary : NonOwnerOp d site (ordinaryAttempt d.providers site.session site.logs site.scope)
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
  | header (c : Configuration) (candidate : Block.Result) :
      NonOwnerOp d site (Header.checkM (c.backend d.providers site.session d.handle).ordinary.header site.scope candidate)
  | milestone (c : Configuration) (step : String) :
      NonOwnerOp d site ((c.backend d.providers site.session d.handle).ordinary.milestone step)
  | trees (c : Configuration) (candidate : Economics.Candidate) (w : Work) :
      NonOwnerOp d site (let b := (c.backend d.providers site.session d.handle).ordinary
        Trees.run b.sapling b.action (saplingContext site.scope b.treeJob candidate)
          (actionContext site.scope b.treeJob candidate) w.effects.inputs)
  | compare (c : Configuration) (mmr) :
      NonOwnerOp d site ((c.backend d.providers site.session d.handle).ordinary.compare mmr)

/-- Distinguish the role of a primitive even if its IO action is extensionally
equal to one that serves a different role. -/
inductive WorkerOperationKind where
  | passive | allocate | claim | retire
  | begin (plan : Parallel.Plan)
  | wire {plan : Parallel.Plan} (token : NU8BatchOwner.Token plan) (limits : NU8MixedShieldedWire.Limits)
      (log : IO.Ref (List Json)) (config : Configuration)
  | install (config : Configuration) {plan : Parallel.Plan} (token : NU8BatchOwner.Token plan)
  | load (config : Configuration)

abbrev FailedWireCall.operationKind {d : Deployment} (c : FailedWireCall d) : WorkerOperationKind :=
  .wire c.token c.limits c.log c.config

/-- Reached operations other than lifetime reads or writes. Owner primitives
may advance the owner state but must not overwrite the worker's fresh cell. -/
inductive AwayFromLifetime (d : Deployment) (site : WorkerSite) :
    WorkerOperationKind → {α : Type} → IO α → Prop where
  | other : NonOwnerOp d site x → AwayFromLifetime d site .passive x
  | begin (p) : AwayFromLifetime d site (.begin p) (NU8BatchOwner.begin d.handle p)
  | claim (token : NU8BatchOwner.Token p) : AwayFromLifetime d site .claim (NU8BatchOwner.claim d.handle token)
  | retire (token : NU8BatchOwner.Token p) : AwayFromLifetime d site .retire (NU8BatchOwner.retire d.handle token)
  | wire (token : NU8BatchOwner.Token p) (limits log config) :
      AwayFromLifetime d site (.wire token limits log config) (NU8BatchWire.run d.handle token limits d.providers.shielded log
        (workerFull d config) (workerResidual d config) (config.saplingGate d.providers p))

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
private inductive Program (d : Deployment) (site : WorkerSite) :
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
  | wire (token : NU8BatchOwner.Token p) (limits log config) :
      Program d site life (NU8BatchWire.run d.handle token limits d.providers.shielded log
        (workerFull d config) (workerResidual d config) (config.saplingGate d.providers p))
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

variable {d : Deployment} {site : WorkerSite}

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
  · apply Program.bind (by program_ref); intro _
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
        apply Program.bind (by program_ref); intro _
        split
        · exact .pure _
        · exact tail observed
  · exact .pure _

private noncomputable def Program.collect (config : Configuration) (plan : Parallel.Plan) :
    Program d site (some config) (NU8Acceptance.collectBatch d.providers d.handle config.log
      (config.observe d.providers) config.localSapling config.lifetime plan) := by
  unfold NU8Acceptance.collectBatch NU8Acceptance.collectBatchWithAction
  dsimp only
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
      apply Program.bind (Program.begin plan); intro token
      apply Program.bind (Program.install config token); intro _
      apply Program.bind (Program.wire token limits trace config); intro result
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

private theorem Configuration.collect_eq {p : NU8Acceptance.Providers} (c : Configuration) (session : Nat)
    (h : NU8BatchOwner.Handle) :
    (c.backend p session h).collect = NU8Acceptance.collectBatch p h c.log (c.observe p) c.localSapling c.lifetime :=
  rfl

private noncomputable def Program.validate (c : Configuration) :
    Program d site (some c) (validateBatchM (c.backend d.providers site.session d.handle) site.scope) := by
  unfold validateBatchM validateWithM
  split
  case' h_2 => exact .pure _
  apply Program.bind (Program.passive (.milestone c "admitted")); intro _
  split
  case' h_1 => exact .pure _
  rename_i _ candidate _
  apply Program.bind (Program.passive (.milestone c "prepared")); intro _
  apply Program.bind (Program.passive (.header c _)); intro header
  split
  case' h_1 => exact .pure _
  rename_i _ work _
  apply Program.bind (Program.passive (.milestone c "planned")); intro _
  apply Program.bind
  case first =>
    unfold readBatch
    dsimp only
    rw [Configuration.collect_eq]
    apply Program.bind (Program.collect c _); intro answer
    cases answer with
    | error => exact .pure _
    | ok =>
      apply Program.bind (Program.passive (.milestone c "collected")); intro _
      exact .pure _
  intro checked
  cases checked with
  | error => exact .pure _
  | ok pair =>
    obtain ⟨auth, assurance⟩ := pair
    apply Program.bind (Program.passive (.milestone c "authorized")); intro _
    apply Program.bind (Program.passive (.trees c candidate work)); intro built
    cases built with
    | error => exact .pure _
    | ok trees =>
      apply Program.bind (Program.passive (.milestone c "built")); intro _
      split
      case' h_1 => exact .pure _
      apply Program.bind (Program.passive (.milestone c "constructed")); intro _
      apply Program.bind (Program.passive (.compare c _)); intro answer
      split <;> exact .pure _

private noncomputable def Program.batchRun (c : Configuration) :
    Program d site (some c) (show IO (Except Failure (Ready site.scope)) from try
      if d.providers.localPedersen then
        ProtocolPedersen.withProfile site.scope (validateBatchM (c.backend d.providers site.session d.handle) site.scope)
      else validateBatchM (c.backend d.providers site.session d.handle) site.scope
      catch _ => Pure.pure (.error (.operational "native exchange"))) := by
  apply Program.catchIO _ (fun _ => .pure _)
  split
  · unfold ProtocolPedersen.withProfile
    split
    · exact Program.validate c
    · split <;> exact .pure _
  · exact Program.validate c

set_option maxHeartbeats 600000 in
private noncomputable def Program.attempt :
    Program d site none (batchAttempt d.providers site.session site.logs d.handle site.scope) := by
  unfold batchAttempt NU8Acceptance.attemptUsing NU8Acceptance.attemptWithAction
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
      apply Program.bind (by program_ref); intro logs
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
        apply Program.bind (Program.batchRun _)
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
              exact .pure _

private def selectedIO (d : Deployment) (site : WorkerSite) : IO (Except Failure (Ready site.scope)) := do
  match ← NU8BatchOwner.mode d.handle with
  | none => ordinaryAttempt d.providers site.session site.logs site.scope
  | some _ => batchAttempt d.providers site.session site.logs d.handle site.scope

private theorem selected_io :
    selectedAttempt d.providers site.session site.logs site.scope = selectedIO d site := by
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

private noncomputable def Program.selected : Program d site none (selectedIO d site) :=
  .bind (.passive .readMode) fun
    | none => .passive .ordinary
    | some _ => Program.attempt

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
  | .install c token => [⟨.install c token, _, x, u⟩]
  | .wire token limits log config => [⟨.wire token limits log config, _, x, u⟩]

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
noncomputable def WorkerSite.operations (s : WorkerSite) (d : Deployment) : List WorkerOperation :=
  (Program.selected (d := d) (site := s)).operations s.start

@[expose] def WorkerSite.Enters (s : WorkerSite) (d : Deployment) (kind : WorkerOperationKind)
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
  change _ ++ (Program.attempt (d := d) (site := s)).operations u = _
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
  rw [selected_io]
  unfold selectedIO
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
inductive WireTimeline (d : Deployment) (site : WorkerSite) :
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
def Configuration.FreshLifetime (c : Configuration) (d : Deployment) (site : WorkerSite)
    (u v : World) : Prop :=
  site.Enters d .allocate makeLifetime u ∧ makeLifetime u = .ok c.lifetime v

/-- Site of an actual read of this configuration's lifetime reference. -/
def Configuration.ReadsLifetime (c : Configuration) (d : Deployment) (site : WorkerSite) (u : World) : Prop :=
  site.Enters d (.load c) (c.lifetime.get : IO _) u

/-- Connect the public lifetime observations to IO-reference semantics
without exposing the worker's private payload representation. -/
theorem Configuration.lifetime_reference (c : Configuration) (d : Deployment) :
    ∃ (α : Type) (ref : IO.Ref α) (initial : α) (decode : α → LifetimeValue),
      decode initial = none ∧
      (∀ {site u v}, c.FreshLifetime d site u v ↔
        site.Enters d .allocate (IO.mkRef initial : IO (IO.Ref α)) u ∧
          (IO.mkRef initial : IO (IO.Ref α)) u = .ok ref v) ∧
      (∀ {site u}, c.ReadsLifetime d site u ↔ site.Enters d (.load c) (ref.get : IO α) u) ∧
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
structure LifetimeModel (d : Deployment) (site : WorkerSite) (c : Configuration) (fresh : World) where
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
  NU8BatchWire.Visit d.handle w.token (workerFull d w.config) (workerResidual d w.config)

abbrev WireVisits (w : FailedWireCall d) :=
  NU8BatchWire.Visits d.handle w.token (workerFull d w.config) (workerResidual d w.config)

/-- Only the observation actually reached within this visit is framed. -/
inductive WireVisitOp {d : Deployment} {w : FailedWireCall d} :
    {r : NU8BatchWire.Request w.plan} → {packet : Json} → {u v : World} →
    {result : Except Failure (Batch.Reply w.plan)} → {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    (visit : WireVisit w r packet u v result calls) → IO (Except Failure Unit) → World → Prop where
  | full {r : NU8BatchWire.Request w.plan} {slot : r.group = none}
      {decoded : NU8MixedShieldedWire.decodeEvidence packet = .ok e}
      {ran : workerFull d w.config r.position r.job e u = .ok decision v} :
      WireVisitOp (w := w) (.fullCheck slot decoded ran) (workerFull d w.config r.position r.job e) u
  | residual {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.error f) v} :
      WireVisitOp (w := w) (.residualCheck slot decoded cards associated ran)
        (workerResidual d w.config r.position r.job e) u
  | negative {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.ok ()) v}
      {negative : (Batch.Residual.mk e.derived proof binding).accepted = false} :
      WireVisitOp (w := w) (.residualNegative slot decoded cards associated ran negative)
        (workerResidual d w.config r.position r.job e) u
  | owner {r : NU8BatchWire.Request w.plan} {call : NU8BatchWire.OwnerCall d.handle w.token}
      {slot : r.group = some call.group} {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e}
      {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated call.group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.ok ()) call.atWorld}
      {accepted : (Batch.Residual.mk e.derived proof binding).accepted = true} :
      WireVisitOp (w := w) (.owner call slot decoded cards associated ran accepted)
        (workerResidual d w.config r.position r.job e) u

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
    (workerFull d w.config) (workerResidual d w.config)

abbrev IncrementalVisits (w : FailedWireCall d) :=
  NU8BatchWire.IncrementalVisits d.handle w.token w.limits d.providers.shielded w.log
    (workerFull d w.config) (workerResidual d w.config)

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

/-- These laws apply to a particular worker entry only. Native/owner IO must
return normally at the listed boundaries; typed worker failures are allowed.
The lifetime model is constructed only after reaching the actual allocation. -/
structure ScopedFailureFrame (d : Deployment) (site : WorkerSite) : Prop where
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
  wireExchange : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {requests}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      PassiveAt d (NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded
        (requests.filterMap (·.packet)) w.log) w.start
  wireCheck : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {requests packets u calls x s}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded (requests.filterMap (·.packet)) w.log w.start =
        .ok (.ok packets) u →
      ∀ {visits : WireVisits w (requests.zip packets) u w.finish w.result calls},
        WireVisitsOp (w := w) visits x s → PassiveAt d x s
  wireIncremental : ∀ (w : FailedWireCall d), site.Enters d w.operationKind w.action w.start →
    ∀ {gate}, w.config.saplingGate d.providers w.plan = some gate →
    ∀ {requests calls α} {x : IO α} {s}, NU8BatchWire.requestsFor w.plan w.limits true = .ok requests →
      ∀ {visits : IncrementalVisits w gate requests 0 #[] w.start w.finish w.result calls},
        IncrementalVisitsOp visits x s → PassiveAt d x s

abbrev FailureFrame (d : Deployment) (session : Nat) (logs : IO.Ref (Array Json)) (q : Scope) (u : World) :=
  ScopedFailureFrame d ⟨session, logs, q, u⟩

/-- A trail made of passive operations needs only their individual history
laws. No return equations are required for operations outside this trail. -/
theorem ScopedFailureFrame.ofPassiveOperations
    (law : ∀ op ∈ site.operations d, op.kind = .passive ∧ PassiveAt d op.action op.start) :
    ScopedFailureFrame d site := by
  have tag {kind α} {x : IO α} {u} (seen : site.Enters d kind x u) : kind = .passive := (law _ seen).1
  refine ⟨fun _ seen => (law _ seen).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ allocated; cases tag allocated.1
  · intro _ _ seen; cases tag seen
  · intro _ _ _ _ seen; cases tag seen
  · intro _ _ seen; cases tag seen
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ seen; cases tag seen
  · intro _ _ _ _ _ _
    dsimp only
    intro seen
    cases tag seen
  · intro _ seen; cases tag seen
  · intro _ seen; cases tag seen
  · intro _ seen; cases tag seen

/-- The verifier learns lifetime contents from initialization and the actual
installation step, never by assuming that a future read contains owner hooks. -/
private inductive Binding (d : Deployment) : LifetimeValue → Prop where
  | empty : Binding d none
  | installed (token : NU8BatchOwner.Token p) : Binding d (ownerLifetime d token)

private inductive Tracking (d : Deployment) (site : WorkerSite) : Option Configuration → Type where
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
    (token : NU8BatchOwner.Token p) limits log config
    (entered : site.Enters d (.wire token limits log config)
      (NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) (config.saplingGate d.providers p)) u)
    (h : g.Holds u) :
    Audit g u (exit (NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) (config.saplingGate d.providers p) u)) := by
  have kept := g.keep (.wire token limits log config) entered h
  cases ran : NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) (config.saplingGate d.providers p) u with
  | error =>
    exfalso
    obtain ⟨_,_,total⟩ := frame.wireReturns token limits log config entered
    rw [ran] at total
    cases total
  | ok result v =>
    let call : FailedWireCall d := ⟨p,token,limits,log,config,u,v,result,ran⟩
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

private abbrev Covered (d : Deployment) (site : WorkerSite) (ops : List WorkerOperation) :=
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
  | .wire token limits log config => fun _ _ covered h => .wire frame token limits log config covered.head h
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
      (exit (selectedAttempt d.providers site.session site.logs site.scope site.start)) := by
  rw [selected_io]
  exact Program.selected.audit frame .before site.start (fun _ h => h) trivial

/-- Proof-only projection from the actual worker's IO equations. The
combinators record each reached wire call before following the continuation;
later failure or retirement does not remove it. -/
noncomputable def reachedWorkerWire (frame : FailureFrame d session logs q u) : List (FailedWireCall d) :=
  (auditWorker frame).calls

theorem worker_wire_timeline (frame : FailureFrame d session logs q u)
    {result : Except Failure (Ready q)}
    (ran : selectedAttempt d.providers session logs q u = .ok result v) :
    WireTimeline d ⟨session, logs, q, u⟩ u (reachedWorkerWire frame) v := by
  simpa only [reachedWorkerWire, ran, exit, workerExit] using (auditWorker frame).timeline

open NU8BatchOwner (Charge ReachedCharges)

private theorem PassiveAt.at_return {d : Deployment} {x : IO α} (frame : PassiveAt d x u)
    (ran : x u = .ok result v) : (d.lock.state u).Continues (d.lock.state v) := by
  simpa only [PassiveAt, ran, workerExit] using frame

/-- Concatenation of the exact debit trace of each reached owner call, in
wire order, including calls whose returned answers will not be used. -/
inductive OwnerCharges (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    List (NU8BatchWire.OwnerCall h live) → List Charge → Prop where
  | nil : OwnerCharges h live [] []
  | cons {c : NU8BatchWire.OwnerCall h live} (one : ReachedCharges h live c.group c.atWorld xs)
      (later : OwnerCharges h live calls ys) : OwnerCharges h live (c :: calls) (xs ++ ys)

private theorem OwnerCharges.append {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token plan}
    {a b : List (NU8BatchWire.OwnerCall h live)} {xs ys : List Charge}
    (one : OwnerCharges h live a xs) (more : OwnerCharges h live b ys) :
    OwnerCharges h live (a ++ b) (xs ++ ys) := by
  induction one with
  | nil => exact more
  | cons reached _ ih => simpa only [List.cons_append, List.append_assoc] using OwnerCharges.cons reached ih

private theorem visit_charges {d : Deployment} {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)} (visit : WireVisit w r packet u v result calls)
    (framed : ∀ {x s}, WireVisitOp (w := w) visit x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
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
    exact ⟨cs, by simpa only [List.append_nil] using OwnerCharges.cons reached .nil,
      charges.frame ((framed (.owner (call := called) (slot := slot) (decoded := decoded)
        (cards := cards) (associated := associated) (ran := asked) (accepted := accepted))).at_return asked) .same⟩

private theorem visits_charges {d : Deployment} {w : FailedWireCall d}
    {steps : List (NU8BatchWire.Request w.plan × Json)}
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (List (Batch.Reply w.plan))}
    (visits : WireVisits w steps u v result calls)
    (framed : ∀ {x s}, WireVisitsOp (w := w) visits x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[], .nil, .empty .same⟩
  | stop ended => exact visit_charges ended (fun reached => framed (.stop reached))
  | next step more ih =>
    obtain ⟨xs, first, before⟩ := visit_charges step (fun reached => framed (.first (tail := more) reached))
    obtain ⟨ys, rest, after⟩ := ih (fun reached => framed (.later (visit := step) reached))
    exact ⟨xs ++ ys, first.append rest, before.append after⟩

private theorem incrementalVisit_charges {d : Deployment} {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)}
    (visit : IncrementalVisit w gate r used rows u used' rows' v result calls)
    (framed : ∀ {α} {x : IO α} {s}, IncrementalVisitOp visit x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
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
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[],.nil,.empty .same⟩
  | stop ended => exact incrementalVisit_charges ended (fun reached => framed (.stop reached))
  | next step more ih =>
    obtain ⟨xs, first, before⟩ := incrementalVisit_charges step
      (fun reached => framed (.first (tail := more) reached))
    obtain ⟨ys, rest, after⟩ := ih (fun reached => framed (.later (visit := step) reached))
    exact ⟨xs ++ ys, first.append rest, before.append after⟩

/-- Connect the exact wire return to all of its reached owner calls, not
merely the entries appearing in a successful wire reply. -/
def FailedWireCall.Charges {d : Deployment} (w : FailedWireCall d) (cs : List Charge) : Prop :=
  ∃ calls, NU8BatchWire.RunTrace d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config) (workerResidual d w.config) (w.config.saplingGate d.providers w.plan)
      w.start w.finish w.result calls ∧
    OwnerCharges d.handle w.token calls cs

theorem FailedWireCall.charges {d : Deployment} (frame : ScopedFailureFrame d site) (w : FailedWireCall d)
    (entered : site.Enters d w.operationKind w.action w.start) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  obtain ⟨calls, wire⟩ := NU8BatchWire.wire_returned w.returned
  suffices ∃ cs, OwnerCharges d.handle w.token calls cs ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs by
    obtain ⟨cs, actual, holds⟩ := this
    exact ⟨cs, ⟨calls, wire, actual⟩, holds⟩
  have exchange {requests} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests) :=
    frame.wireExchange w entered built
  have check {requests packets mid calls x s} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests)
      (received : NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded (requests.filterMap (·.packet)) w.log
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

end Zcash.Runtime.NU8BatchPublication
