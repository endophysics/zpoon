module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ReadyIO
import all Zcash.Experimental.NU8.Acceptance.ReadyProofs
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8BatchPublication
public import Zcash.Runtime.NU8LocalActionCollector
public import Zcash.Runtime.NU8BatchPublication
public import Zcash.Runtime.NU8Selection
public import Zcash.Experimental.NU8.Acceptance.LivePath

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance ShieldedState
open Zcash.Runtime.Historical

/-- Readback of the individual arm of a worker with a live batch session.
It can be entered again after conditional checking, including when the
owner has exhausted its budget. It cannot issue an aggregate certificate. -/
structure Individual (q : Scope) (out : Ready q) where private mk ::
  backend : Backend IO
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  reply : Header.Reply
  authorized : Authorized
  trees : TreesAt
  mmr : MMR
  validated : Returned (validateM backend q) (.ok out)
  stages : ObservedValidation backend q out candidate work answers reply authorized trees mmr
  deterministic : out.assurance = .individual

private theorem individual_read_backend {b : Backend IO} {q out s t}
    (ok : validateM b q s = .ok (.ok out) t) : ∃ r : Individual q out, r.backend = b := by
  obtain ⟨c,w,reply,a,trees,mmr,stages,u,v,decision⟩ :=
    validateWithIO_steps (check := readOrdinary b) ok
  unfold readOrdinary at decision
  obtain ⟨collected,l,collect,after⟩ := returned_bind decision
  cases collected with
  | error f => cases after
  | ok r =>
    obtain ⟨⟨⟩,_,_,afterLog⟩ := returned_bind after
    obtain ⟨checked,auth,eq⟩ := mapped_ok (EST.Out.ok.inj afterLog).1
    have same : checked = a := congrArg Prod.fst eq
    exact ⟨⟨b,c,w,r,reply,a,trees,mmr,⟨s,t,ok⟩,
      ⟨stages.domain,stages.prepared,stages.observedHeader,stages.plan,⟨u,l,collect⟩,
        by rw [← same]; exact auth,stages.built,stages.history,stages.same,stages.result,stages.charges,
        stages.locals,stages.actions,stages.skippedOutputs⟩,
      (congrArg Prod.snd eq).symm⟩,rfl⟩

private theorem individual_profile_backend {b : Backend IO} {q out s t} (localTree : Bool)
    (ran : (try (if localTree then ProtocolPedersen.withProfile q (validateM b q) else validateM b q)
      catch _ => pure (.error (.operational "native exchange"))) s = .ok (.ok out) t) :
    ∃ r : Individual q out, r.backend = b := by
  have actual := NU8RedJubjub.catch_success ran
  apply individual_read_backend (b := b) (s := s) (t := t)
  split at actual
  · unfold ProtocolPedersen.withProfile at actual
    split at actual
    · exact actual
    · split at actual <;> cases actual
  · exact actual

/-- The round and observers allocated by the ordinary attempt. These records
describe the configured backend; they do not supply its primitive functions. -/
structure OrdinaryAllocation where private mk ::
  job : Nat
  sapling : IO.Ref (Array Json)
  action : IO.Ref (Array Json)
  stages : IO.Ref (Array String)
  log : NU8Acceptance.Log
  redjubjub : IO.Ref (Array Json)
  localSapling : NU8LocalSapling.Trace
  redpallas : IO.Ref (Array Json)

private def OrdinaryAllocation.observers (a : OrdinaryAllocation) (p : NU8Acceptance.Providers) :
    NU8RedJubjub.Observers :=
  ⟨fun rows => unless rows.isEmpty do a.redjubjub.modify (· ++ rows.toArray.map NU8RedJubjub.render),
    if p.localSinsemilla || p.redpallas.isSome then
      some (fun rows => unless rows.isEmpty do a.redpallas.modify (· ++ rows.toArray.map NU8RedPallas.render))
    else none⟩

def OrdinaryAllocation.saplingBackend (a : OrdinaryAllocation) (p : NU8Acceptance.Providers)
    (session : Nat) : Backend IO :=
  let observe := a.observers p
  let collect := match p.localSapling with
    | some keys => match p.workers with
      | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
          bundles := NU8LocalSapling.run session none observe keys a.localSapling} p session a.log
      | some workers => fun c plan =>
          NU8Acceptance.schedule p session workers a.log c plan none (some (keys,observe,a.localSapling))
    | none =>
      if p.localRedJubjub then
        match p.workers with
        | none => NU8Acceptance.collectComparison session observe p session a.log
        | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan (some observe)
      else
        match p.workers with
        | none => NU8Acceptance.collect p session a.log
        | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan
  let base : Backend IO := {
    send := Digest.send Digest.sha
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.log.fields
    build := p.scripts.pq.identity
    collect
    sapling := SaplingTree.exchange p.sapling (some a.sapling)
    action := p.action.exchange (some a.action)
    treeJob := a.job
    milestone := fun step => a.stages.modify (·.push step)
    compare := fun value => do
      a.log.modify (("history",NU8Acceptance.mmrWire value) :: ·)
      return .ok none }
  if p.localPedersen then ProtocolPedersen.withLocalTree base (NU8ProtocolPedersen.observe a.sapling)
  else base

def OrdinaryAllocation.localTrees (a : OrdinaryAllocation) (p : NU8Acceptance.Providers)
    (session : Nat) : Backend IO :=
  let b := a.saplingBackend p session
  if p.localSinsemilla then ProtocolSinsemilla.withLocalTree b (NU8ProtocolSinsemilla.observe a.action) else b

def OrdinaryAllocation.early (p : NU8Acceptance.Providers) : Bool :=
  (p.localRedJubjub || p.localSapling.isSome) || NU8Acceptance.gateBeforeRecovery p

/-- Only the backend built by the selected arm qualifies. In particular a
different SHA service cannot be inserted into a successful readback, even
on a stage which the block's validation happened not to request. -/
inductive OrdinaryAllocation.Configured (a : OrdinaryAllocation) (p : NU8Acceptance.Providers)
    (session : Nat) : Backend IO → Prop where
  | early (picked : OrdinaryAllocation.early p = true) : Configured a p session (a.localTrees p session)
  | native (earlyOff : OrdinaryAllocation.early p = false) (treeOff : p.localSinsemilla = false)
      (comparisonOff : p.redpallas = none) : Configured a p session (a.saplingBackend p session)
  | sinsemilla (earlyOff : OrdinaryAllocation.early p = false) (treeOn : p.localSinsemilla = true) (capture : IO.Ref Json) :
      Configured a p session
        (ProtocolSinsemilla.backend (a.saplingBackend p session) (NU8ProtocolSinsemilla.observe a.action)
          (NU8RedPallas.observe capture))
  | comparison (earlyOff : OrdinaryAllocation.early p = false) (treeOff : p.localSinsemilla = false) {check}
      (selected : p.redpallas = some check) (capture : IO.Ref Json) :
      Configured a p session (check capture (a.saplingBackend p session))

structure OrdinaryReturn (p : NU8Acceptance.Providers) (session : Nat) (q : Scope) (out : Ready q) where private mk ::
  run : Individual q out
  allocation : OrdinaryAllocation
  configured : allocation.Configured p session run.backend

private theorem configured_profile {p session a b q out s t}
    (configured : OrdinaryAllocation.Configured a p session b)
    (checked : (try (if p.localPedersen then ProtocolPedersen.withProfile q (validateM b q) else validateM b q)
      catch _ => pure (.error (.operational "native exchange"))) s = .ok (.ok out) t) :
    Nonempty (OrdinaryReturn p session q out) := by
  obtain ⟨run,same⟩ := individual_profile_backend p.localPedersen checked
  exact ⟨⟨run,a,same.symm ▸ configured⟩⟩

set_option maxHeartbeats 2000000 in
theorem ordinary_configured_read_with_record {p session traces record q out s t}
    (ran : ordinaryAttemptWithRecord p session traces record q s = .ok (.ok out) t) :
    Nonempty (OrdinaryReturn p session q out) := by
  unfold ordinaryAttemptWithRecord NU8Acceptance.attemptWithAction at ran
  dsimp only at ran
  by_cases conflict : (p.localRedJubjub && p.localSapling.isSome) = true <;>
    simp only [conflict,↓reduceIte] at ran
  case' pos => cases ran
  obtain ⟨job,_,_,go⟩ := returned_bind ran
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨sLog,_,_,go⟩ := returned_bind go
        obtain ⟨aLog,_,_,go⟩ := returned_bind go
        obtain ⟨stages,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨redjubjub,_,_,go⟩ := returned_bind go
        obtain ⟨trace,_,_,go⟩ := returned_bind go
        obtain ⟨redpallas,enteredAt,_,go⟩ := returned_bind go
        let allocation : OrdinaryAllocation := ⟨job,sLog,aLog,stages,log,redjubjub,trace,redpallas⟩
        simp only [Option.isSome_none,Option.isNone_none,Bool.false_or,Bool.true_and] at go
        by_cases selectedSapling : (p.localRedJubjub || p.localSapling.isSome) = true
        · simp only [selectedSapling,↓reduceIte] at go
          obtain ⟨result,_,checked,tail⟩ := returned_bind go
          by_cases red : p.localRedJubjub = true <;> simp only [red,↓reduceIte] at tail
          case' pos => iterate 2 obtain ⟨_,_,_,tail⟩ := returned_bind tail
          all_goals
            by_cases report : (p.localSinsemilla || p.redpallas.isSome) = true <;>
              simp only [report,↓reduceIte] at tail
            case' pos => iterate 2 obtain ⟨_,_,_,tail⟩ := returned_bind tail
          all_goals
            replace tail := NU8RedJubjub.skipPure tail
            iterate 4 obtain ⟨_,_,_,tail⟩ := returned_bind tail
            have returned : result = .ok out := by
              split at tail
              case' isTrue => obtain ⟨_,_,_,tail⟩ := returned_bind tail
              all_goals
                replace tail := NU8RedJubjub.skipPure tail
                cases result
                case' error => obtain ⟨_,_,_,tail⟩ := returned_bind tail
                all_goals
                  replace tail := NU8RedJubjub.skipPure tail
                  obtain ⟨_,_,_,tail⟩ := returned_bind tail
                  split at tail
                  case' h_1 => obtain ⟨_,_,_,tail⟩ := returned_bind tail
                  all_goals
                    obtain ⟨⟨⟩,_,_,tail⟩ := returned_bind tail
                    exact (EST.Out.ok.inj tail).1
            rw [returned] at checked
            exact configured_profile (OrdinaryAllocation.Configured.early (a := allocation)
              (by simp [OrdinaryAllocation.early, selectedSapling])) checked
        · simp only [selectedSapling] at go
          by_cases preflight : NU8Acceptance.gateBeforeRecovery p = true <;> simp only [preflight,↓reduceIte] at go
          case' neg =>
            by_cases tree : p.localSinsemilla = true <;> simp only [tree,↓reduceIte] at go
            case' neg => cases selected : p.redpallas <;> simp only [selected] at go
          all_goals
            obtain ⟨result,validatedAt,checked,tail⟩ := returned_bind go
            iterate 4 obtain ⟨_,_,_,tail⟩ := returned_bind tail
            have returned : result = .ok out := by
              split at tail
              case' isTrue => obtain ⟨_,_,_,tail⟩ := returned_bind tail
              all_goals
                replace tail := NU8RedJubjub.skipPure tail
                cases result
                case' error => obtain ⟨_,_,_,tail⟩ := returned_bind tail
                all_goals
                  replace tail := NU8RedJubjub.skipPure tail
                  obtain ⟨_,_,_,tail⟩ := returned_bind tail
                  split at tail
                  case' h_1 => obtain ⟨_,_,_,tail⟩ := returned_bind tail
                  all_goals
                    obtain ⟨⟨⟩,_,_,tail⟩ := returned_bind tail
                    exact (EST.Out.ok.inj tail).1
            rw [returned] at checked
            first
            | exact configured_profile (OrdinaryAllocation.Configured.early (a := allocation)
                (by simp [OrdinaryAllocation.early, selectedSapling, preflight])) checked
            | have noneConfigured : p.redpallas = none := selected
              have treeOff : p.localSinsemilla = false := by simpa using tree
              refine configured_profile (p := p) (session := session) (s := enteredAt) (t := validatedAt)
                (OrdinaryAllocation.Configured.native (a := allocation)
                  (by simp [OrdinaryAllocation.early, selectedSapling, preflight]) treeOff noneConfigured) ?_
            | obtain ⟨capture,validationStart,_,checked⟩ := returned_bind checked
              obtain ⟨r,validationFinish,valid,logged⟩ := returned_bind checked
              iterate 2 obtain ⟨_,_,_,logged⟩ := returned_bind logged
              rw [(EST.Out.ok.inj logged).1] at valid
              first
              | have localTree : p.localSinsemilla = true := tree
                refine configured_profile (p := p) (session := session) (s := validationStart) (t := validationFinish)
                  (OrdinaryAllocation.Configured.sinsemilla (a := allocation)
                    (by simp [OrdinaryAllocation.early, selectedSapling, preflight]) localTree capture) ?_
              | have treeOff : p.localSinsemilla = false := by simpa using tree
                refine configured_profile (p := p) (session := session) (s := validationStart) (t := validationFinish)
                  (OrdinaryAllocation.Configured.comparison (a := allocation)
                    (by simp [OrdinaryAllocation.early, selectedSapling, preflight]) treeOff selected capture) ?_
            all_goals first
              | simpa only [OrdinaryAllocation.saplingBackend, OrdinaryAllocation.observers, allocation,
                  id_eq, localTree, Bool.true_or, ↓reduceIte] using! valid
              | simpa only [OrdinaryAllocation.saplingBackend, OrdinaryAllocation.observers, allocation,
                  id_eq, treeOff, selected, Bool.false_or, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] using! valid
              | simpa only [OrdinaryAllocation.saplingBackend, OrdinaryAllocation.observers, allocation,
                  id_eq, treeOff, noneConfigured, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using! checked
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

theorem ordinary_configured_read {p session traces q out s t}
    (ran : ordinaryAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (OrdinaryReturn p session q out) :=
  ordinary_configured_read_with_record (record := none) ran

theorem ordinary_read_with_record {p session traces record q out s t}
    (ran : ordinaryAttemptWithRecord p session traces record q s = .ok (.ok out) t) :
    Nonempty (Individual q out) :=
  (ordinary_configured_read_with_record ran).map OrdinaryReturn.run

theorem ordinary_read {p session traces q out s t}
    (ran : ordinaryAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (Individual q out) :=
  (ordinary_configured_read ran).map OrdinaryReturn.run

set_option maxHeartbeats 1000000 in
/-- The selected ordinary arm does not create a conditional certificate, even
when an owner handle is installed and its current policy is individual. -/
private theorem action_individual_read {p session traces record q out s t check}
    (ran : NU8Acceptance.attemptWithAction p session traces id none (some (check,none)) q record s = .ok (.ok out) t) :
    ∃ r : Individual q out, ∃ job sLog aLog stages log observe trace,
      r.backend = actionOrdinary p session job sLog aLog stages log observe trace check := by
  unfold NU8Acceptance.attemptWithAction at ran
  dsimp only at ran
  by_cases conflict : (p.localRedJubjub && p.localSapling.isSome) = true <;>
    simp only [conflict,↓reduceIte] at ran
  case' pos => cases ran
  obtain ⟨job,_,_,go⟩ := returned_bind ran
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨sLog,_,_,go⟩ := returned_bind go
        obtain ⟨aLog,_,_,go⟩ := returned_bind go
        obtain ⟨stages,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨sapling,_,_,go⟩ := returned_bind go
        obtain ⟨trace,_,_,go⟩ := returned_bind go
        obtain ⟨action,_,_,go⟩ := returned_bind go
        let observe : NU8RedJubjub.Observers :=
          ⟨fun rows => unless rows.isEmpty do sapling.modify (· ++ rows.toArray.map NU8RedJubjub.render),none⟩
        let backend := actionOrdinary p session job sLog aLog stages log observe trace check
        obtain ⟨result,_,checked,tail⟩ := returned_bind go
        by_cases red : p.localRedJubjub = true <;> simp only [red,↓reduceIte] at tail
        case' pos => iterate 2 obtain ⟨_,_,_,tail⟩ := returned_bind tail
        all_goals
          replace tail := NU8RedJubjub.skipPure tail
          iterate 4 obtain ⟨_,_,_,tail⟩ := returned_bind tail
          have returned : result = .ok out := by
            split at tail
            case' isTrue => obtain ⟨_,_,_,tail⟩ := returned_bind tail
            all_goals
              replace tail := NU8RedJubjub.skipPure tail
              cases result
              case' error => obtain ⟨_,_,_,tail⟩ := returned_bind tail
              all_goals
                replace tail := NU8RedJubjub.skipPure tail
                obtain ⟨_,_,_,tail⟩ := returned_bind tail
                split at tail
                case' h_1 => obtain ⟨_,_,_,tail⟩ := returned_bind tail
                all_goals
                  obtain ⟨⟨⟩,_,_,tail⟩ := returned_bind tail
                  exact (EST.Out.ok.inj tail).1
          rw [returned] at checked
          obtain ⟨r,eq⟩ := individual_profile_backend (b := backend) p.localPedersen checked
          exact ⟨r,job,sLog,aLog,stages,log,observe,trace,eq⟩
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

private theorem ordinary_action_gate {run : NU8Acceptance.Engines} {p session log c plan r check}
    (origin : ∀ limits native trace es rows s t,
      run.bundles limits native plan trace s = .ok (.ok (es,rows)) t →
        NU8LocalAction.CheckedBy check es ∧
          NU8LocalAction.SaplingRows p.localSapling session plan MixedShielded.Evidence.local? es)
    (collected : Returned (NU8Acceptance.collectWithGate run p session log
      (fun p rows => pure (ActionLocalSelection.check session p rows)) c plan) (.ok r)) :
    ActionLocalSelection.check session plan r.shielded = .ok () ∧ NU8LocalAction.CheckedBy check r.shielded ∧
      ActionLocalSelection.SaplingSource p.localSapling session plan r.shielded := by
  obtain ⟨_,s,t,ran⟩ := withTransparent_returned collected
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  split at ran
  case' isFalse => obtain ⟨_,_,_,ran⟩ := returned_bind ran
  all_goals
    obtain ⟨bundles,_,got,ran⟩ := returned_bind ran
    obtain ⟨logs,_,_,ran⟩ := returned_bind ran
    by_cases empty : logs.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
    case' neg => obtain ⟨_,_,_,ran⟩ := returned_bind ran
  all_goals
    cases bundles with
    | error f => cases ran
    | ok pair =>
      obtain ⟨rows,trace⟩ := pair
      replace ran := NU8RedJubjub.skipPure ran
      by_cases empty : trace.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' pos => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals
        cases checked : ActionLocalSelection.check session plan rows with
        | error f =>
          simp only [checked] at ran
          cases ran
        | ok value =>
          cases value
          simp only [checked] at ran
          replace ran := NU8RedJubjub.skipPure ran
          obtain ⟨_,_,_,ran⟩ := returned_bind ran
          obtain ⟨recovered,_,_,ran⟩ := returned_bind ran
          obtain ⟨_,_,_,ran⟩ := returned_bind ran
          obtain ⟨_,_,_,ran⟩ := returned_bind ran
          cases recovered with
          | error => cases ran
          | ok _ =>
            cases (EST.Out.ok.inj ran).1
            obtain ⟨actions,sapling⟩ := origin _ _ _ _ _ _ _ got
            exact ⟨checked,actions,sapling.source (fun _ _ _ j e => (ActionLocalSelection.check_at checked j e).2)⟩

private theorem collect_action_gate {p session log observe trace check c plan r}
    (collected : Returned (NU8Acceptance.collectLocalActions p session log observe trace check c plan) (.ok r)) :
    ActionLocalSelection.check session plan r.shielded = .ok () ∧ NU8LocalAction.CheckedBy check r.shielded ∧
      ActionLocalSelection.SaplingSource p.localSapling session plan r.shielded := by
  unfold NU8Acceptance.collectLocalActions at collected
  dsimp only at collected
  cases chosen : p.workers with
  | none =>
    rw [chosen] at collected
    exact ordinary_action_gate (fun _ _ _ _ _ _ _ => NU8LocalAction.collected_joint) collected
  | some width =>
    obtain ⟨s,t,ran⟩ := collected
    simp only [chosen] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,u,_,ran⟩ := returned_bind ran
    obtain ⟨v,entered⟩ := finally_at ran
    exact ordinary_action_gate (fun _ _ _ _ _ _ _ => NU8LocalAction.collected_joint) ⟨u,v,entered⟩

private theorem actionOrdinary_collect {p session job sLog aLog stages log observe trace check} :
    (actionOrdinary p session job sLog aLog stages log observe trace check).collect =
      NU8Acceptance.collectLocalActions p session log observe trace check := by
  cases sp : p.localPedersen <;> cases ac : p.localSinsemilla <;>
    simp [actionOrdinary,sp,ac,ProtocolPedersen.withLocalTree,ProtocolSinsemilla.withLocalTree]

theorem Individual.actions {q out} (r : Individual q out) :
    out.localActions = r.answers.shielded.filterMap MixedShielded.Evidence.action? :=
  r.stages.actions.trans (authorize_actions r.stages.authorized)

structure Individual.Laws (m : Meaning) {q out} (r : Individual q out) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job r.backend.send)
  header : ∀ owner, r.reply = Header.Reply.result owner true → m.equihash owner
  observations : Evidence m r.backend.build r.work.plan r.answers
  trees : Trees.construct m.pedersen m.sinsemilla r.work.effects.inputs = .ok r.trees

/-- Interpretation is required only for the configured backend and its
reached return, not for successful validations using arbitrary backends. -/
abbrev OrdinaryExchanges (p : NU8Acceptance.Providers) (m : Meaning) : Prop :=
  ∀ {session q out} (seen : OrdinaryReturn p session q out), seen.run.Laws m

private theorem OrdinaryAllocation.saplingFields (a : OrdinaryAllocation) (p : NU8Acceptance.Providers) (session : Nat) :
    (a.saplingBackend p session).send = Digest.send Digest.sha ∧
    (a.saplingBackend p session).build = p.scripts.pq.identity := by
  cases h : p.localPedersen <;>
    simp [OrdinaryAllocation.saplingBackend,h,ProtocolPedersen.withLocalTree]

private theorem OrdinaryAllocation.Configured.nativeFields {a p session b}
    (configured : OrdinaryAllocation.Configured a p session b) (unmodified : p.redpallas = none) :
    b.send = Digest.send Digest.sha ∧ b.build = p.scripts.pq.identity := by
  cases configured with
  | early _ =>
    cases h : p.localSinsemilla <;>
      simpa only [OrdinaryAllocation.localTrees,h,Bool.false_eq_true,↓reduceIte,ProtocolSinsemilla.withLocalTree]
        using a.saplingFields p session
  | native => exact a.saplingFields p session
  | sinsemilla _ _ capture => exact a.saplingFields p session
  | comparison _ _ selected capture => simp [unmodified] at selected

/-- Without an injected comparison backend, SHA and the PQ build come from
the worker configuration. The residual premises interpret the reached
header, typed answer slots, and tree operations only. -/
structure OrdinaryReturn.NativeLaws (m : Meaning) {p session q out} (r : OrdinaryReturn p session q out) : Prop where
  header : ∀ owner, r.run.reply = Header.Reply.result owner true → m.equihash owner
  observations : Evidence m p.scripts.pq.identity r.run.work.plan r.run.answers
  trees : Trees.construct m.pedersen m.sinsemilla r.run.work.effects.inputs = .ok r.run.trees

theorem OrdinaryExchanges.native {p m} (sha : m.sha = Digest.sha) (unmodified : p.redpallas = none)
    (residual : ∀ {session q out} (r : OrdinaryReturn p session q out), r.NativeLaws m) :
    OrdinaryExchanges p m := by
  intro session q out r
  have fields := r.configured.nativeFields unmodified
  have law := residual r
  refine ⟨?_,law.header,?_,law.trees⟩
  · rw [sha,fields.1]
    exact Digest.truth Digest.sha q.input.job
  · rw [fields.2]
    exact law.observations

theorem Individual.fact {m q out} {r : Individual q out} (law : Individual.Laws m r)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) : LivePath.ReadyFact m paid out := by
  have ex := r.stages.execution law.hashes (fun _ => law.trees)
  refine ⟨by simp [r.deterministic, Assurance.individual], fun _ => ?_⟩
  exact Selection.staged_step_exact ex.domain ex.prepared ex.checked law.header ex.result
    (fun prior => ⟨_,_,_,_,_,_,_, ex.sound prior law.header law.observations⟩)

/-- The collecting adapter for the no-injection selector, including the
per-command horizon and the mode-selecting validation worker. -/
def selectedValidators (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (traces : IO.Ref (Array Json)) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (book : Selection.Book) (budget : Nat) : Selection.Validators IO :=
  NU8Selection.validators old p traces id (fun _ => none) memo (book.current.generation + budget)
    NU8Acceptance.attemptSelected

theorem selected_modern {old p traces memo book budget session q out s t}
    (ran : (selectedValidators old p traces memo book budget).modern session q s = .ok (.ok out) t) :
    ∃ u, selectedAttempt p session traces q s = .ok (.ok out) u := by
  unfold selectedValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    unfold NU8Selection.withTree at ran
    cases configured : p.sapling.supervision with
    | none => simp only [configured] at ran; cases ran
    | some monitor =>
      simp only [configured] at ran
      obtain ⟨_,u,entered,after⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ret⟩ := returned_bind after
      exact ⟨u,(EST.Out.ok.inj ret).1 ▸ entered⟩

end Zcash.Runtime.NU8BatchPublication
