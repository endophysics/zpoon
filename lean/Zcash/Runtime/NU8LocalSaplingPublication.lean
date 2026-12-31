module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Experimental.NU8.Acceptance.SaplingLocal
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ProtocolPedersenIO
import all Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenIO
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8LocalSaplingProofs
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local
public import Zcash.Runtime.NU8PedersenHistorical

public section
namespace Zcash.Runtime.NU8LocalSapling

open Lean Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Validation.Historical Zcash.Runtime.Historical ShieldedState
open NU8RedJubjub (productionAttempt productionAttemptRecord productionValidators configuredHeader HeaderLaw)
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The selected ordinary collector, whether serial or pooled. The same
    gate serves both and only residual Action packets reach the provider. -/
def collector (p : NU8Acceptance.Providers) (session : Nat) (log : NU8Acceptance.Log)
    (observe : NU8RedJubjub.Observers) (trace : Trace) (keys : SaplingGroth16.Keys) :
    Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers) :=
  match p.workers with
  | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
      bundles := run session none observe keys trace} p session log
  | some workers => fun c plan =>
      NU8Acceptance.schedule p session workers log c plan none (some (keys,observe,trace))

theorem collector_ordered {p session log observe trace keys c plan s r t}
    (ran : collector p session log observe trace keys c plan s = .ok (.ok r) t) :
    Collected keys session plan (MixedShielded.jobs plan).zipIdx r.shielded := by
  unfold collector at ran
  cases h : p.workers with
  | none =>
    simp only [h] at ran
    obtain ⟨_,_,_,_,_,evidence⟩ := (NU8RedJubjub.collectWith_reached ran).1 r rfl
    exact collected evidence
  | some width =>
    simp only [h,NU8Acceptance.schedule] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨pool,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,body,_⟩ := NU8RedJubjub.after_cleanup ran
    obtain ⟨_,_,_,_,_,evidence⟩ := (NU8RedJubjub.collectWith_reached body).1 r rfl
    exact collected (session := session) (pool := some pool) (keys := keys) (observe := observe) evidence

/-- The selected compression exchange and this attempt's Sapling log. -/
@[expose] def configuredSapling (p : NU8Acceptance.Providers) (log : IO.Ref (Array Json)) :
    SaplingExchange IO :=
  if p.localPedersen then ProtocolPedersen.sapling (NU8ProtocolPedersen.observe log)
  else SaplingTree.exchange p.sapling (some log)

/-- The selected compression exchange and this attempt's Action log. -/
@[expose] def configuredAction (p : NU8Acceptance.Providers) (log : IO.Ref (Array Json)) :
    ActionExchange IO :=
  if p.localSinsemilla then ProtocolSinsemilla.action (NU8ProtocolSinsemilla.observe log)
  else p.action.exchange (some log)

/-- Both provider allocations in the same attempt, in worker order. -/
@[expose] def TreeJob (p : NU8Acceptance.Providers) (job : Nat) : Prop :=
  ∃ start middle done, p.sapling.allocateJob start = .ok (.ok job) middle ∧
    p.action.allocateJob middle = .ok (.ok job) done

/-- The very backend and stages that returned the ticket. This is proof
readback, not execution of another validator or substitution of a backend. -/
structure Entered (p : NU8Acceptance.Providers) (session : Nat) (keys : SaplingGroth16.Keys)
    (q : Scope) (out : Ready q) where private mk ::
  backend : Backend IO
  log : NU8Acceptance.Log
  saplingLog : IO.Ref (Array Json)
  actionLog : IO.Ref (Array Json)
  observe : NU8RedJubjub.Observers
  trace : Trace
  header : backend.header = configuredHeader p.headerMode p.headerCommand p.headerDeadline session log.fields
  hashes : backend.send = Digest.send Digest.sha
  build : backend.build = p.scripts.pq.identity
  collect : backend.collect = collector p session log observe trace keys
  sapling : backend.sapling = configuredSapling p saplingLog
  action : backend.action = configuredAction p actionLog
  treeJob : TreeJob p backend.treeJob
  returned : Returned (validateM backend q) (.ok out)
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  reply : Header.Reply
  authorized : Authorized
  trees : TreesAt
  mmr : MMR
  execution : ObservedValidation backend q out candidate work answers reply authorized trees mmr

private theorem enteredResult {p session log observe trace keys aLog sLog} {b : Backend IO} {q out s t}
    (hashes : b.send = Digest.send Digest.sha)
    (build : b.build = p.scripts.pq.identity)
    (header : b.header = configuredHeader p.headerMode p.headerCommand p.headerDeadline session log.fields)
    (collects : b.collect = collector p session log observe trace keys)
    (saplingBase : b.sapling = SaplingTree.exchange p.sapling (some sLog))
    (actionBase : b.action = p.action.exchange (some aLog))
    (allocated : TreeJob p b.treeJob)
    (ran : (let selected := if p.localPedersen then
              ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
            let selected := if p.localSinsemilla then
              ProtocolSinsemilla.withLocalTree selected (NU8ProtocolSinsemilla.observe aLog) else selected
            let run := validateM selected q
            if p.localPedersen then ProtocolPedersen.withProfile q run else run) s = .ok (.ok out) t) :
    Nonempty (Entered p session keys q out) := by
  let saplingSelected := if p.localPedersen then ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
  let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree saplingSelected
    (NU8ProtocolSinsemilla.observe aLog) else saplingSelected
  change (if p.localPedersen then ProtocolPedersen.withProfile q (validateM selected q)
    else validateM selected q) s = .ok (.ok out) t at ran
  have succeeded : validateM selected q s = .ok (.ok out) t := by
    cases h : p.localPedersen with
    | false => simpa only [h,Bool.false_eq_true,↓reduceIte] using ran
    | true =>
      simp only [h,↓reduceIte,ProtocolPedersen.withProfile] at ran
      split at ran
      · exact ran
      · split at ran <;> cases ran
  have fields : selected.send = b.send ∧ selected.collect = b.collect ∧ selected.build = b.build ∧
      selected.header = b.header := by
    refine ⟨?_,?_,?_,?_⟩ <;> cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [selected,saplingSelected,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl
  have sapling : selected.sapling = configuredSapling p sLog := by
    cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [selected,saplingSelected,hp,ha,configuredSapling,Bool.false_eq_true,↓reduceIte] <;>
      first | exact saplingBase | rfl
  have action : selected.action = configuredAction p aLog := by
    cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [selected,saplingSelected,hp,ha,configuredAction,Bool.false_eq_true,↓reduceIte] <;>
      first | exact actionBase | rfl
  have treeJob : selected.treeJob = b.treeJob := by
    cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [selected,saplingSelected,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl
  obtain ⟨c,w,r,reply,auth,trees,mmr,execution⟩ := validateIO_steps succeeded
  exact ⟨⟨selected,log,sLog,aLog,observe,trace,fields.2.2.2.trans header,fields.1.trans hashes,
    fields.2.2.1.trans build,fields.2.1.trans collects,sapling,action,by rw [treeJob]; exact allocated,
    ⟨s,t,succeeded⟩,c,w,r,reply,auth,trees,mmr,execution⟩⟩

/-- Successful production attempts in `--local-sapling` mode entry-read
    the validator using the configured in-process checker. -/
theorem attempt_entered_record {p session traces record q out s t} (localMode : p.localSapling = some keys)
    (returned : productionAttemptRecord p session traces record q s = .ok (.ok out) t) :
    Nonempty (Entered p session keys q out) := by
  unfold productionAttemptRecord NU8Acceptance.attemptWithAction at returned
  have compareOff : p.localRedJubjub = false := by
    cases mode : p.localRedJubjub with
    | false => rfl
    | true =>
      simp only [mode,localMode,Option.isSome,Bool.true_and,↓reduceIte] at returned
      cases returned
  simp only [compareOff,localMode,Option.isSome,Bool.false_and,Bool.false_eq_true,↓reduceIte] at returned
  obtain ⟨job,middle,saplingJob,go⟩ := returned_bind returned
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,done,actionJob,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        have allocated : TreeJob p job := ⟨s,middle,done,saplingJob,beq_iff_eq.mp pairedOk ▸ actionJob⟩
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨saplingOps,_,_,go⟩ := returned_bind go
        obtain ⟨localTrace,_,_,go⟩ := returned_bind go
        obtain ⟨actionOps,_,_,go⟩ := returned_bind go
        let observe : NU8RedJubjub.Observers :=
          ⟨fun rows => unless rows.isEmpty do saplingOps.modify (· ++ rows.toArray.map NU8RedJubjub.render),
           if p.localSinsemilla || p.redpallas.isSome then some (fun rows =>
             unless rows.isEmpty do actionOps.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩
        simp only [Bool.false_or,↓reduceIte] at go
        obtain ⟨result,_,ran,rest⟩ := returned_bind go
        cases localAction : p.localSinsemilla <;> cases pallas : p.redpallas <;>
          simp only [localAction,pallas,Bool.or_false,Bool.or_true,Bool.false_eq_true,↓reduceIte] at rest
        all_goals
          first
          | have noAction : p.localSinsemilla = false ∧ p.redpallas = none := ⟨localAction,pallas⟩
            clear noAction
          | obtain ⟨_,_,_,rest⟩ := returned_bind rest
            obtain ⟨_,_,_,rest⟩ := returned_bind rest
          replace rest := NU8RedJubjub.skipPure rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- read the local observations
          replace rest := NU8RedJubjub.skipPure rest
          cases result
          case' error => obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
          all_goals
            replace rest := NU8RedJubjub.skipPure rest
            obtain ⟨_,_,_,rest⟩ := returned_bind rest -- structured observations
            cases record
            case' none => obtain ⟨_,_,_,rest⟩ := returned_bind rest
            all_goals
              obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
              cases rest
          all_goals
            simp only [id_eq] at ran
            refine enteredResult (p := p) (session := session) (log := log) (observe := observe)
              (trace := localTrace) (keys := keys) rfl rfl rfl ?_ rfl rfl allocated
              (NU8RedJubjub.catch_success ran)
            unfold collector
            simp only [observe]
            cases p.workers <;> rfl
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

theorem attempt_entered {p session traces q out s t} (localMode : p.localSapling = some keys)
    (returned : productionAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (Entered p session keys q out) :=
  attempt_entered_record (record := none) (traces := traces) localMode returned

/-- The provider boundary contains only native residual receipt truth,
    never the shape of the native subset and never a Sapling verdict. -/
structure Residual (m : Acceptance.Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan)
    (r : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build r.scripts r.old
  calls : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → e.local? = none →
    j.pool ≠ .sapling → ∀ receipt : Authorization.Shielded.Receipt,
    receipt ∈ e.receipts → receipt.accepted = true → m.shielded.meaning j receipt.call
  binding : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → j.pool ≠ .sapling →
    j.BindingFold m.group e
  encoding : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → j.pool ≠ .sapling →
    MixedShielded.association j e = true → e.receipts.all Authorization.Shielded.Receipt.accepted = true →
    j.EphemeralMeaning
  recovery : Economics.truthful m.recovery r.recovery

private theorem saplingStructures {j : MixedShielded.Job} {group e} (pool : j.pool = .sapling) :
    j.BindingFold group e ∧ j.EphemeralMeaning := by
  cases j with
  | old r q => cases q <;> first | exact ⟨trivial,trivial⟩ | contradiction
  | modern j =>
    cases h : j.bundle with
    | sapling b => simp [MixedShielded.Job.BindingFold,MixedShielded.Job.KeyFold,MixedShielded.Job.EphemeralMeaning,h]
    | protocol b => cases hp : b.pool <;> simp [MixedShielded.Job.pool,h,hp] at pool

/-- The returned ticket fixes the inputs and results of both exchanges. No
law about a separate run on a different candidate or plan is required. -/
structure Exchanges (m : Acceptance.Meaning) (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) : Prop where
  sha : m.sha = Digest.sha
  header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  trees : ∀ session q out (a : Entered p session keys q out),
    Trees.construct m.pedersen m.sinsemilla a.work.effects.inputs = .ok a.trees
  collected : ∀ session q out (a : Entered p session keys q out),
    Residual m a.backend.build a.work.plan a.answers

/-- An external Sapling reply supplies just the compressed node after the
staged checker has associated the reply with the exact request. -/
@[expose] def SaplingTruth (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (send : SaplingExchange IO) : Prop :=
  ∀ req replies node, Returned (send req) (.ok replies) →
    SaplingTreeStaged.checkReply req replies = .ok node →
    Zcash.Pools.Sapling.NoteTree.combine pedersen req.call.level req.call.left req.call.right = node

/-- Only the enabled external exchanges need primitive reply laws. Local
exchanges instead fix the corresponding meaning to the protocol primitive. -/
structure ConfiguredTrees (m : Acceptance.Meaning) (p : NU8Acceptance.Providers) : Prop where
  nativeSapling : p.localPedersen = false → ∀ log, SaplingTruth m.pedersen (SaplingTree.exchange p.sapling (some log))
  localSapling : p.localPedersen = true → m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree
  nativeAction : p.localSinsemilla = false → ∀ log, ProtocolPedersen.ActionTruth m.sinsemilla
    (p.action.exchange (some log))
  localAction : p.localSinsemilla = true → m.sinsemilla = Zcash.Primitives.Sinsemilla.tree

private theorem configuredSapling_truth {m p} (laws : ConfiguredTrees m p) (log : IO.Ref (Array Json)) :
    SaplingTruth m.pedersen (configuredSapling p log) := by
  cases mode : p.localPedersen with
  | false => simpa only [configuredSapling,mode,Bool.false_eq_true,↓reduceIte] using laws.nativeSapling mode log
  | true =>
    simp only [configuredSapling,mode,↓reduceIte,laws.localSapling mode]
    intro req replies node returned checked
    have same := ProtocolPedersen.sapling_returned returned
    rw [ConcretePedersen.exchange_eq,SaplingTreeStaged.idealExchange] at same
    cases same
    simpa [SaplingTreeStaged.checkReply] using checked

private theorem configuredAction_truth {m p} (laws : ConfiguredTrees m p) (log : IO.Ref (Array Json)) :
    ProtocolPedersen.ActionTruth m.sinsemilla (configuredAction p log) := by
  cases mode : p.localSinsemilla with
  | false => simpa only [configuredAction,mode,Bool.false_eq_true,↓reduceIte] using laws.nativeAction mode log
  | true =>
    simp only [configuredAction,mode,↓reduceIte,laws.localAction mode]
    exact ProtocolPedersen.concreteAction (NU8ProtocolSinsemilla.observe log)

private theorem saplingRun {pedersen send context} {program : SaplingTreeStaged.Program α} {result : α}
    (truth : SaplingTruth pedersen send)
    (ran : Returned (SaplingTreeStaged.run send context program) (.ok result)) :
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) program = result := by
  refine ProtocolPedersen.runIO ?_ ran
  intro round call node step
  obtain ⟨s,t,step⟩ := step
  unfold SaplingTreeStaged.resolve at step
  cases check : SaplingTreeStaged.checkRequest context round call with
  | error e => simp only [check] at step; cases step
  | ok request =>
    simp only [check] at step
    obtain ⟨reply,u,sent,tail⟩ := returned_bind step
    cases reply with
    | error => cases tail
    | ok replies =>
      have site : request.call = call := by
        unfold SaplingTreeStaged.checkRequest at check
        split at check <;> cases check
        rfl
      rw [← site]
      exact truth request replies node ⟨s,u,sent⟩ (EST.Out.ok.inj tail).1

theorem ConfiguredTrees.reached {m p session keys q out} (laws : ConfiguredTrees m p)
    (a : Entered p session keys q out) : Trees.construct m.pedersen m.sinsemilla a.work.effects.inputs = .ok a.trees := by
  have built := a.execution.built
  rw [a.sapling,a.action] at built
  obtain ⟨s,t,ran⟩ := built
  obtain ⟨sr,u,first,tail⟩ := returned_bind ran
  cases sr with
  | error => cases tail
  | ok sr =>
    cases sr with
    | error => cases tail
    | ok sapling =>
      obtain ⟨ar,v,second,tail⟩ := returned_bind tail
      cases ar with
      | error => cases tail
      | ok ar =>
        cases ar with
        | error => cases tail
        | ok pair =>
          obtain ⟨orchard,ironwood⟩ := pair
          have sa := saplingRun (configuredSapling_truth laws a.saplingLog) ⟨s,u,first⟩
          have ac := ProtocolPedersen.actionRun (configuredAction_truth laws a.actionLog) ⟨u,v,second⟩
          have eq := Except.ok.inj (EST.Out.ok.inj tail).1
          simp only [Trees.construct,sa,ac,bind,Except.bind,pure,Except.pure,eq]

/-- Residual truth for the configured serial or pooled collector. No
Sapling verdict or native subset shape is assumed. -/
@[expose] def CollectorLaw (m : Acceptance.Meaning) (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) : Prop :=
  ∀ session log observe trace c plan r, Returned (collector p session log observe trace keys c plan) (.ok r) →
    Residual m p.scripts.pq.identity plan r

theorem Exchanges.ofConfigured {m p keys} (sha : m.sha = Digest.sha)
    (header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline)
    (trees : ConfiguredTrees m p) (collected : CollectorLaw m p keys) : Exchanges m p keys := by
  refine ⟨sha,header,fun _ _ _ a => trees.reached a,?_⟩
  intro session q out a
  rw [a.build]
  exact collected session a.log a.observe a.trace a.candidate a.work.plan a.answers
    (a.collect ▸ a.execution.collected)

private theorem Entered.header_sound {p session keys q out} {m : Acceptance.Meaning} (a : Entered p session keys q out)
    (law : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline) :
    ∀ owner, a.reply = .result owner true → m.equihash owner := by
  intro owner positive
  have planned := a.execution.plan
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at planned
  obtain ⟨h,checked,_⟩ := planned
  have same : owner = Header.request q a.candidate.prepared.block := by
    by_contra foreign
    change (match Header.prepare q a.candidate.prepared.block with
      | .error f => Except.error f
      | .ok r => Header.complete (Header.request q a.candidate.prepared.block) r a.reply) = .ok h at checked
    cases entered : Header.prepare q a.candidate.prepared.block with
    | error => rw [entered] at checked; cases checked
    | ok => simp [entered,positive,Header.complete,foreign] at checked
  subst owner
  exact law session a.log.fields _ (positive ▸ a.header ▸ a.execution.observedHeader)

private theorem Entered.residual {p session keys q out m} (a : Entered p session keys q out)
    (boundary : Residual m a.backend.build a.work.plan a.answers) :
    SaplingLocal.Residual m a.backend.build a.work.plan a.answers := by
  obtain ⟨_,_,executed⟩ := show Returned
    (collector p session a.log a.observe a.trace keys a.candidate a.work.plan) (.ok a.answers) from
      a.collect ▸ a.execution.collected
  have ordered := collector_ordered executed
  refine ⟨boundary.transparent,?_,?_,?_,boundary.recovery⟩
  · intro i j e job reply native
    have other : j.pool ≠ .sapling := by
      intro sapling
      have indexed : (MixedShielded.jobs a.work.plan).zipIdx[i]? = some (j,i) := by
        simp [List.getElem?_zipIdx,job]
      obtain ⟨localEvidence,rfl,_⟩ := (ordered.at indexed reply) sapling
      cases native
    exact ⟨other,boundary.calls i j e job reply native other⟩
  · intro i j e job reply
    by_cases sapling : j.pool = .sapling
    · exact (saplingStructures sapling).1
    · exact boundary.binding i j e job reply sapling
  · intro i j e job reply associated accepted
    by_cases sapling : j.pool = .sapling
    · exact (saplingStructures (group := m.group) (e := e) sapling).2
    · exact boundary.encoding i j e job reply sapling associated accepted

theorem Entered.installed {p session keys q out m} (a : Entered p session keys q out)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before) (laws : Exchanges m p keys) :
    SaplingLocal.Installed keys m q out := by
  have hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job a.backend.send) := by
    rw [laws.sha,a.hashes]
    exact Digest.truth Digest.sha q.input.job
  have exec := a.execution.execution hashes (fun _ => laws.trees session q out a)
  have obs := a.residual (laws.collected session q out a)
  have done := (authorized_exact a.execution.authorized).2.1
  have locals : out.localSapling = a.answers.shielded.filterMap MixedShielded.Evidence.local? := by
    rw [a.execution.locals]
    have checked := a.execution.authorized
    unfold Acceptance.authorize Acceptance.authorizeWith at checked
    simp only [bind_ok,map_ok,pure_ok] at checked
    obtain ⟨_,_,⟨⟩,_,_,_,same⟩ := checked
    exact (congrArg Authorized.localSapling same).symm
  have boundary : Evidence (SaplingLocal.meaning keys m) a.backend.build a.work.plan a.answers :=
    ⟨obs.transparent,SaplingLocal.residualMeaning (MixedShielded.finish_owners done) obs.calls,
      obs.binding,obs.encoding,obs.recovery⟩
  exact ⟨_,_,_,_,_,_,_,Execution.sound exec prior (a.header_sound laws.header) boundary,
    SaplingLocal.used locals done obs.calls⟩

/-- The same production validator used for submission and publication has
    entered the local collector on the original modern edge. -/
theorem modern_entered {old p traces memo book budget session q ok}
    (localMode : p.localSapling = some keys)
    (ran : Returned ((productionValidators old p traces memo book budget).modern session q) (.ok ok)) :
    Nonempty (Entered p session keys q ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold NU8RedJubjub.productionValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    obtain ⟨_,_,ran⟩ := NU8RedJubjub.default_tree ran
    exact attempt_entered (p := {p with sapling := p.sapling}) localMode ran

open Zcash.Chain.Historical

inductive PublishedEdge (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) (v : Validators IO)
    (c : Controller) (x : Zcash.Experimental.NU8.Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (returned : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge p keys v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (returned : Returned (v.modern c.session (modernScope c x)) (.ok ok))
      (gate : Nonempty (Entered p c.session keys (modernScope c x) ok)) :
      PublishedEdge p keys v c x (extend c.active.image c.generation x.block.source ok)

/-- Read the actual newly published path, preserving its original retained
    cut, requests and physical generation. Each newly checked modern edge
    carries the producer consumed by `Entered.installed`. -/
theorem publication_entered {old p traces memo book budget key result s t}
    (localMode : p.localSapling = some keys)
    (ran : publishM (productionValidators old p traces memo book budget) book key s = .ok result t)
    (success : result.status = .published) :
    ∃ tip base next, nominate book = .ok tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => PublishedEdge p keys
        (productionValidators old p traces memo book budget) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
      result.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches result.book.current.active tip.path ∧ result.progress = (replacement book.current.active tip.path).length := by
  obtain ⟨tip,base,next,winning,owner,cut,replayed,installed,whole,count⟩ := publishIO ran success
  refine ⟨tip,base,next,winning,owner,cut,replayed.consequence ?_,installed,whole,count⟩
  intro c x ok edge
  generalize ok.image = reached at edge ⊢
  cases edge with
  | historical h lane checked => exact .historical h lane checked
  | modern h lane empty checked => exact .modern h lane empty checked (modern_entered localMode checked)

open SaplingLifecycle

theorem attempt_installed_record {m p session keys traces record q out}
    (mode : p.localSapling = some keys) (laws : Exchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (productionAttemptRecord p session traces record q) (.ok out)) :
    SaplingLocal.Installed keys m q out := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨entered⟩ := attempt_entered_record mode executed
  exact entered.installed prior laws

theorem attempt_installed {m p session keys traces q out}
    (mode : p.localSapling = some keys) (laws : Exchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (productionAttempt p session traces q) (.ok out)) :
    SaplingLocal.Installed keys m q out :=
  attempt_installed_record (record := none) (traces := traces) mode laws prior ran

/-- Native tree exchanges, local Sapling authorization. The actual fork
validator supplies both the historical local receipt inventory and the
modern worker readback. The activation premise is only fidelity of the
selected embedded parent, not a result about its successor or any sibling. -/
theorem publication_localReplay {m old p keys traces book budget key result}
    (mode : p.localSapling = some keys) (external : p.localPedersen = false)
    (actions : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree)
    (historical : NU8PedersenHistorical.Providers m.sha old)
    (trees : NU8PedersenHistorical.ExternalTrees old keys)
    (laws : Exchanges (ProtocolPedersen.meaning m) p keys)
    (ran : Returned (publishM (productionValidators old p traces none book budget) book key) result)
    (success : result.status = .published)
    (activation : ∀ {c x} (out : Ready (modernScope c x)), route c.active.image = .ok .activation →
      Returned ((productionValidators old p traces none book budget).modern c.session (modernScope c x)) (.ok out) →
      Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)))
        keys c.active.image.past →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (embed c.active.image.past.state))
    (totals : ∀ t ∈ eligible book, SourceTotal t.path.image.past (t.path.image.recent.map RetainedCore.Edge.source)
      (score t))
    (rewound : ∀ tip base, nominate book = .ok tip →
      rewind book.current.session book.current.generation book.current.active (handles book.current.active tip.path) =
        .ok base → LocalReplay (SaplingLocal.meaning keys m) keys base.image) :
    ∃ tip, Greatest (roster book) tip ∧ nominate book = .ok tip ∧ key = ticket book tip ∧
      Matches result.book.current.active tip.path ∧
      LocalReplay (SaplingLocal.meaning keys m) keys result.book.current.active.image := by
  refine publishIO_localReplay ran success ⟨?_, activation⟩ ?_ totals rewound
  · intro session c x ok returned
    have readback := NU8PedersenHistorical.observedLocalExternal historical external mode trees returned
    simpa only [Selection.primitives, ProtocolPedersen.meaning, SaplingLocal.meaning, actions] using readback
  · intro session q out returned
    obtain ⟨entered⟩ := modern_entered mode returned
    exact installedPreserves (out := out) fun prior => entered.installed prior laws

end Zcash.Runtime.NU8LocalSapling
