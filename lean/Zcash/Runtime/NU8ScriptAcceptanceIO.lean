module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedPallas
import all Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
import all Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
import all Zcash.Runtime.NU8LocalSaplingPublication
public import Zcash.Runtime.NU8LocalSaplingPublication
public import Zcash.Runtime.NU8RedJubjubAttempt

public section

namespace Zcash.Runtime.NU8ScriptAcceptanceIO

open Lean Zcash.Experimental.NU8 Acceptance Zcash.Experimental.NU8.ShieldedState
open NU8RedJubjub (productionAttempt productionAttemptRecord ordinaryCollect ordinary_script_checked)
open Zcash.Runtime.Historical

/-- The extra caller-supplied exchange hook is not part of this statement.
The optional RedPallas observer must be the production one, not an arbitrary
function capable of substituting a collector. -/
def ProductionObserver (p : NU8Acceptance.Providers) : Prop :=
  p.redpallas = none ∨ p.redpallas = some NU8RedPallas.observed

/-- Only collectors installed by `productionAttempt`. The RedPallas case
wraps the ordinary collector; it does not admit a caller-supplied backend. -/
inductive Collector where
  | ordinary (log : NU8Acceptance.Log)
  | redPallas (log : NU8Acceptance.Log) (capture : IO.Ref Json)
  | redJubjub (log : NU8Acceptance.Log) (observe : NU8RedJubjub.Observers)
  | localSapling (log : NU8Acceptance.Log) (observe : NU8RedJubjub.Observers)
      (trace : NU8LocalSapling.Trace) (keys : Zcash.Validation.Historical.SaplingGroth16.Keys)

@[expose] def Collector.log : Collector → NU8Acceptance.Log
  | .ordinary log | .redPallas log _ | .redJubjub log _ | .localSapling log .. => log

@[expose] def Collector.run (p : NU8Acceptance.Providers) (session : Nat) (source : Collector) :
    Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers) :=
  match source with
  | .ordinary log => ordinaryCollect p session log
  | .redPallas log capture => RedPallas.collect (NU8RedPallas.observe capture) (ordinaryCollect p session log)
  | .redJubjub log observe => NU8RedJubjub.configuredCollect p session log observe
  | .localSapling log observe trace keys => NU8LocalSapling.collector p session log observe trace keys

/-- The Script readback and the selected collector belong to the same
entered validation. Its exact candidate and plan were passed to that
collector and its returned answers were passed to `authorize`. -/
structure Checked (p : NU8Acceptance.Providers) (session : Nat) (q : Scope) (out : Ready q) where private mk ::
  backend : Backend IO
  collector : Collector
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  reply : Header.Reply
  auth : Authorized
  trees : TreesAt
  mmr : MMR
  execution : ObservedValidation backend q out candidate work answers reply auth trees mmr
  build : backend.build = p.scripts.pq.identity
  hashes : backend.send = Digest.send Digest.sha
  header : backend.header = NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline
    session collector.log.fields
  collects : backend.collect = collector.run p session
  validation : Returned (validateM backend q) (.ok out)
  scriptChecked : Transparent.scriptCheck p.scripts.legacy.script answers.scripts answers.old = true

theorem Checked.collector_returned {p session q out} (h : Checked p session q out) :
    Returned (h.collector.run p session h.candidate h.work.plan) (.ok h.answers) :=
  h.collects ▸ h.execution.collected

theorem Checked.header_returned {p session q out} (h : Checked p session q out) :
    Returned (NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline session h.collector.log.fields
      (Header.request q h.candidate.prepared.block)) h.reply :=
  h.header ▸ h.execution.observedHeader

private def SoundCollect (p : NU8Acceptance.Providers) (b : Backend IO) : Prop :=
  ∀ c plan r, Returned (b.collect c plan) (.ok r) →
    Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true

private theorem observed_collect {p b} (faithful : SoundCollect p b) (observe : List RedPallas.Observation → IO Unit) :
    SoundCollect p (RedPallas.withObserver observe b) := by
  intro c plan a returned
  obtain ⟨s,t,ran⟩ := returned
  change RedPallas.collect observe b.collect c plan s = .ok (.ok a) t at ran
  unfold RedPallas.collect at ran
  obtain ⟨r,w,received,ran⟩ := returned_bind ran
  cases r with
  | error e => cases ran
  | ok r =>
    obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
    cases verdict : (RedPallas.inspect plan r.shielded).result with
    | error e => simp only [verdict,Except.map] at ran; cases ran
    | ok u =>
      simp only [verdict,Except.map] at ran
      cases ran
      exact faithful _ _ _ ⟨s,w,received⟩

private theorem validated {p session b q out s t} {source : Collector} (build : b.build = p.scripts.pq.identity)
    (send : b.send = Digest.send Digest.sha)
    (header : b.header = NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline
      session source.log.fields)
    (collects : b.collect = source.run p session) (faithful : SoundCollect p b)
    (ran : (try
      if p.localPedersen then ProtocolPedersen.withProfile q (validateM b q) else validateM b q
      catch _ => pure (.error (.operational "native exchange"))) s = .ok (.ok out) t) :
    Nonempty (Checked p session q out) := by
  have run := NU8RedJubjub.catch_success ran
  have entered : validateM b q s = .ok (.ok out) t := by
    cases hp : p.localPedersen with
    | false => simpa only [hp,Bool.false_eq_true,↓reduceIte] using run
    | true =>
      simp only [hp,↓reduceIte,ProtocolPedersen.withProfile] at run
      split at run
      · exact run
      · split at run <;> cases run
  obtain ⟨c,w,r,reply,a,trees,mmr,observed⟩ := validateIO_steps entered
  exact ⟨⟨b,source,c,w,r,reply,a,trees,mmr,observed,build,send,header,collects,⟨s,t,entered⟩,
    faithful _ _ _ observed.collected⟩⟩

private theorem observed_result {log : NU8Acceptance.Log}
    {act : IO.Ref Json → IO (Except Failure (Ready q))} {s out t}
    (ran : (do
      let capture ← IO.mkRef (Json.arr #[])
      let result ← act capture
      let rows ← capture.get
      log.modify (("redpallas",rows) :: ·)
      pure result : IO _) s = .ok (.ok out) t) : ∃ ref u v, act ref u = .ok (.ok out) v := by
  obtain ⟨ref,u,_,go⟩ := returned_bind ran
  obtain ⟨r,v,run,go⟩ := returned_bind go
  obtain ⟨_,_,_,go⟩ := returned_bind go
  obtain ⟨_,_,_,go⟩ := returned_bind go
  cases go
  exact ⟨ref,u,v,run⟩

private theorem ordinary_run {p : NU8Acceptance.Providers} {session q out s t}
    {b : Backend IO} {log : NU8Acceptance.Log} {sLog aLog} (mode : ProductionObserver p)
    (build : b.build = p.scripts.pq.identity) (send : b.send = Digest.send Digest.sha)
    (header : b.header = NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline session log.fields)
    (collects : b.collect = ordinaryCollect p session log) (sound : SoundCollect p b)
    (ran : (let selected := if p.localPedersen then
                ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
            let run (validate : IO (Except Failure (Ready q))) := do
              try if p.localPedersen then ProtocolPedersen.withProfile q validate else validate
              catch _ => pure (.error (.operational "native exchange"))
            let observed (validate : IO.Ref Json → IO (Except Failure (Ready q))) : IO (Except Failure (Ready q)) := do
              let observations ← IO.mkRef (Json.arr #[])
              let result ← run (validate observations)
              let rows ← observations.get
              log.modify (("redpallas", rows) :: ·)
              pure result
            if NU8Acceptance.gateBeforeRecovery p then
              let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree selected
                (NU8ProtocolSinsemilla.observe aLog) else selected
              run (validateM selected q)
            else if p.localSinsemilla then
              observed (fun log => ProtocolSinsemilla.validateM selected q
                (NU8ProtocolSinsemilla.observe aLog) (NU8RedPallas.observe log))
            else match p.redpallas with
              | none => run (validateM selected q)
              | some check => observed (fun log => validateM (check log selected) q)) s = .ok (.ok out) t) :
    Nonempty (Checked p session q out) := by
  dsimp only at ran
  let selected := if p.localPedersen then ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
  have fields : selected.build = p.scripts.pq.identity ∧ selected.send = Digest.send Digest.sha ∧
      selected.header = NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline session log.fields ∧
      selected.collect = ordinaryCollect p session log ∧ SoundCollect p selected := by
    cases hp : p.localPedersen <;>
      simpa only [selected,hp,Bool.false_eq_true,↓reduceIte,ProtocolPedersen.withLocalTree,SoundCollect]
        using And.intro build (And.intro send (And.intro header (And.intro collects sound)))
  split at ran
  · let action := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree selected
        (NU8ProtocolSinsemilla.observe aLog) else selected
    have keeps : action.build = p.scripts.pq.identity ∧ action.send = Digest.send Digest.sha ∧
        action.header = NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline session log.fields ∧
        action.collect = ordinaryCollect p session log ∧ SoundCollect p action := by
      cases h : p.localSinsemilla <;>
        simpa only [action,h,Bool.false_eq_true,↓reduceIte,ProtocolSinsemilla.withLocalTree,SoundCollect] using fields
    exact validated (source := .ordinary log) keeps.1 keeps.2.1 keeps.2.2.1 keeps.2.2.2.1 keeps.2.2.2.2 ran
  · split at ran
    · obtain ⟨ref,_,_,run⟩ := observed_result ran
      exact validated (b := ProtocolSinsemilla.backend selected (NU8ProtocolSinsemilla.observe aLog)
        (NU8RedPallas.observe ref)) (source := .redPallas log ref) fields.1 fields.2.1 fields.2.2.1
        (congrArg (RedPallas.collect (NU8RedPallas.observe ref)) fields.2.2.2.1)
        (observed_collect fields.2.2.2.2 (NU8RedPallas.observe ref)) run
    · rcases mode with absent | pallas
      · rw [absent] at ran
        exact validated (source := .ordinary log) fields.1 fields.2.1 fields.2.2.1
          fields.2.2.2.1 fields.2.2.2.2 ran
      · rw [pallas] at ran
        obtain ⟨ref,_,_,run⟩ := observed_result ran
        exact validated (b := RedPallas.withObserver (NU8RedPallas.observe ref) selected)
          (source := .redPallas log ref) fields.1 fields.2.1 fields.2.2.1
          (congrArg (RedPallas.collect (NU8RedPallas.observe ref)) fields.2.2.2.1)
          (observed_collect fields.2.2.2.2 (NU8RedPallas.observe ref)) run

private theorem ordinary_attempt {p session traces record q out s t} (notJubjub : p.localRedJubjub = false)
    (nativeSapling : p.localSapling = none) (mode : ProductionObserver p)
    (returned : productionAttemptRecord p session traces record q s = .ok (.ok out) t) :
    Nonempty (Checked p session q out) := by
  unfold productionAttemptRecord NU8Acceptance.attemptWithAction at returned
  simp only [nativeSapling,Option.isSome,Bool.and_false,Bool.false_eq_true,↓reduceIte] at returned
  obtain ⟨job,_,_,go⟩ := returned_bind returned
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
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,start,_,go⟩ := returned_bind go
        let b : Backend IO :=
          { send := Digest.send Digest.sha
            header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session log.fields
            build := p.scripts.pq.identity
            collect := ordinaryCollect p session log
            sapling := SaplingTree.exchange p.sapling (some sLog)
            action := p.action.exchange (some aLog)
            treeJob := job
            milestone := fun step => stages.modify (·.push step)
            compare := fun h => do
              log.modify (("history",NU8Acceptance.mmrWire h) :: ·)
              pure (.ok none) }
        simp only [notJubjub,Bool.or_false,Bool.false_eq_true,↓reduceIte,id_eq] at go
        by_cases pre : NU8Acceptance.gateBeforeRecovery p = true <;> simp only [pre,↓reduceIte] at go
        case' neg =>
          by_cases tree : p.localSinsemilla = true <;> simp only [tree,↓reduceIte] at go
          case' neg =>
            rcases mode with absent | pallas <;>
              first | simp only [absent] at go | simp only [pallas] at go
        all_goals
          obtain ⟨result,stop,ran,rest⟩ := returned_bind go
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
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
            have mode' : ProductionObserver p := by
              first | exact mode | exact .inl absent | exact .inr pallas
            refine ordinary_run (b := b) (log := log) (sLog := sLog) (aLog := aLog)
              (s := start) (t := stop) mode' rfl rfl rfl rfl ?_ ?_
            · intro c plan a received
              obtain ⟨u,v,actual⟩ := received
              apply ordinary_script_checked (s := u) (t := v) (session := session) (log := log)
                (c := c) (plan := plan)
              exact actual
            · simpa only [b, ordinaryCollect, Bool.false_eq_true, ↓reduceIte, *, -ran] using! ran
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

/-- Invert the production checker that is installed in explicit retained
operations and in the modern side of greatest-work selection. Both bounded
parallel and serial collection, including combined local modes, return the
same transcript shape to the unchanged authorization and issuance stages. -/
theorem attempt_checked_record {p session traces record q out s t} (mode : ProductionObserver p)
    (returned : productionAttemptRecord p session traces record q s = .ok (.ok out) t) :
    Nonempty (Checked p session q out) := by
  cases localJubjub : p.localRedJubjub with
  | false =>
    cases selected : p.localSapling with
    | none => exact ordinary_attempt localJubjub selected mode returned
    | some keys =>
      obtain ⟨a⟩ := NU8LocalSapling.attempt_entered_record selected returned
      refine ⟨⟨a.backend,.localSapling a.log a.observe a.trace keys,a.candidate,a.work,a.answers,
        a.reply,a.authorized,a.trees,a.mmr,a.execution,a.build,a.hashes,a.header,a.collect,a.returned,?_⟩⟩
      have collected := a.execution.collected
      rw [a.collect] at collected
      obtain ⟨_,_,ran⟩ := collected
      unfold NU8LocalSapling.collector at ran
      cases workers : p.workers with
      | none =>
        simp only [workers] at ran
        exact NU8RedJubjub.collectWith_script_checked ran
      | some width =>
        simp only [workers] at ran
        exact NU8RedJubjub.scheduled_script_checked ran
  | true =>
    obtain ⟨a, selected⟩ := NU8RedJubjub.attempt_modes_record localJubjub returned
    obtain ⟨_,_,ran⟩ := selected.collector.2
    have header := a.header
    rw [selected.headerMode, selected.headerCommand, selected.headerDeadline, selected.headerSession] at header
    exact ⟨⟨a.backend,.redJubjub a.log a.observer,a.candidate,a.work,a.answers,a.reply,a.authorized,a.trees,a.mmr,
      a.execution,selected.build,a.hashes,header,selected.collector.1,selected.validation,
      NU8RedJubjub.configured_script_checked ran⟩⟩

theorem attempt_checked {p session traces q out s t} (mode : ProductionObserver p)
    (returned : productionAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (Checked p session q out) :=
  attempt_checked_record (record := none) (traces := traces) mode returned

end Zcash.Runtime.NU8ScriptAcceptanceIO
