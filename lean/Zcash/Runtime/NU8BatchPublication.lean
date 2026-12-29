module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
import Zcash.Runtime.NU8ProtocolPedersen
import all Zcash.Runtime.NU8RedJubjubCollector
public import Zcash.Experimental.NU8.Selection.BatchPublication
public import Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8RedJubjubAttempt

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Experimental.NU8.ShieldedState Zcash.Runtime.Historical
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

abbrev HeaderLaw := NU8RedJubjub.HeaderLaw
abbrev World := ST.Internal.Void IO.RealWorld

/-- Per-attempt allocations recovered from the worker, not inputs to a
second validation. Only the worker readback constructs this configuration. -/
structure Configuration where private mk ::
  job : Nat
  private saplingLog : IO.Ref (Array Json)
  private actionLog : IO.Ref (Array Json)
  private stages : IO.Ref (Array String)
  log : IO.Ref (List (String × Json))
  private saplingSignatures : IO.Ref (Array Json)
  private actionSignatures : IO.Ref (Array Json)
  limits : Parallel.Limits
  private lifetime : IO.Ref (Option NU8Acceptance.BatchLifetime)

private def Configuration.observe (c : Configuration) (p : NU8Acceptance.Providers) :
    NU8RedJubjub.Observers :=
  ⟨fun rows => unless rows.isEmpty do c.saplingSignatures.modify (· ++ rows.toArray.map NU8RedJubjub.render),
   if p.localSinsemilla || p.redpallas.isSome then some (fun rows =>
     unless rows.isEmpty do c.actionSignatures.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩

/-- Bind the underlying backend, the validator's session, and the collector
to the actual attempt's providers, allocations, and live owner. The worker
decomposition below checks this definition against the entered call. -/
def Configuration.backend (c : Configuration) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) : BatchBackend IO :=
  let observe := c.observe p
  let collect := if p.localRedJubjub then
    match p.workers with
    | none => NU8Acceptance.collectWith
        ⟨@NU8Transparent.collect,NU8RedJubjub.run session none observe,NU8Recovery.selected⟩ p session c.log
    | some workers => fun candidate plan => NU8Acceptance.schedule p session workers c.log candidate plan (some observe)
    else match p.workers with
      | none => NU8Acceptance.collect p session c.log
      | some workers => fun candidate plan => NU8Acceptance.schedule p session workers c.log candidate plan
  let base : Backend IO := {
    send := Digest.send Digest.sha,
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session c.log,
    build := p.scripts.pq.identity,
    collect,
    sapling := SaplingTree.exchange p.sapling (some c.saplingLog),
    action := p.action.exchange (some c.actionLog), treeJob := c.job,
    milestone := fun step => c.stages.modify (·.push step),
    compare := fun value => do
      c.log.modify (("history",NU8Acceptance.mmrWire value) :: ·)
      return .ok none }
  let sapling := if p.localPedersen then
    ProtocolPedersen.withLocalTree base (NU8ProtocolPedersen.observe c.saplingLog) else base
  let selected := if p.localSinsemilla then
    ProtocolSinsemilla.withLocalTree sapling (NU8ProtocolSinsemilla.observe c.actionLog) else sapling
  ⟨selected,session,NU8Acceptance.realization p,c.limits,NU8Acceptance.collectBatch p h c.log observe c.lifetime⟩

/-- The selected validation result, its actual configured backend, and the
successful claim of the hooks read by the worker immediately afterwards. -/
structure BatchReadback (p : NU8Acceptance.Providers) (session : Nat) (h : NU8BatchOwner.Handle)
    (q : Scope) (out : Ready q) where private mk ::
  configuration : Configuration
  entered : World
  validated : World
  claiming : World
  claimed : World
  private hooks : NU8Acceptance.BatchLifetime
  validation : validateBatchM (configuration.backend p session h) q entered = .ok (.ok out) validated
  private loaded : (configuration.lifetime.get : IO _) validated = .ok (some hooks) claiming
  private claim : hooks.claim claiming = .ok true claimed

abbrev BatchReadback.backend {p session h q out} (a : BatchReadback p session h q out) : BatchBackend IO :=
  a.configuration.backend p session h

theorem BatchReadback.returned {p session h q out} (a : BatchReadback p session h q out) :
    Returned (validateBatchM a.backend q) (.ok out) :=
  ⟨a.entered,a.validated,a.validation⟩

private def lifetimeHooks (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    NU8Acceptance.BatchLifetime :=
  ⟨NU8BatchOwner.claim h live,NU8BatchOwner.retire h live⟩

/-- The collector writes these hooks for the token returned by the real
owner's `begin` call. -/
def Configuration.HooksWritten (c : Configuration) (h : NU8BatchOwner.Handle)
    (live : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (c.lifetime.set (some (lifetimeHooks h live)) : IO Unit) s = .ok () t

/-- The boundary for adequacy of the private lifetime reference: loading
the hooks yields those of this exact token and owner. -/
def Configuration.HooksRead (c : Configuration) (h : NU8BatchOwner.Handle)
    (live : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (c.lifetime.get : IO _) s = .ok (some (lifetimeHooks h live)) t

theorem BatchReadback.owner_claim {p session h q out plan} (a : BatchReadback p session h q out)
    (live : NU8BatchOwner.Token plan) (read : a.configuration.HooksRead h live a.validated a.claiming) :
    NU8BatchOwner.claim h live a.claiming = .ok true a.claimed := by
  unfold Configuration.HooksRead at read
  have same := Option.some.inj (EST.Out.ok.inj (read.symm.trans a.loaded)).1
  simpa only [← same,lifetimeHooks] using a.claim

/-- In particular, even before interpreting the reference, the worker
returned only after the actual loaded claim action returned true. -/
theorem BatchReadback.claim_returned {p session h q out} (a : BatchReadback p session h q out) :
    ∃ call : IO Bool, call a.claiming = .ok true a.claimed :=
  ⟨a.hooks.claim,a.claim⟩

theorem BatchReadback.session_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.session = session := by
  rfl

theorem BatchReadback.header_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.header =
      NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.configuration.log := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem BatchReadback.hash_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.send = Digest.send Digest.sha := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem BatchReadback.build_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.build = p.scripts.pq.identity := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem checked_attempt {p session traces h q out}
    (ok : Returned (NU8Acceptance.attemptUsing p session traces id (some h) q) (.ok out)) :
    Nonempty (BatchReadback p session h q out) := by
  obtain ⟨s,t,ran⟩ := ok
  unfold NU8Acceptance.attemptUsing at ran
  dsimp only at ran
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
        obtain ⟨sapling,_,_,go⟩ := returned_bind go
        obtain ⟨action,_,_,go⟩ := returned_bind go
        obtain ⟨stages,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨saplingSignatures,_,_,go⟩ := returned_bind go
        obtain ⟨actionSignatures,_,_,go⟩ := returned_bind go
        obtain ⟨limits,_,_,go⟩ := returned_bind go
        obtain ⟨lifetime,u,_,go⟩ := returned_bind go
        let config : Configuration := ⟨job,sapling,action,stages,log,saplingSignatures,actionSignatures,
          limits,lifetime⟩
        obtain ⟨terminal,w,claim,tail⟩ := returned_bind go
        have installed : EarlyReturn.runK terminal id id = .ok out := by
          cases terminal with
          | error returned => exact (EST.Out.ok.inj tail).1
          | ok checked =>
            simp only [EarlyReturn.runK] at tail
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- batch budget
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- write the observations
            obtain ⟨result,_,raw,tail⟩ := returned_bind tail
            have same : checked = result := (EST.Out.ok.inj raw).1
            subst result
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- attempt log
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- stages
            cases checked with
            | error f =>
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- close after refusal
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- failure details
              obtain ⟨_,_,_,last⟩ := returned_bind tail -- report failure
              cases last
            | ok ready =>
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- success details
              obtain ⟨_,_,_,last⟩ := returned_bind tail -- report success
              exact (EST.Out.ok.inj last).1
        obtain ⟨s,t,claim⟩ := NU8PedersenHistorical.finallyReturn ⟨u,w,claim⟩
        obtain ⟨candidate,validatedWorld,ran,claim⟩ := returned_bind claim
        cases candidate with
        | error f =>
          rw [← (EST.Out.ok.inj claim).1] at installed
          cases installed
        | ok ready =>
          obtain ⟨hooks,u,loaded,claim⟩ := returned_bind claim
          cases hooks with
          | none =>
            rw [← (EST.Out.ok.inj claim).1] at installed
            cases installed
          | some owner =>
            obtain ⟨claimed,v,claimedCall,claim⟩ := returned_bind claim
            cases claimed with
            | false =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              cases installed
            | true =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              have identical : ready = out := Except.ok.inj installed
              subst ready
              have validated := NU8RedJubjub.catch_success ran
              change (if p.localPedersen then ProtocolPedersen.withProfile q
                (validateBatchM (config.backend p session h) q)
                else validateBatchM (config.backend p session h) q) s = .ok (.ok out) validatedWorld at validated
              refine ⟨⟨config,s,validatedWorld,u,v,owner,?_,loaded,claimedCall⟩⟩
              split at validated
              · unfold ProtocolPedersen.withProfile at validated
                split at validated
                · exact validated
                · split at validated <;> cases validated
              · exact validated
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

def selectedAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attemptSelected p session traces id

def ordinaryAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attempt p session traces id

/-- This is the entered opt-in arm of `selectedAttempt`, not a second
implementation or a worker available without a live owner. -/
def batchAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (h : NU8BatchOwner.Handle) : Retained.Checker IO := NU8Acceptance.attemptUsing p session traces id (some h)

theorem batch_returned {p session traces h q out}
    (ok : Returned (batchAttempt p session traces h q) (.ok out)) :
    Nonempty (BatchReadback p session h q out) :=
  checked_attempt ok

/-- The plan, header, typed answers and state construction reached by the
configured backend that actually validated the child. -/
structure Reached {p session h q out} (run : BatchReadback p session h q out) where
  candidate : Economics.Candidate
  work : Work
  reply : Header.Reply
  authorized : Authorized
  trees : TreesAt
  history : MMR
  answers : Batch.Answers (Parallel.Plan.ofPrepared session run.backend.realization
    run.backend.limits candidate work.plan)
  stages : ObservedStages run.backend.ordinary q out candidate work reply authorized trees history
  collected : Returned (run.backend.collect _) (.ok answers)
  authorization : authorizeBatch run.backend.ordinary.build _ answers = .ok authorized
  assurance : out.assurance = ⟨answers.entries,answers.audited,answers.entries_positive⟩

theorem BatchReadback.reached {p session h q out} (a : BatchReadback p session h q out) :
    Nonempty (Reached a) := by
  obtain ⟨c,w,reply,auth,trees,history,r,stages,collected,authorization,assurance⟩ :=
    validateBatchIO_steps a.returned
  exact ⟨⟨c,w,reply,auth,trees,history,r,stages,collected,authorization,assurance⟩⟩

private theorem withTransparent_returned {engine p session log candidate α}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {value}
    (ran : Returned (NU8Acceptance.withTransparent engine p session log candidate next) (.ok value)) :
    ∃ t, Returned (next t) (.ok value) := by
  obtain ⟨s,t,ran⟩ := ran
  suffices all : NU8RedJubjub.Returns (NU8Acceptance.withTransparent engine p session log candidate next) s
      (fun result => result = .ok value → ∃ t, Returned (next t) (.ok value)) from all _ _ ran rfl
  unfold NU8Acceptance.withTransparent
  dsimp only
  split
  · refine NU8RedJubjub.bindIO ?_; intro _ _
    refine NU8RedJubjub.bindIO ?_; intro _ _
    refine NU8RedJubjub.bindIO ?_; intro a _
    cases a with
    | error e =>
      cases e
      case' oldResource => refine NU8RedJubjub.bindIO ?_; intro _ _
      all_goals exact NU8RedJubjub.ret (fun no => nomatch no)
    | ok observed =>
      dsimp only
      split
      case' isFalse => refine NU8RedJubjub.bindIO ?_; intro _ _
      all_goals
        refine NU8RedJubjub.bindIO ?_; intro _ _
        refine NU8RedJubjub.bindIO ?_; intro _ _
        split
        · exact NU8RedJubjub.ret (fun no => nomatch no)
        · intro result w returned rfl
          exact ⟨_,_,w,returned⟩
  · exact NU8RedJubjub.ret (fun no => nomatch no)

/-- The reached wire call returned the shielded answers used by authorization.
The owner token used by this call is the one the collector installed for
the worker's final claim. The world indices retain ordering of begin, hook
installation and collection without assuming an IO.Ref or mutex model. -/
structure WireReached (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (config : Configuration)
    (plan : Parallel.Plan) (rows : List (Batch.Reply plan)) where
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  full : NU8BatchWire.ExtraCheck
  residual : NU8BatchWire.ExtraCheck
  beginAt : World
  installAt : World
  wireAt : World
  wireDone : World
  began : NU8BatchOwner.begin h plan beginAt = .ok live installAt
  installed : config.HooksWritten h live installAt wireAt
  answered : NU8BatchWire.run h live limits p.shielded trace full residual wireAt = .ok (.ok rows) wireDone

private theorem collected_wire {p h config plan r}
    (ok : Returned (NU8Acceptance.collectBatch p h config.log (config.observe p) config.lifetime plan)
      (.ok r)) : Nonempty (WireReached p h config plan r.shielded) := by
  unfold NU8Acceptance.collectBatch at ok
  dsimp only at ok
  split at ok
  case' h_2 =>
    obtain ⟨s,t,ok⟩ := ok
    obtain ⟨_,u,_,afterPool⟩ := returned_bind ok
    replace ok := NU8PedersenHistorical.finallyReturn ⟨u,t,afterPool⟩
  all_goals
    obtain ⟨_,s,t,ok⟩ := withTransparent_returned ok
    obtain ⟨trace,_,_,ok⟩ := returned_bind ok
    obtain ⟨limits,beginAt,_,ok⟩ := returned_bind ok
    split at ok
    case' isFalse => obtain ⟨_,beginAt,_,ok⟩ := returned_bind ok
  all_goals
    obtain ⟨live,installAt,began,ok⟩ := returned_bind ok
    obtain ⟨⟨⟩,wireAt,installed,ok⟩ := returned_bind ok
    obtain ⟨result,wireDone,answered,ok⟩ := returned_bind ok
    obtain ⟨rows,_,_,ok⟩ := returned_bind ok
    cases result with
    | error f =>
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ok
      · cases ok
      · obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ok
        cases done
    | ok shielded =>
      obtain ⟨⟨⟩,_,_,ok⟩ := returned_bind ok
      replace ok := NU8RedJubjub.skipPure ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      obtain ⟨recovery,_,_,ok⟩ := returned_bind ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      cases recovery with
      | error e => cases ok
      | ok _ =>
        cases (EST.Out.ok.inj ok).1
        exact ⟨⟨live,limits,trace,_,_,beginAt,installAt,wireAt,wireDone,began,installed,answered⟩⟩

theorem Reached.wire {p session h q out} {a : BatchReadback p session h q out} (r : Reached a) :
    Nonempty (WireReached p h a.configuration _ r.answers.shielded) :=
  collected_wire r.collected

theorem Reached.header_returned {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) :
    Returned (NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.configuration.log
      (Header.request q r.candidate.prepared.block)) r.reply :=
  a.header_eq ▸ r.stages.observedHeader

private theorem Reached.header_sound {m : Meaning} {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline) :
    ∀ owner, r.reply = .result owner true → m.equihash owner := by
  intro owner positive
  have planned := r.stages.plan
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at planned
  obtain ⟨record,checked,_⟩ := planned
  have same : owner = Header.request q r.candidate.prepared.block := by
    by_contra foreign
    change (match Header.prepare q r.candidate.prepared.block with
      | .error f => Except.error f
      | .ok header => Header.complete (Header.request q r.candidate.prepared.block) header r.reply) =
      .ok record at checked
    cases entered : Header.prepare q r.candidate.prepared.block with
    | error _ => rw [entered] at checked; cases checked
    | ok _ => simp [entered,positive,Header.complete,foreign] at checked
  subst owner
  exact law session a.configuration.log _ (positive ▸ r.header_returned)

/-- Primitive meaning only for the selected header exchange and the reached
typed collection and tree construction. No law about a replacement backend
or a counterfactual individual IO response is needed. -/
structure Semantics (m : Meaning) {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) : Prop where
  sha : m.sha = Digest.sha
  header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  observations : Batch.Boundary m p.scripts.pq.identity _ r.answers
  trees : Trees.construct m.pedersen m.sinsemilla r.work.effects.inputs = .ok r.trees

theorem Reached.sound {m p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : Semantics m r) (prior : Fidelity m q.before)
    (outside : ¬ TranscriptBad out.batch) : Source m q out.after := by
  have hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job a.backend.ordinary.send) := by
    rw [law.sha,a.hash_eq]
    exact Digest.truth Digest.sha q.input.job
  have safe : ¬ TranscriptBad r.answers.observations := by
    simpa [Ready.batch,Assurance.batch,r.assurance,r.answers.entries_exact] using outside
  have executed : Execution m.sha m.pedersen m.sinsemilla a.backend.ordinary.build q
      r.reply r.answers.counterfactual out r.candidate r.work r.authorized r.trees r.history :=
    ⟨r.stages.domain,Economics.staged_sound hashes r.stages.prepared,r.stages.plan,
      Batch.authorize_counterfactual r.authorization safe,law.trees,r.stages.history,r.stages.same,
      r.stages.result,r.stages.charges⟩
  have boundary := a.build_eq.symm ▸ law.observations
  exact ⟨_,_,_,_,_,_,_,executed.sound prior (r.header_sound law.header)
    (boundary.interpreted (Batch.authorize_checked r.authorization))⟩

/-- Interpret an actual configured opt-in worker return. Its live claim and
final validation are obtained by readback, not required as laws. -/
theorem batch_worker_sound {m p session traces h q out}
    (prior : Fidelity m q.before)
    (ok : Returned (batchAttempt p session traces h q) (.ok out))
    (honest : ∀ (a : BatchReadback p session h q out) (r : Reached a), Semantics m r)
    (outside : ¬ TranscriptBad out.batch) : Source m q out.after := by
  obtain ⟨a⟩ := batch_returned ok
  obtain ⟨r⟩ := a.reached
  exact r.sound (honest a r) prior outside

/-- The selected worker's actual opt-in/ordinary split. In the opt-in arm a
successful return necessarily passed its one-shot live owner claim *after*
the real indexed validator returned the exact same `Ready`. No report or
result readback can replace it between the claim and publication. -/
theorem worker_readback {p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out)) :
    Returned (ordinaryAttempt p session traces q) (.ok out) ∨
      ∃ h, p.batch = some h ∧ (∃ mode, Returned (NU8BatchOwner.mode h) (some mode)) ∧
        Nonempty (BatchReadback p session h q out) := by
  obtain ⟨s,t,ran⟩ := ok
  unfold selectedAttempt NU8Acceptance.attemptSelected at ran
  cases selected : p.batch with
  | none => exact Or.inl ⟨s,t,by simpa only [selected,ordinaryAttempt] using ran⟩
  | some h =>
    simp only [selected] at ran
    obtain ⟨mode,u,readMode,after⟩ := returned_bind ran
    cases mode with
    | none => exact Or.inl ⟨u,t,after⟩
    | some mode => exact Or.inr ⟨h,rfl,⟨mode,s,u,readMode⟩,checked_attempt ⟨u,t,after⟩⟩

/-- An IO branch consumer supplies ordinary source preservation separately.
The branch proof uses the opt-in meaning only after observing that this
worker selected a live owner. -/
theorem worker_source {m p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out))
    (ordinary : Returned (ordinaryAttempt p session traces q) (.ok out) → Preserves m q out.after)
    (batch : ∀ h, p.batch = some h →
      ∀ (a : BatchReadback p session h q out) (r : Reached a), Semantics m r)
    (outside : ¬ TranscriptBad out.batch) : Preserves m q out.after := by
  rcases worker_readback ok with ordinaryReturn | ⟨h,selected,_,⟨a⟩⟩
  · exact ordinary ordinaryReturn
  · obtain ⟨r⟩ := a.reached
    exact fun prior => r.sound (batch h selected a r) prior outside

end Zcash.Runtime.NU8BatchPublication
