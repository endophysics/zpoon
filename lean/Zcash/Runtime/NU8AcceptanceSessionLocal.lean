module

public import Zcash.Runtime.NU8AcceptanceSessionWorker
public import Zcash.Runtime.NU8AcceptanceSessionTrio
public import Zcash.Runtime.NU8SourceOperating
public import Zcash.Runtime.NU8SourceOperatingModes
public import Zcash.Runtime.NU8SourceSupplyStartup
public import Zcash.Runtime.NU8LateWorker
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8PolicyProviders
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8SourceOperating NU8SourceSupply
open NU8AttemptCapacity
open Zcash.Runtime.NU8Capacity.Selection (AttemptSpoolOpened WorkerOpening)
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell RuntimeOpened)
open Zcash.Experimental.NU8.Resources.RouteCapacity

/-- Independent refusals of original candidate material before authorization.
    An operational spool refusal of a valid candidate is distinguished below. -/
inductive EarlyRefusal (q : Scope) : Failure → Prop where
  | outside (unsupported : ¬ Supported q) : EarlyRefusal q (domainFailure q)
  | economics (supported : Supported q)
      (refused : Economics.staged (Digest.send Digest.sha) q = .error why) : EarlyRefusal q why
  | header (supported : Supported q)
      (staged : Economics.staged (Digest.send Digest.sha) q = .ok candidate)
      (refused : Header.prepare q candidate.prepared.block = .error why) : EarlyRefusal q why

private theorem EarlyRefusal.core {q why b live s checked} (source : EarlyRefusal q why)
    (sha : b.send = Digest.send Digest.sha)
    (milestones : ∀ stage, Service live (b.milestone stage) ())
    (initial : live s) : At (validateWithM b q checked) s (fun r t => live t ∧ r = .error why) := by
  cases source with
  | outside unsupported =>
    simp only [validateWithM,admit,unsupported,↓reduceIte]
    exact At.pure ⟨initial,rfl⟩
  | economics supported refused =>
    simp only [validateWithM,admit,supported,↓reduceIte,sha,refused]
    exact (milestones "admitted" s initial).bind fun _ _ h => At.pure ⟨h.2,rfl⟩
  | header supported staged refused =>
    simp only [validateWithM,admit,supported,↓reduceIte,sha,staged,Header.checkM,refused]
    apply (milestones "admitted" s initial).bind
    intro _ t ht
    apply (milestones "prepared" t ht.2).bind
    intro _ u hu
    exact At.pure ⟨hu.2,rfl⟩

@[no_expose] def BatchSetup.EmptyLifetime (config : BatchSetup) (live : World → Prop) (s : World) : Prop :=
  At (config.lifetime.get : IO _) s (fun hooks w => hooks = none ∧ live w)

/-- No owner token can exist at these source failures. An enabled owner still
    gets its normal mode snapshot, observation frame, and empty lifetime read. -/
structure EarlyBatch (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode)
    (job : Nat) : Prop where
  selected : BatchSelection p h mode live s
  rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → Nonempty (RoundSetup p live t job)
  milestone : ∀ (config : BatchSetup) stage,
    Service live ((config.backend p session h (some check) mode).ordinary.milestone stage) ()
  empty : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) u, config.Reached p live q entry job u → ∀ t, live t → BatchSetup.EmptyLifetime config live t
  report : Live live (NU8BatchOwner.reportDocument h)

set_option maxHeartbeats 1500000 in
private theorem EarlyRefusal.batch {p check q session live s h mode job why traces record}
    (source : EarlyRefusal q why) (profile : LocalProfile p check) (pedersenProfile : Profile p q)
    (effects : Effects p live) (io : EarlyBatch p check q session live s h mode job)
    (close : Live live (closeRefused p)) (output : RecordOutput live traces record) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) := by
  apply selected_batch profile.actionMode io.selected
  intro u modeRead _
  let round := Classical.choice (io.rounds u modeRead)
  unfold attemptWithAction
  dsimp only
  simp only [profile.noConflict,Bool.false_eq_true,↓reduceIte,id_eq]
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.middle) ⟨_,_,round.sapling,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.finish) ⟨_,_,round.action,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  let s₂ := round.finish
  have l₂ := round.ready
  simp only [BEq.rfl,↓reduceIte]
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₂ l₂)).bind
  intro sapling s₃ ⟨rS,l₃⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₃ l₃)).bind
  intro action s₄ ⟨rA,l₄⟩
  apply (At.capture (effects.refs.alloc (#[] : Array String) s₄ l₄)).bind
  intro stages s₅ ⟨rStages,l₅⟩
  apply (At.capture (log_alloc_owned effects.refs _ s₅ l₅)).bind
  intro log s₆ ⟨rLog,fieldsOwned,docsOwned,l₆⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₆ l₆)).bind
  intro jubjub s₇ ⟨rJ,l₇⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₇ l₇)).bind
  intro localSapling s₈ ⟨rLS,l₈⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₈ l₈)).bind
  intro pallas s₉ ⟨rP,l₉⟩
  let a : Setup := ⟨job,sapling,action,stages,log,jubjub,localSapling,pallas⟩
  have allocated : Setup.allocate q job s₂ = .ok a s₉ := by
    unfold Setup.allocate initialLog
    rw [bind_at_ok rS,bind_at_ok rA,bind_at_ok rStages,bind_at_ok rLog,
      bind_at_ok rJ,bind_at_ok rLS,bind_at_ok rP]
    rfl
  have setup : SetupReach p live q u job a s₉ := ⟨⟨round,allocated⟩,rfl⟩
  have limitsLive : Live live (NU8Acceptance.planLimits p (p.workers.getD 1)) := by
    intro w hw
    unfold NU8Acceptance.planLimits
    io_ref effects.refs at w using hw; intro _ v hv
    io_ref effects.refs at v using hv; intro _ z hz
    exact At.pure hz
  apply (At.capture (limitsLive s₉ l₉)).bind
  intro limits s₁₀ ⟨limitsRead,l₁₀⟩
  apply (At.capture (effects.refs.alloc (none : Option NU8Acceptance.BatchLifetime) s₁₀ l₁₀)).bind
  intro lifetime s₁₁ ⟨lifetimeRead,l₁₁⟩
  let config : BatchSetup := ⟨a,limits,lifetime⟩
  have reached : config.Reached p live q u job s₁₁ := ⟨s₉,s₁₀,setup,limitsRead,lifetimeRead⟩
  have sha : (config.backend p session h (some check) mode).ordinary.send = Digest.send Digest.sha := by
    cases hs : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [BatchSetup.backend,Setup.base,Setup.actionTree,hs,ha,Bool.false_eq_true,↓reduceIte] <;> rfl
  have run := checked_run pedersenProfile
    (source.core (checked := readBatch (config.backend p session h (some check) mode)) sha (io.milestone config) l₁₁)
  let result : Except Failure (Ready q) := .error why
  let wrapped : Except (Except Failure (Ready q)) (Except Failure (Ready q)) := .ok result
  apply At.bind (p := fun actual t => actual = wrapped ∧ live t)
  · refine at_finally (p := fun actual t => actual = wrapped ∧ live t) ?_ ?_
    · apply At.bind (p := fun r t => live t ∧ r = .error why)
      · simp only [BatchSetup.backend,config,Setup.base,Setup.actionTree,Setup.observers,
          Setup.pallasEnabled,Setup.workerCollector,Option.map_some] at run ⊢
        exact run
      · intro _ _ ⟨alive,refused⟩
        subst_vars
        exact At.pure ⟨rfl,alive⟩
    · intro v t ⟨same,alive⟩
      have empty := io.empty u modeRead config s₁₁ reached t alive
      unfold BatchSetup.EmptyLifetime at empty
      apply empty.bind
      intro _ _ ⟨empty,h⟩
      subst_vars
      exact At.pure ⟨rfl,h⟩
  · intro terminal w ⟨done,hw⟩
    subst terminal
    simp only [wrapped,result,EarlyReturn.runK,io_pure_bind]
    apply (io.report w hw).bind
    intro _ v hv
    io_ref effects.refs at v using hv; intro _ y hy
    io_ref effects.refs at y using hy; intro _ z hz
    io_ref effects.refs at z using hz; intro _ u hu
    io_ref effects.refs at u using hu; intro _ v hv
    have post : result = .error why := rfl
    have cleanup : ErrorCleanup effects.refs p result v := fun _ _ z _ hz => close z hz
    change At (finishAttempt p session p.localSinsemilla (some check) a q traces record result) v _
    exact finish_at effects output .here hv post cleanup

abbrev EarlyMode (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) : Prop :=
  (Individual p live s ∧ ∃ job, ∀ t, Individual.Entered p s t → Nonempty (RoundSetup p live t job)) ∨
    ∃ h mode job, EarlyBatch p check q session live s h mode job

/-- The selected worker's refusal before the outer endpoint's spool append.
    Individual, conditional and strict arms share the same source failure. -/
theorem EarlyRefusal.worker {p check q session traces record live s why}
    (source : EarlyRefusal q why) (profile : LocalProfile p check) (effects : Effects p live)
    (pedersen : Profile p q) (mode : EarlyMode p check q session live s)
    (milestone : ∀ (a : Setup) rows stage, Service live ((a.backend p (some check) session rows).milestone stage) ())
    (close : Live live (closeRefused p)) (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) := by
  rcases mode with ⟨individual,job,rounds⟩ | ⟨h,mode,job,batch⟩
  · apply selected_ordinary profile.actionMode individual initial
    intro entry reached _
    apply ordinary_run profile.noConflict profile.actionMode pedersen effects
      (Classical.choice (rounds entry reached)) _ output
    intro a u reached writes rows t observed owns ht
    exact (source.core (a.send_eq p (some check) session rows) (milestone a rows) ht).weaken
      (fun r v ⟨hv,refused⟩ => ⟨hv,refused,fun _ _ u _ hu => close u hu⟩)
  · exact source.batch profile pedersen effects batch close output

/-- Only paired rounds, references and close availability are needed for an
    early refusal, in whichever mode the active owner actually selects. -/
structure EarlyServices (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (attempts : Report.Attempts) (execution : Option ExecutionConfig) (s : World) (live : World → Prop) : Prop where
  profile : Profile p q
  reached : ∀ record trace u, ObservedCells s record trace u → live u → EarlyMode p check q session live u
  milestone : ∀ (a : Setup) rows stage, Service live ((a.backend p (some check) session rows).milestone stage) ()
  close : Live live (closeRefused p)
  spool : ∀ row t, ObservedAt p (some check) session q s row t execution → live t →
    At (attempts.record row) t (fun accepted u => accepted = true ∧ live u)

theorem early_refuses {p check q session attempts execution live s why}
    (profile : LocalProfile p check) (source : EarlyRefusal q why) (effects : Effects p live)
    (services : EarlyServices p check q session attempts execution s live) (initial : live s) :
    At (observedWorker p (some check) session attempts execution q) s (fun r t => live t ∧ r = .error why) := by
  apply observedCheck_records effects.refs _ services.spool initial
  intro record trace w cells alive output
  exact source.worker profile effects services.profile (services.reached record trace w cells alive)
    services.milestone services.close output alive

private theorem EarlyRefusal.candidate {m build authority parent generation raw why}
    (source : EarlyRefusal (scope parent generation raw) why) :
    Candidate m build authority parent generation raw (.error why) := by
  cases source with
  | outside unsupported => exact .outside unsupported
  | economics _ refused => exact .economics refused
  | header _ staged refused => exact .header staged refused

/-- A quota refusal happens at the append of the real mandatory row.
    The accepted inner worker and its owner effects have already run;
    this theorem does not substitute a different attempt or reset the owner. -/
private theorem observed_spool_refuses {p check session attempts execution live q s}
    (refs : References live)
    (work : ∀ (record : IO.Ref (Option Report.AttemptRecord)) trace u, ObservedCells s record trace u → live u →
      RecordOutput live trace (some (record.set ∘ some)) →
      At (selectedWorker p (some check) session trace (some (record.set ∘ some)) q) u
        (fun _ t => live t))
    (spool : ∀ row t, ObservedAt p (some check) session q s row t execution → live t →
      At (attempts.record row) t (fun accepted u => accepted = false ∧ live u))
    (cleanup : Live live (closeRefused p)) (initial : live s) :
    At (observedWorker p (some check) session attempts execution q) s
      (fun r t => live t ∧ r = .error (.operation .spool "attempt spool")) := by
  unfold observedWorker NU8Acceptance.observedCheck
  apply (At.capture (refs.allocOwned (none : Option Report.AttemptRecord) s initial)).bind
  intro record u ⟨created,owned,hu⟩
  apply (At.capture (refs.alloc (#[] : Array Json) u hu)).bind
  intro trace v ⟨traceCreated,hv⟩
  have allocated : ObservedCells s record trace v := ⟨u,created,traceCreated⟩
  apply (At.capture (work record trace v allocated hv (fun row => refs.write record (some row) owned))).bind
  intro result w ⟨ran,hl⟩
  apply (At.capture (refs.read record w hl)).bind
  intro seen t ⟨read,ht⟩
  have reached : ObservedAt p (some check) session q s
      (NU8Prefix.withAttemptFields execution (attemptedRow session q result seen)) t execution :=
    ⟨record,trace,v,w,result,seen,allocated,ran,read,rfl⟩
  apply (spool _ t reached ht).bind
  intro written z ⟨done,available⟩
  subst written
  exact (cleanup z available).bind fun _ _ alive => At.pure ⟨alive,rfl⟩

/-- The selected source, priced worker mode, and operator's actual spool
    refusal. The selected worker's success is derived before appending. -/
theorem valid_spool_refuses {m p check action parent generation raw i session attempts execution live s deterministic}
    (profile : LocalProfile p check)
    (source : SourceCandidate m profile action parent generation raw i)
    (effects : Effects p live)
    (work : ObservedWork m p check deterministic effects.refs parent generation raw i session s)
    (spool : ∀ row t,
      ObservedAt p (some check) session (scope parent generation raw) s row t execution → live t →
      At (attempts.record row) t (fun accepted u => accepted = false ∧ live u))
    (cleanup : Live live (closeRefused p)) (initial : live s) :
    ∃ trees mmr, SourceHistory.Canonical m parent generation raw i trees mmr ∧
      At (observedWorker p (some check) session attempts execution (scope parent generation raw)) s
        (fun r t => live t ∧ r = .error (.operation .spool "attempt spool")) := by
  obtain ⟨trees,mmr,plan,original,r,canon,realization,selected⟩ := source.selected session
  refine ⟨trees,mmr,canon,observed_spool_refuses effects.refs ?_ spool cleanup initial⟩
  intro cell trace world cells alive output
  obtain ⟨job,host,extra,cover,mode⟩ := work.mode trees mmr plan original r canon realization selected
    cell trace world cells alive
  exact (mode.complete profile source.domain source.allowed selected work.sessionWidth work.pedersenProfile
    effects cover output alive).weaken (fun _ _ fact => fact.1)

/-- Input to the mode refiner: an owner observation and the actual per-component
    effects. The mode cannot invent the collector's returned authorization rows. -/
inductive ModeHost (deterministic : Prop) {live : World → Prop} (refs : References live)
    (p : Providers) (check : ActionCheck) (m : Meaning) (q : Scope) (x : Prescription)
    (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) (s : World) : Vector → Prop where
  | individual (host : IndividualHost refs p check m q x session job plan r s) :
      ModeHost deterministic refs p check m q x session job plan r s (workerShieldedNeed p (some check) session plan r)
  | batch {h mode extra} (lock : NU8BatchOwner.LockModel h)
      (host : BatchHostAt refs p check h mode lock m q x session job plan r s)
      (strict : deterministic → mode = .strict)
      (room : LocalBatchRoom live p h mode lock check session q x plan r s job extra) :
      ModeHost deterministic refs p check m q x session job plan r s extra

/-- The host vector is fixed before the source and mode are selected. The
    selected mode may derive a reserve, but cannot provide its own capacity. -/
structure WorkHost (m : Meaning) (p : Providers) (check : ActionCheck) (deterministic : Prop)
    (provisioned : Vector)
    {live : World → Prop} (refs : References live) (parent : State) (generation : Nat)
    (raw : Retained.Input) (i : SourceHistory.Input) (session : Nat) (s : World) : Prop where
  sessionWidth : session < 2 ^ 64
  pedersenProfile : Profile p (scope parent generation raw)
  mode : ∀ trees mmr plan original r,
    SourceHistory.Canonical m parent generation raw i trees mmr →
    NU8SelectedEvidence.Selected m p.localSapling (some check) session (scope parent generation raw)
      (i.fill trees mmr) plan p.scripts.pq.identity original r →
    ∀ cell trace world, ObservedCells s cell trace world → live world →
    ∃ job extra,
      Covers provisioned (serial (workerBaseNeed m parent generation raw i p (some check) session job plan r) extra) ∧
      ModeHost deterministic refs p check m (scope parent generation raw) (i.fill trees mmr)
        session job plan r world extra

theorem WorkHost.observed {m p check deterministic provisioned live refs parent generation raw i session s}
    (host : WorkHost m p check deterministic provisioned (live := live) refs parent generation raw i session s)
    (profile : LocalProfile p check) (concrete : ConcreteMeanings m) :
    ObservedWork m p check deterministic refs parent generation raw i session s := by
  refine ⟨host.sessionWidth,host.pedersenProfile,?_⟩
  intro trees mmr plan original r canon realized selected cell trace world cells alive
  obtain ⟨job,extra,covered,mode⟩ := host.mode trees mmr plan original r canon selected cell trace world cells alive
  cases mode with
  | individual io => exact ⟨job,provisioned,_,covered,io.mode profile concrete selected⟩
  | batch lock io strict room => exact ⟨job,provisioned,_,covered,io.mode profile concrete selected realized strict room⟩

/-- Prefix- and occurrence-indexed source stipulations and causal operating
    conditions. Only reached scopes ask for evidence; a stale command or
    unchecked tail has no worker, capacity or authorization premise. -/
structure LocalSources (cfg : Context) (m : Meaning) (check : ActionCheck)
    (profile : LocalProfile cfg.providers check) (rules : ActionRules m check)
    (authority : Option LateAuthority) (script : Script) (deterministic : Retained.Controller → Prop)
    (provisioned : Vector) (live : Position) (first : Cursor) (origin : World) where
  chosen : cfg.action = some check
  concrete : ConcreteMeanings m
  effects : ∀ remaining, Effects cfg.providers (live remaining)
  supply : ∀ remaining (before : Cursor) (input : CommandInput) attempts entry,
    TurnEntry cfg (expected m cfg.providers.scripts.pq.identity authority script) first origin before input remaining attempts entry →
    ∀ c raw s, Demand (expected m cfg.providers.scripts.pq.identity authority script)
      (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
      before.installed.1 before.installed.2 entry input.1 c raw s →
    live remaining s →
    let parent := c.active.state.view
    let generation := c.generation
    let session := before.installed.1.session
    let q := scope parent generation raw
    match script parent generation raw with
    | .accept i => SourceCandidate m profile rules parent generation raw i ∧
        WorkHost m cfg.providers check (deterministic c) provisioned (effects remaining).refs parent generation raw i session s ∧
        (∀ row t, ObservedAt cfg.providers (some check) session q s row t cfg.execution → live remaining t →
          At (attempts.record row) t (fun accepted u => accepted = true ∧ live remaining u))
    | .reject why =>
        (EarlyRefusal q why ∧ EarlyServices cfg.providers check q session attempts cfg.execution s (live remaining)) ∨
        (∃ auth, authority = some auth ∧ auth.Selected cfg.providers check ∧ auth.Interprets m ∧
          LateRefusal auth q why ∧ LateServices cfg.providers check q session attempts cfg.execution s (live remaining) why)
    | .spoolRefusal i => SourceCandidate m profile rules parent generation raw i ∧
        WorkHost m cfg.providers check (deterministic c) provisioned (effects remaining).refs parent generation raw i session s ∧
        (∀ row t, ObservedAt cfg.providers (some check) session q s row t cfg.execution → live remaining t →
          At (attempts.record row) t (fun accepted u => accepted = false ∧ live remaining u)) ∧
        Live (live remaining) (closeRefused cfg.providers)

theorem LocalSources.deliver {cfg m check profile rules authority script deterministic provisioned live first origin}
    (localSource : LocalSources cfg m check profile rules authority script deterministic provisioned live first origin) :
    EdgeDelivery cfg (expected m cfg.providers.scripts.pq.identity authority script) live first origin := by
  intro remaining before input attempts entry reached c raw s demand initial
  have supply := localSource.supply remaining before input attempts entry reached c raw s demand initial
  rw [localSource.chosen]
  dsimp only at supply
  cases intended : script c.active.state.view c.generation raw with
  | accept i =>
    rw [intended] at supply
    obtain ⟨source,work,spool⟩ := supply
    obtain ⟨trees,mmr,canonical,checked⟩ :=
      observed_complete profile source (localSource.effects remaining)
        ⟨work.observed profile localSource.concrete,spool⟩ initial
    exact checked.weaken fun _ _ ⟨alive,out,returned,post,_,_,_⟩ => by
      refine ⟨alive,?_⟩
      rw [returned]
      change expected m cfg.providers.scripts.pq.identity authority script c.active.state.view c.generation raw (.ok out.after)
      rw [post]
      exact ⟨.valid source.domain source.allowed canonical,by rw [intended]; exact ⟨trees,mmr,canonical,rfl⟩⟩
  | reject why =>
    rw [intended] at supply
    have refused : Candidate m cfg.providers.scripts.pq.identity authority c.active.state.view c.generation raw (.error why) ∧
        At (observedWorker cfg.providers (some check) before.installed.1.session attempts cfg.execution
          (scope c.active.state.view c.generation raw)) s (fun r t => live remaining t ∧ r = .error why) := by
      rcases supply with ⟨source,services⟩ | ⟨auth,chosen,pinned,meaning,source,services⟩
      · exact ⟨source.candidate,early_refuses profile source (localSource.effects remaining) services initial⟩
      · exact ⟨.late chosen pinned.build.symm meaning source,
          late_refuses profile source pinned (localSource.effects remaining) services initial⟩
    exact refused.2.weaken fun _ _ ⟨alive,returned⟩ => by
      refine ⟨alive,?_⟩
      rw [returned]
      change expected m cfg.providers.scripts.pq.identity authority script c.active.state.view c.generation raw (.error why)
      exact ⟨refused.1,by rw [intended]⟩
  | spoolRefusal i =>
    rw [intended] at supply
    obtain ⟨source,work,spool,cleanup⟩ := supply
    obtain ⟨_,_,canonical,checked⟩ := valid_spool_refuses profile source (localSource.effects remaining)
      (work.observed profile localSource.concrete) spool cleanup initial
    exact checked.weaken fun _ _ ⟨alive,returned⟩ => by
      refine ⟨alive,?_⟩
      rw [returned]
      change expected m cfg.providers.scripts.pq.identity authority script c.active.state.view c.generation raw
        (.error (.operation .spool "attempt spool"))
      exact ⟨.spool (.valid source.domain source.allowed canonical),by rw [intended]⟩

namespace TrioWire

/-- A positive occurrence's host facts, scoped to the current spool and
    worker entry. Source validity is supplied separately. -/
structure Operating (cfg : Context) (check : ActionCheck) (m : Meaning)
    (deterministic : Retained.Controller → Prop) (provisioned : Vector)
    {live : World → Prop} (effects : Effects cfg.providers live)
    (c : Retained.Controller) (raw : Retained.Input) (recipe : SourceHistory.Input)
    (attempts : Report.Attempts) (s : World) : Prop where
  work : WorkHost m cfg.providers check (deterministic c) provisioned effects.refs
    c.active.state.view c.generation raw recipe c.session s
  append : ∀ row t,
    ObservedAt cfg.providers (some check) c.session (scope c.active.state.view c.generation raw)
      s row t cfg.execution → live t → At (attempts.record row) t (fun saved u => saved = true ∧ live u)

/-- Assemble the source callback from the two original candidates and just
    their reached host operations. The stale line has no worker premise.
    The second candidate starts at a canonical successor of the first. -/
def sources {cfg m check profile rules deterministic provisioned live initial a b x y origin}
    (wire : TrioWire initial a b) (chosen : cfg.action = some check) (concrete : ConcreteMeanings m)
    (effects : ∀ remaining, Effects cfg.providers (live remaining))
    (firstSource : SourceCandidate m profile rules initial.active.state.view initial.generation a x)
    (lastSource : ∀ trees mmr,
      SourceHistory.Canonical m initial.active.state.view initial.generation a x trees mmr →
      SourceCandidate m profile rules ((x.fill trees mmr).after initial.active.state.view) (initial.generation+1) b y)
    (firstOperating : ∀ attempts entry,
      TurnEntry cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) wire.start origin
        wire.start (.ok (.change [] [a]),wire.firstBytes,none) wire.frames.tail attempts entry →
      live wire.frames.tail entry →
      Operating cfg check m deterministic provisioned (effects wire.frames.tail) initial a x attempts entry)
    (lastOperating : ∀ (ok : FirstReady initial a) attempts entry,
      TurnEntry cfg (expected m cfg.providers.scripts.pq.identity none (script initial x y)) wire.start origin
        (wire.continued ok) (.ok (.change [] [b]),wire.lastBytes,none) [] attempts entry →
      live [] entry → Operating cfg check m deterministic provisioned (effects []) (RetainedCore.install ok) b y attempts entry) :
    LocalSources cfg m check profile rules none (script initial x y) deterministic provisioned live wire.start origin := by
  refine ⟨chosen,concrete,effects,?_⟩
  intro remaining before input attempts entry reached c raw s demand alive
  obtain ⟨_,_,_,_,_,_,history,_,selected,_,_,_⟩ := reached.reached
  have stage := classify (wire := wire) history
  cases stage with
  | start =>
    have eq := wire.selectsFirst.symm.trans selected
    cases eq
    obtain ⟨parentEq,rawEq,worldEq⟩ := demand.appendOne
    subst c raw s
    have operating := firstOperating attempts entry reached alive
    simp only [start,firstScript]
    exact ⟨firstSource,operating.work,operating.append⟩
  | first _ _ _ _ =>
    let ok : FirstReady initial a := by assumption
    have eq := (wire.selectsStale ok).symm.trans selected
    cases eq
    cases demand
  | skip _ _ _ _ firstChecked =>
    let ok : FirstReady initial a := by assumption
    have eq := (wire.selectsLast ok).symm.trans selected
    cases eq
    obtain ⟨parentEq,rawEq,worldEq⟩ := demand.appendOne
    subst c raw s
    obtain ⟨trees,mmr,canonical,after⟩ := expected_success firstChecked firstScript
    have operating := lastOperating ok attempts entry reached alive
    simp only [continued,script,RetainedCore.install,Nat.add_one,Nat.succ_ne_self,ite_false]
    have valid := lastSource trees mmr canonical
    have view : (RetainedCore.install ok).active.state.view = (x.fill trees mmr).after initial.active.state.view :=
      Except.ok.inj after
    exact ⟨view.symm ▸ valid,operating.work,operating.append⟩
  | last =>
    simp only [finished,nextInput.onEmpty] at selected
    cases selected

end TrioWire

/-- Ordinary acceptance from a finite original stream and reached, selected
    source supplies. No successful worker or command is supplied separately. -/
theorem serve_local_complete {cfg m check profile rules authority script deterministic provisioned live initial frames s}
    (localSource : LocalSources cfg m check profile rules authority script deterministic provisioned live ⟨(initial,none),1,none,frames⟩ s)
    (host : Host cfg live)
    (owned : ∀ (cell : InstallCell) value frames s t,
      (IO.mkRef value : IO InstallCell) s = .ok cell t → (host.refs frames).owns cell)
    (ready : live frames s) :
    At (serve cfg.providers cfg.action id cfg.label cfg.replay cfg.past initial cfg.reader cfg.execution) s
      (fun returned t => live [] t ∧ RecordedSession cfg (expected m cfg.providers.scripts.pq.identity authority script)
        ⟨(initial,none),1,none,frames⟩ s returned t) :=
  serve_complete host localSource.deliver owned ready

/-- Identify the selected profile of the same freshly opened providers,
    including the local keys and executable-derived PQ identity. -/
theorem reached_profile {startup setup p reader session start paths check workers frameBytes spendBatch legacy
    headerCommand deadline limits oldLimit keys}
    (keyed : setup.providers.localSapling = some keys)
    (reached : RuntimeOpened (localWorkerOptions startup check workers frameBytes spendBatch legacy)
      paths setup headerCommand deadline limits oldLimit p reader session start) :
    ∃ profile : LocalProfile p check, profile.keys = keys := by
  obtain ⟨start,t,u,v,bytes,batch,sessionEq,random,owned,made,readerAt⟩ := reached.reached
  rw [keyed] at made
  exact (LocalProfile.installed made).imp (fun _ facts => facts.1)

/-- Local startup effects at primitive boundaries. The selected providers,
    their executable identity and the input reader are computed by the actual
    setup code, not furnished as an already opened profile. -/
structure LocalOpeningHost {options startup profileBytes genesis live}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (spendBatch : Option NU8BatchOwner.Options) where
  refs : References live
  app : Live live IO.appPath
  executable : ∀ s path t, IO.appPath s = .ok path t → live t → At (IO.FS.readBinFile path) t (fun _ u => live u)
  stdin : Live live IO.getStdin
  entropy : Live live (IO.getRandomBytes 8)
  quota : ∀ o ∈ spendBatch.toList, o.cap ≤ 1024
  mutex : ∀ {α : Type} (x : α), Live live (Std.Mutex.new x)
  stopped : ∀ setup, opening.Established setup → Live live (NU8Prefix.stopReplay setup.providers none)

private theorem localScripts {options startup profileBytes genesis live opening spendBatch}
    (io : LocalOpeningHost (options := options) (startup := startup) (profileBytes := profileBytes)
      (genesis := genesis) (live := live) opening spendBatch) : Live live NU8PolicyProviders.setupLocal := by
  intro s alive
  unfold NU8PolicyProviders.setupLocal
  have scripts : Live live (ScriptBackend.Backend.create "" Zcash.Validation.Historical.ScriptLocal.combined) := by
    intro t ht
    unfold ScriptBackend.Backend.create
    io_ref io.refs at t using ht; intro _ u hu
    io_ref io.refs at u using hu; intro _ v hv
    exact At.pure hv
  apply (scripts s alive).bind
  intro script t ht
  unfold V7PQ.fullLocalMode
  simp only [io_bind_assoc]
  apply (At.capture (io.app t ht)).bind
  intro path u ⟨read,hu⟩
  apply (io.executable t path u read hu).bind
  intro bytes v hv
  exact At.pure hv

theorem LocalOpeningHost.effects {startup profileBytes genesis live paths check workers frameBytes spendBatch legacy
    headerCommand deadline limits oldLimit}
    {opening : WorkerOpening (localWorkerOptions startup check workers frameBytes spendBatch legacy)
      startup profileBytes genesis none live}
    (io : LocalOpeningHost opening spendBatch) :
    OpeningEffects opening paths headerCommand deadline limits oldLimit where
  stop := io.stopped
  entropy := io.entropy
  reader := by
    intro s alive
    apply (io.stdin s alive).bind
    intro stream t ht
    unfold Frames.Reader.ofStream
    exact (io.refs.alloc false t ht).bind fun _ _ h => At.pure h
  batch := by
    intro session s alive
    change At (spendBatch.mapM (NU8BatchOwner.create session)) s _
    cases chosen : spendBatch with
    | none => exact At.pure alive
    | some config =>
      have room := io.quota config (by simp [chosen])
      have opened : At (NU8BatchOwner.create session config) s (fun _ u => live u) := by
        simp only [NU8BatchOwner.create,NU8BatchOwner.createWith,room,↓reduceIte]
        exact (io.mutex _ s alive).bind fun _ _ ht => At.pure ht
      obtain ⟨h,t,ran,ht⟩ := opened
      refine ⟨some h,t,?_,ht⟩
      change EST.bind (NU8BatchOwner.create session config) (fun h => EST.pure (some h)) s = _
      simp only [EST.bind,ran,EST.pure]
  providers := by
    intro setup _ batch s alive
    simp only [setupProviders,localWorkerOptions,Option.isSome_some,↓reduceIte]
    apply (localScripts io s alive).bind
    intro scripts t ht
    have trees : Live live NoteTree.Backend.createLocal := by
      intro u hu
      unfold NoteTree.Backend.createLocal
      io_ref io.refs at u using hu; intro _ v hv
      io_ref io.refs at v using hv; intro _ w hw
      io_ref io.refs at w using hw; intro _ x hx
      exact At.pure hx
    apply (trees t ht).bind
    intro sapling u hu
    apply (trees u hu).bind
    intro action v hv
    io_ref io.refs at v using hv; intro _ w hw
    io_ref io.refs at w using hw; intro _ x hx
    io_ref io.refs at x using hx; intro _ y hy
    exact At.pure hy

/-- Causal services for the local occurrence compiler after the actual startup
    profile has been identified. No caller-chosen provider record is installed. -/
abbrev LocalRuntime {startup profileBytes genesis live check workers frameBytes spendBatch legacy}
    (opening : WorkerOpening (localWorkerOptions startup check workers frameBytes spendBatch legacy)
      startup profileBytes genesis none live)
    (paths : WorkerPaths) (m : Meaning) (lines : Nat → String) (headerCommand : Array String) (deadline : Nat)
    (limits : NU8MixedShieldedWire.Limits) (oldLimit : Nat) (provisioned : Vector) (frames : List Frame)
    (rules : ActionRules m check) (authority : Providers → Option LateAuthority) (script : Script)
    (deterministic : Retained.Controller → Prop) :=
  let options := localWorkerOptions startup check workers frameBytes spendBatch legacy
  ∀ setup replay p reader session start, opening.Replayed m lines setup replay →
      RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session start →
      live start → ∀ profile : LocalProfile p check, profile.keys = opening.keys →
      let cfg := runtimeContext options setup replay p reader
      ∃ positioned : Position, ∃ host : Host cfg positioned,
        positioned frames start ∧ Nonempty (LocalSources cfg m check profile rules (authority p) script deterministic
          provisioned positioned (firstCursor cfg session frames) start) ∧
        (∀ (cell : InstallCell) value frames s t,
          (IO.mkRef value : IO InstallCell) s = .ok cell t → (host.refs frames).owns cell) ∧
        (∀ w, positioned [] w → At (closeRefused p) w (fun _ _ => True))

/-- Lift the selected source compiler through startup, arbitrarily many ordinary
    acceptance commands, and the actual worker return after cleanup. -/
theorem runWorker_local_complete {startup profileBytes genesis live paths m lines
    headerCommand deadline limits oldLimit frames s check workers frameBytes spendBatch legacy}
    (opening : WorkerOpening (localWorkerOptions startup check workers frameBytes spendBatch legacy)
      startup profileBytes genesis none live)
    (history : opening.Prefix m lines paths)
    (effects : OpeningEffects opening paths headerCommand deadline limits oldLimit)
    (rules : ActionRules m check) (provisioned : Vector) (authority : Providers → Option LateAuthority)
    (script : Script) (deterministic : Retained.Controller → Prop)
    (operating : LocalRuntime opening paths m lines headerCommand deadline limits oldLimit provisioned frames
      rules authority script deterministic)
    (initial : live s) :
    At (NU8Acceptance.runWorker (localWorkerOptions startup check workers frameBytes spendBatch legacy)
      paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession opening m lines paths headerCommand deadline limits oldLimit frames
        (fun cfg => expected m cfg.providers.scripts.pq.identity (authority cfg.providers) script)) := by
  apply runWorker_complete opening history effects _ initial
  intro setup replay p reader session start replayed reached ready
  obtain ⟨profile,keyed⟩ := reached_profile replayed.1.2.1 reached
  obtain ⟨position,host,starting,⟨source⟩,owned,close⟩ :=
    operating setup replay p reader session start replayed reached ready profile keyed
  exact ⟨position,host,starting,source.deliver,owned,close⟩

end Zcash.Runtime.NU8AcceptanceSession
