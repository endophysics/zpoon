module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8ProtocolPedersen
import Zcash.Runtime.NU8ProtocolSinsemilla
public import Zcash.Runtime.NU8LocalSapling
import Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8RedPallas
public import Zcash.Runtime.NU8RedJubjub
import Zcash.Runtime.NU8ParallelVM
import Zcash.Runtime.NU8BatchWire
import Zcash.Runtime.NU8PolicyProviders
import Zcash.Runtime.NU8OldScript
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
public import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Runtime.NU8CapacityCheck
import all Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Types Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Runtime.Historical
open Zcash.Validation.Historical

/-- Availability of a proper effect, with its exact output world. Reading a
reference grants no right to choose or replace its contents. -/
abbrev Live (live : World → Prop) (x : IO α) :=
  ∀ s, live s → At x s (fun _ t => live t)

/-- Administrative reads do not grant mutation. Writes and updates are
restricted to the private observation cells made by this allocator, not a
supervisor flag, live tree owner, or a separately held quota reference. -/
structure References (live : World → Prop) where
  owns : ∀ {α : Type}, IO.Ref α → Prop
  allocOwned : ∀ {α : Type} (x : α) s, live s →
    At (IO.mkRef x : IO (IO.Ref α)) s (fun r t => owns r ∧ live t)
  read : ∀ {α : Type} (r : IO.Ref α), Live live (r.get : IO α)
  write : ∀ {α : Type} (r : IO.Ref α) (x : α), owns r → Live live (r.set x : IO Unit)
  modify : ∀ {α : Type} (r : IO.Ref α) (f : α → α), owns r → Live live (r.modify f : IO Unit)

theorem References.alloc (refs : References live) {α : Type} (x : α) :
    Live live (IO.mkRef x : IO (IO.Ref α)) :=
  fun s hs => (refs.allocOwned x s hs).weaken (fun _ _ h => h.2)

private theorem at_catch {x : IO α} {s : World} {post : α → World → Prop}
    (ok : At x s post) (handle : IO.Error → IO α) :
    At (try x catch e => handle e) s post := by
  obtain ⟨a,t,ran,h⟩ := ok
  exact ⟨a,t,by change EST.tryCatch x handle s = _; simp only [EST.tryCatch,ran],h⟩

private theorem at_finally {x : IO α} {clean : IO β} {s : World} {p q : α → World → Prop}
    (ok : At x s p) (cleanup : ∀ a t, p a t → At clean t (fun _ v => q a v)) :
    At (tryFinally x clean) s q := by
  obtain ⟨a,t,ran,h⟩ := ok
  obtain ⟨b,v,done,h'⟩ := cleanup a t h
  refine ⟨a,v,?_,h'⟩
  change EST.bind (instMonadFinallyEIO._aux_1 x (fun _ => clean)) (fun pair => EST.pure pair.1) s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,done,EST.pure]

macro "io_ref" refs:term " at " state:term " using " hs:term : tactic =>
  `(tactic| first
    | apply (($refs).alloc _ $state $hs).bind
    | apply (($refs).read _ $state $hs).bind
    | apply (($refs).write _ _ (by assumption) $state $hs).bind
    | apply (($refs).modify _ _ (by assumption) $state $hs).bind)

private theorem At.capture {act : IO α} {s : World} {P : α → World → Prop}
    (run : At act s P) : At act s (fun a t => act s = .ok a t ∧ P a t) := by
  obtain ⟨a,t,ran,post⟩ := run
  exact ⟨a,t,ran,ran,post⟩

private theorem io_pure_bind (a : α) (next : α → IO β) :
    (pure a >>= next : IO β) = next a := rfl

private theorem io_bind_assoc (action : IO α) (next : α → IO β) (last : β → IO γ) :
    ((action >>= next) >>= last) = (action >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind action next) last s = EST.bind action (fun a => EST.bind (next a) last) s
  cases h : action s <;> simp only [EST.bind,h]

private theorem join_when (gate : Prop) [Decidable gate] (effect : IO Unit) (rest : IO α) :
    (if gate then effect >>= fun _ => rest else rest) =
      ((if gate then effect else pure ()) >>= fun _ => rest) := by
  split <;> rfl

private theorem join_unless (gate : Prop) [Decidable gate] (effect : IO Unit) (rest : IO α) :
    (if gate then rest else effect >>= fun _ => rest) =
      ((if gate then pure () else effect) >>= fun _ => rest) := by
  split <;> rfl

def logDocuments (log : NU8Acceptance.Log) := log.documents

theorem log_alloc_owned (refs : References live) (fields : NU8Acceptance.Fields) (s : World) (hs : live s) :
    At (NU8Acceptance.Log.create fields) s (fun log t => refs.owns log.fields ∧ refs.owns (logDocuments log) ∧ live t) := by
  unfold NU8Acceptance.Log.create
  apply (refs.allocOwned fields s hs).bind
  intro _ t ⟨fieldsOwned,ht⟩
  apply (refs.allocOwned [] t ht).bind
  intro _ _ ⟨documentsOwned,hu⟩
  exact At.pure ⟨fieldsOwned,documentsOwned,hu⟩

abbrev Recorder := Report.AttemptRecord → IO Unit

/-- Availability of the actual recording callback. The live route does not
render a diagnostic document into a compatibility JSON value. -/
def RecordOutput (live : World → Prop) (traces : IO.Ref (Array Json)) (record : Option Recorder) : Prop :=
  ∀ trace : Report.AttemptRecord, match record with
  | none => Live live (do
      let record ← Report.collect trace.document
      traces.modify (·.push record))
  | some emit => Live live (emit trace)

/-- Both entry APIs dispatch to the same worker body. The configured
acceptance/selection paths are the `some emit` branch. -/
def selectedWorker (p : NU8Acceptance.Providers) (check : Option NU8Acceptance.ActionCheck)
    (session : Nat) (traces : IO.Ref (Array Json)) (record : Option Recorder) : Retained.Checker IO :=
  match record with
  | none => NU8Acceptance.attemptAuthorized p check session traces id
  | some emit => NU8Acceptance.attemptRecordAuthorized p check session traces emit id

private theorem note_record {live : World → Prop} {record : Option Recorder}
    (traces : IO.Ref (Array Json)) (output : RecordOutput live traces record) (trace : Report.AttemptRecord) :
    Live live (match record with
      | none => do
        let j ← Report.collect trace.document
        traces.modify (·.push j)
      | some emit => emit trace) := by
  cases record <;> exact output trace

structure Setup where
  job : Nat
  sapling : IO.Ref (Array Json)
  action : IO.Ref (Array Json)
  stages : IO.Ref (Array String)
  log : NU8Acceptance.Log
  jubjub : IO.Ref (Array Json)
  localSapling : NU8LocalSapling.Trace
  pallas : IO.Ref (Array Json)

abbrev Action := Option NU8Acceptance.ActionCheck

private def Setup.pallasEnabled (p : NU8Acceptance.Providers) (action : Action) : Bool :=
  action.isNone && (p.localSinsemilla || p.redpallas.isSome)

def Setup.observers (a : Setup) (p : NU8Acceptance.Providers) (action : Action) : NU8RedJubjub.Observers :=
  ⟨fun rows => unless rows.isEmpty do a.jubjub.modify (· ++ rows.toArray.map NU8RedJubjub.render),
    if Setup.pallasEnabled p action then some (fun rows =>
      unless rows.isEmpty do a.pallas.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩

/-- The selected collector policy before the optional Action post-gate.
Pooling only changes the proper effects used by the same collection route. -/
private def Setup.engines (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) : NU8Acceptance.Engines :=
  let observe := a.observers p action
  let bundles := match action with
    | some check => fun limits native plan trace =>
      let sapling := p.localSapling.map fun keys => NU8LocalSapling.check keys session plan a.localSapling
      let actions := (LocalActionCheck.covers,
        NU8LocalAction.check check session plan (NU8Acceptance.actionObserver a.log))
      NU8LocalSapling.runSelected session pool observe sapling (some actions)
        p.localRedJubjub limits native plan trace
    | none => match p.localSapling with
      | some keys => NU8LocalSapling.run session pool observe keys a.localSapling
      | none => NU8Acceptance.nativeBundles (if p.localRedJubjub then NU8RedJubjub.run session pool observe
        else match pool with
          | none => NU8MixedShieldedWire.runWithTrace
          | some pool => NU8ParallelWire.shielded pool)
  match pool with
  | none => { NU8Acceptance.ordinaryEngines with bundles }
  | some pool => ⟨NU8ParallelVM.collect pool,bundles,NU8ParallelWire.recoverySelected pool⟩

private def Setup.gate (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :=
  match action with
  | none => NU8Acceptance.checkBeforeRecovery p a.log
  | some _ => fun plan rows => pure (ActionLocalSelection.check session plan rows)

private def Setup.collector (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO (Except Failure Answers) :=
  let collect := fun pool => NU8Acceptance.collectWithGate (a.engines p action session pool) p session a.log
    (a.gate p action session) c plan
  match p.workers with
  | none => collect none
  | some workers => do
    let limits ← NU8Acceptance.planLimits p workers
    let pool ← NU8ParallelPool.create (Parallel.Plan.ofPrepared session (NU8Acceptance.realization p) limits c plan)
    try collect (some pool)
    finally a.log.modify (("parallel",← pool.report) :: ·)

private def Setup.workerCollector (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :=
  let observe := a.observers p action
  match action with
  | some check => NU8Acceptance.collectLocalActions p session a.log observe a.localSapling check
  | none => match p.localSapling with
    | some keys => match p.workers with
      | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
          bundles := NU8LocalSapling.run session none observe keys a.localSapling} p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan none
          (some (keys,observe,a.localSapling))
    | none => if p.localRedJubjub then
      match p.workers with
      | none => NU8Acceptance.collectComparison session observe p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan (some observe)
      else match p.workers with
      | none => NU8Acceptance.collect p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan

private theorem Setup.workerCollector_eq (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :
    a.workerCollector p action session = a.collector p action session := by
  funext c plan
  cases action with
  | some check => cases h : p.workers <;>
      simp only [Setup.workerCollector,Setup.collector,Setup.engines,Setup.gate,NU8Acceptance.collectLocalActions,h] <;> rfl
  | none => cases hs : p.localSapling <;> cases hj : p.localRedJubjub <;> cases hw : p.workers <;>
      simp only [Setup.workerCollector,Setup.collector,Setup.engines,Setup.gate,hs,hj,hw,
        Bool.false_eq_true,↓reduceIte] <;> rfl

/-- The worker's exact common backend after the Sapling tree selection. -/
def Setup.base (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) : Backend IO :=
  let backend : Backend IO := {
    send := Digest.send Digest.sha,
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.log.fields,
    build := p.scripts.pq.identity,
    collect := a.workerCollector p action session,
    sapling := SaplingTree.exchange p.sapling (some a.sapling),
    action := p.action.exchange (some a.action), treeJob := a.job,
    milestone := fun step => a.stages.modify (·.push step),
    compare := fun value => do a.log.modify (("history",NU8Acceptance.mmrWire value) :: ·); return .ok none }
  if p.localPedersen then ProtocolPedersen.withLocalTree backend (NU8ProtocolPedersen.observe a.sapling)
  else backend

/-- The simple branch checks the job-local authorizations before recovery;
only the other ordinary branch reaches the separate post-recovery inspector. -/
def Setup.earlyGate (p : NU8Acceptance.Providers) (action : Action) : Bool :=
  (action.isSome || p.localRedJubjub || p.localSapling.isSome) || NU8Acceptance.gateBeforeRecovery p

def Setup.actionTree (a : Setup) (p : NU8Acceptance.Providers) (b : Backend IO) : Backend IO :=
  if p.localSinsemilla then ProtocolSinsemilla.withLocalTree b (NU8ProtocolSinsemilla.observe a.action) else b

/-- The CLI supplies the concrete observer, not an arbitrary backend
transform. Complete local Action authorization excludes comparison. -/
structure ActionMode (p : NU8Acceptance.Providers) (check : Action) : Prop where
  compatible : (check.isSome && p.redpallas.isSome) = false
  comparison : ∀ f, p.redpallas = some f → f = NU8RedPallas.observed

theorem ActionMode.ordinary {p : NU8Acceptance.Providers} {check : Action}
    (h : p.redpallas = none) : ActionMode p check :=
  ⟨by simp [h], fun _ hit => by rw [h] at hit; cases hit⟩

theorem ActionMode.compare {p : NU8Acceptance.Providers}
    (h : p.redpallas = some NU8RedPallas.observed) : ActionMode p none :=
  ⟨rfl, fun _ hit => Option.some.inj (hit.symm.trans h)⟩

def Setup.postPallas (p : NU8Acceptance.Providers) : Bool :=
  p.localSinsemilla || p.redpallas.isSome

/-- The ordinary deterministic choices of the CLI. `rows` is allocated
only when the inspector runs separately after the collector. -/
def Setup.backend (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (rows : Option (IO.Ref Json)) : Backend IO :=
  let b := a.base p action session
  let observe := rows.elim (fun _ => pure ()) NU8RedPallas.observe
  if Setup.earlyGate p action then a.actionTree p b
  else if p.localSinsemilla then ProtocolSinsemilla.backend b (NU8ProtocolSinsemilla.observe a.action) observe
  else if p.redpallas.isSome then RedPallas.withObserver observe b
  else b

theorem Setup.build_eq (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (rows) :
    (a.backend p check session rows).build = p.scripts.pq.identity := by
  cases h : Setup.earlyGate p check <;> cases ha : p.localSinsemilla <;> cases hc : p.redpallas.isSome <;>
    cases hs : p.localPedersen <;>
    simp only [Setup.backend,Setup.actionTree,Setup.base,h,ha,hc,hs,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem Setup.send_eq (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (rows) :
    (a.backend p check session rows).send = Digest.send Digest.sha := by
  cases h : Setup.earlyGate p check <;> cases ha : p.localSinsemilla <;> cases hc : p.redpallas.isSome <;>
    cases hs : p.localPedersen <;>
    simp only [Setup.backend,Setup.actionTree,Setup.base,h,ha,hc,hs,Bool.false_eq_true,↓reduceIte] <;> rfl

/-- Only the native branches need a live child. Local Pedersen and
Sinsemilla instead supply their selected concrete exchange semantics. -/
structure TreeChannels (p : NU8Acceptance.Providers) (a : Setup) (b : Backend IO) : Prop where
  sapling : p.localPedersen = false → b.sapling = SaplingTree.exchange p.sapling (some a.sapling)
  action : p.localSinsemilla = false → b.action = p.action.exchange (some a.action)

theorem Setup.channels (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (rows) :
    TreeChannels p a (a.backend p check session rows) := by
  constructor
  · intro native
    cases early : Setup.earlyGate p check <;> cases localAction : p.localSinsemilla <;>
      cases compare : p.redpallas.isSome <;>
      simp only [Setup.backend,Setup.base,Setup.actionTree,native,early,localAction,compare,
        Bool.false_eq_true,↓reduceIte] <;> rfl
  · intro native
    cases early : Setup.earlyGate p check <;> cases localSapling : p.localPedersen <;>
      cases compare : p.redpallas.isSome <;>
      simp only [Setup.backend,Setup.base,Setup.actionTree,native,early,localSapling,compare,
        Bool.false_eq_true,↓reduceIte] <;> rfl

/-- Availability at the owned native turn, before the actual channel has
checked the echo, decoded the result or recorded the trace. The reached
compression request supplies the canonical singleton frame bound. -/
def NativeTreeTurn (live : World → Prop) (b : NoteTree.Backend) (trace : IO.Ref (Array Json))
    (query : NoteTree.Wire.Query) (s : World) (correct : NoteTree.Wire.Result → Prop) : Prop :=
  ∃ result read answered finish,
    b.OwnerAt query.job.val s read ∧ b.DeliveredAt query result read answered ∧
    correct result ∧ NoteTree.TraceAt (some trace) query result answered finish ∧ live finish

def SelectedTreeTurns (live : World → Prop) (m : Meaning) (p : NU8Acceptance.Providers) (a : Setup)
    (b : Backend IO) (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (inputs : ShieldedState.Trees.Inputs) (s : World) : Prop :=
  SaplingTurns live m b sc (ShieldedState.Trees.saplingPlan inputs) s (fun request query start =>
    if p.localPedersen then At (b.sapling request) start (fun out t =>
      out = SaplingTreeStaged.idealExchange m.pedersen request ∧ live t)
    else NativeTreeTurn live p.sapling a.sapling query start fun result =>
      ∃ node, SaplingTree.parseResult (NoteTree.Wire.resultJson result) = .ok node ∧
        SaplingTreeStaged.idealExchange m.pedersen request = .ok [⟨request,node⟩]) ∧
  ∀ sapling t, SaplingTreeStaged.run b.sapling sc (ShieldedState.Trees.saplingPlan inputs) s =
      .ok (.ok (.ok sapling)) t →
    ActionTurns live m b mc (ShieldedState.Trees.modernPlan inputs) t (fun request query start =>
      if p.localSinsemilla then At (b.action request) start (fun out w =>
        out = NoteTreeStaged.idealExchange m.sinsemilla request ∧ live w)
      else NativeTreeTurn live p.action a.action query start fun result =>
        ∃ node, NoteTree.parseResult (NoteTree.Wire.resultJson result) = .ok node ∧
          NoteTreeStaged.idealExchange m.sinsemilla request = .ok [⟨request,node⟩])

theorem SelectedTreeTurns.realize {live m p a b sc mc inputs s}
    (channels : TreeChannels p a b) (turns : SelectedTreeTurns live m p a b sc mc inputs s) :
    TreePrimitives live m b sc mc inputs s := by
  constructor
  · intro rem i call resume start reached hs request selected query encoded fit
    have supplied := turns.1 rem i call resume start reached hs request selected query encoded fit
    cases mode : p.localPedersen
    · simp only [mode,Bool.false_eq_true,↓reduceIte] at supplied
      obtain ⟨result,read,answered,finish,owned,delivered,⟨node,decoded,meaning⟩,observed,alive⟩ := supplied
      rw [channels.sapling mode]
      exact ⟨_,finish,NoteTree.Backend.sapling_exchange_complete encoded owned delivered decoded observed,
        meaning.symm,alive⟩
    · simpa only [mode,↓reduceIte] using supplied
  · intro sapling entered afterSapling rem i call resume start reached hs request selected query encoded fit
    have supplied := turns.2 sapling entered afterSapling rem i call resume start reached hs request selected query encoded fit
    cases mode : p.localSinsemilla
    · simp only [mode,Bool.false_eq_true,↓reduceIte] at supplied
      obtain ⟨result,read,answered,finish,owned,delivered,⟨node,decoded,meaning⟩,observed,alive⟩ := supplied
      rw [channels.action mode]
      exact ⟨_,finish,NoteTree.Backend.action_exchange_complete encoded owned delivered decoded observed,
        meaning.symm,alive⟩
    · simpa only [mode,↓reduceIte] using supplied

abbrev SelectedTrees (live : World → Prop) (m : Meaning) (p : NU8Acceptance.Providers) (a : Setup)
    (b : Backend IO) (q : Scope) (x : Prescription)
    (authorize : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance))) (start : World) :=
  ∀ c w t, Demanded q x c → TreeReached b q authorize start c w t → live t →
    SelectedTreeTurns live m p a b (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs t

@[no_expose] def OrdinarySelectedTrees (live : World → Prop) (m : Meaning) (p : NU8Acceptance.Providers) (a : Setup)
    (b : Backend IO) (q : Scope) (x : Prescription) (start : World) :=
  SelectedTrees live m p a b q x (readOrdinary b) start

@[no_expose] def BatchSelectedTrees (live : World → Prop) (m : Meaning) (p : NU8Acceptance.Providers) (a : Setup)
    (b : BatchBackend IO) (q : Scope) (x : Prescription) (start : World) :=
  SelectedTrees live m p a b.ordinary q x (readBatch b) start

def Setup.realization (p : NU8Acceptance.Providers) : Parallel.Realization := NU8Acceptance.realization p

def Setup.scripts (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (id : String) (origin : Json) (c : Economics.Candidate) (cap : Nat) :
    IO (Except NU8Transparent.CollectFailure NU8Transparent.Collected) :=
  (a.engines p check session pool).scripts p.scripts id origin c.prepared cap

def Setup.bundles (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (limits : NU8MixedShieldedWire.Limits) (plan : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : IO (Except Failure (List MixedShielded.Evidence × List Json)) :=
  (a.engines p check session pool).bundles limits p.shielded plan trace

def Setup.recovery (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (c : Economics.Candidate) (trace : IO.Ref (List Json)) :
    IO (Except Failure Economics.Replies) :=
  (a.engines p check session pool).recovery p.recoveryMode p.shielded c.job trace

def Setup.preGate (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (plan : MixedShielded.Plan)
    (rows : List MixedShielded.Evidence) : Except Failure Unit :=
  match check with
  | none => (NU8Acceptance.shieldedCheck p plan rows).result
  | some _ => ActionLocalSelection.check session plan rows

def collectorId (session : Nat) (c : Economics.Candidate) : String :=
  s!"{session}:{c.original.input.job}"

def collectorOrigin (session : Nat) (c : Economics.Candidate) : Json :=
  Json.mkObj [("session",toJson session),("generation",toJson c.original.input.job),
    ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]

def readLimits (p : NU8Acceptance.Providers) (workers : Nat) : IO Parallel.Limits :=
  NU8Acceptance.planLimits p workers

/-- Serial collection stays at its entry world. Parallel collection uses
the actual limits read and the actual pool just created from this plan. -/
inductive PoolAt (p : NU8Acceptance.Providers) (session : Nat) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) (entry : World) : Option NU8ParallelPool.Pool → World → Prop where
  | serial (selected : p.workers = none) : PoolAt p session c plan entry none entry
  | parallel (selected : p.workers = some workers)
      (limits : readLimits p workers entry = .ok cap u)
      (opened : NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p) cap c plan) u =
        .ok pool t) : PoolAt p session c plan entry (some pool) t

def Setup.ScopeLogged (a : Setup) (session : Nat) (c : Economics.Candidate)
    (coins : Report.Document) (u v : World) : Prop :=
  NU8Acceptance.logScope a.log (collectorOrigin session c) c coins u = .ok () v

def Setup.ScriptsLogged (a : Setup) (scripts : NU8Transparent.Collected) (u v : World) : Prop :=
  NU8Acceptance.logTransparent a.log scripts u = .ok () v

def Setup.GatePassed (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (plan : MixedShielded.Plan) (rows : List MixedShielded.Evidence) (u v : World) : Prop :=
  a.gate p check session plan rows u = .ok (.ok ()) v

/-- Script receives the cap read *after* scope logging in the same collector.
The read and its predecessor are not repeatable services. -/
structure ScriptsAt (a : Setup) (p : NU8Acceptance.Providers) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : Report.Document) (cap : Nat) (s : World) : Prop where
  reached : ∃ body u, PoolAt p session c plan entry pool body ∧
    a.ScopeLogged session c coins body u ∧
    (p.oldTranscriptLimit.get : IO Nat) u = .ok cap s

def resetOld (p : NU8Acceptance.Providers) (old : OldScript.Transcript) : IO Unit :=
  unless old.records.isEmpty do p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes

def resetMixed (p : NU8Acceptance.Providers) (plan : MixedShielded.Plan) : IO Unit :=
  unless (MixedShielded.jobs plan).isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits

/-- Only the reached mixed collector may reset its captured quota. This is
not an ownership grant for arbitrary updates to the provider's limit ref. -/
structure MixedReadAt (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : Report.Document) (scripts : NU8Transparent.Collected) (limits : NU8MixedShieldedWire.Limits)
    (trace : IO.Ref (List Json)) (read : World) : Prop where
  reached : ∃ cap u v reset logged allocated,
    ScriptsAt a p session c plan entry pool coins cap u ∧
    a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap u = .ok (.ok scripts) v ∧
    resetOld p scripts.old v = .ok () reset ∧
    a.ScriptsLogged scripts reset logged ∧
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) logged = .ok trace allocated ∧
    (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) allocated = .ok limits read

/-- Early delivery records are tied to the exact original world, pool and
source. The live predicate does not imply the old and new cap refs agree. -/
structure BundleAt (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : Report.Document) (scripts : NU8Transparent.Collected) (limits : NU8MixedShieldedWire.Limits)
    (trace : IO.Ref (List Json)) (s : World) : Prop where
  reached : ∃ cap u v reset logged allocated read,
    ScriptsAt a p session c plan entry pool coins cap u ∧
    a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap u = .ok (.ok scripts) v ∧
    resetOld p scripts.old v = .ok () reset ∧
    a.ScriptsLogged scripts reset logged ∧
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) logged = .ok trace allocated ∧
    (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) allocated = .ok limits read ∧
    resetMixed p plan read = .ok () s

def noteBuffered (log : NU8Acceptance.Log) (rows : List Json) : IO Unit :=
  unless rows.isEmpty do log.modify (("shielded",toJson rows) :: ·)

def noteEmpty (log : NU8Acceptance.Log) (rows : List Json) : IO Unit :=
  if rows.isEmpty then log.modify (("shielded",toJson rows) :: ·) else pure ()

/-- Recovery is enabled after the real bundle delivery and the selected
authorization gate, not by an arbitrary successful collector result. -/
structure RecoveryAt (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : Report.Document) (scripts : NU8Transparent.Collected)
    (rows : List MixedShielded.Evidence × List Json) (trace : IO.Ref (List Json)) (s : World) : Prop where
  reached : ∃ limits bundleTrace u v buffered read logged gateAt allocAt,
    BundleAt a p check session c plan entry pool coins scripts limits bundleTrace u ∧
    a.bundles p check session pool limits plan bundleTrace u = .ok (.ok rows) v ∧
    (bundleTrace.get : IO (List Json)) v = .ok buffered read ∧
    noteBuffered a.log buffered read = .ok () logged ∧
    noteEmpty a.log rows.2 logged = .ok () gateAt ∧
    a.GatePassed p check session plan rows.1 gateAt allocAt ∧
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) allocAt = .ok trace s

/-- Proper effects and exact input coordinates of an ordinary collector.
The primitive family responses stay on the original prepared input. The
transparent readback guard and local shielded gates are stated separately
as computations on those same rows, before any `Answers` are assembled. -/
structure Delivery (live : World → Prop) (a : Setup) (p : NU8Acceptance.Providers)
    (check : Action) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan) (r : Answers)
    (entry : World) where
  pool : ∀ workers, p.workers = some workers →
    ∀ cap u, readLimits p workers entry = .ok cap u → live u →
      At (NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p) cap c plan))
        u (fun _ t => live t)
  report : ∀ pool u, PoolAt p session c plan entry (some pool) u → Live live pool.report
  coins : Report.Document
  coinReport : TypedCoinReport.reportDocument s!"{session}:{c.original.input.job}" c.prepared.request.parent
    c.prepared.proposal = .ok coins
  scripts : NU8Transparent.Collected
  scriptRows : scripts.answers = r.scripts ∧ scripts.old = r.old
  scriptDelivery : ∀ pool cap s, ScriptsAt a p session c plan entry pool coins cap s → live s →
    At (a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap)
      s (fun out t => out = .ok scripts ∧ live t)
  scriptReadback : Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true
  oldReset : ∀ pool cap u v, ScriptsAt a p session c plan entry pool coins cap u →
    a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap u =
      .ok (.ok scripts) v → live v → At (resetOld p scripts.old) v (fun _ t => live t)
  mixedReset : ∀ pool limits trace u, MixedReadAt a p check session c plan entry pool coins scripts limits trace u →
    live u → At (resetMixed p plan) u (fun _ t => live t)
  rows : List Json
  bundleDelivery : ∀ pool limits trace s, BundleAt a p check session c plan entry pool coins scripts limits trace s →
    live s → At (a.bundles p check session pool limits plan trace) s
      (fun out t => out = .ok (r.shielded,rows) ∧ live t)
  preGate : Setup.preGate p check session plan r.shielded = .ok ()
  recoveryDelivery : ∀ pool trace s, RecoveryAt a p check session c plan entry pool coins scripts (r.shielded,rows) trace s →
    live s → At (a.recovery p check session pool c trace) s (fun out t => out = .ok r.recovery ∧ live t)
  postGate : Setup.earlyGate p check = false → Setup.postPallas p = true →
    (RedPallas.inspect plan r.shielded).result = .ok ()

structure SetupWrites {live : World → Prop} (refs : References live) (a : Setup) : Prop where
  fields : refs.owns a.log.fields
  documents : refs.owns (logDocuments a.log)

private theorem collector_body {live a p check session c plan r entry} (refs : References live)
    (writes : SetupWrites refs a)
    (d : Delivery live a p check session c plan r entry)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger)
    (pool : Option NU8ParallelPool.Pool) {s : World} (owned : PoolAt p session c plan entry pool s)
    (hs : live s) :
    At (NU8Acceptance.collectWithGate (a.engines p check session pool) p session a.log
      (a.gate p check session) c plan) s (fun value t => value = .ok r ∧ live t) := by
  obtain ⟨ledger,done⟩ := checked
  have scriptsOk : (Transparent.checkLocal p.scripts.legacy.script c.prepared p.scripts.pq.identity
      d.scripts.answers d.scripts.old).mapError transparentError = .ok ledger := by
    rw [d.scriptRows.1,d.scriptRows.2]
    simp [Transparent.checkLocal,Transparent.guardResult,done,d.scriptReadback,Except.mapError]
  have gate : Service live (a.gate p check session plan r.shielded) (.ok ()) := by
    cases hc : check with
    | none =>
      have gateResult := d.preGate
      simp only [Setup.preGate,hc] at gateResult
      unfold Setup.gate NU8Acceptance.checkBeforeRecovery
      simp only [hc,gateResult]
      intro s hs
      split
      case' isTrue =>
        apply (refs.modify _ _ writes.fields s hs).bind
        intro _ t ht
        exact At.pure ⟨rfl,ht⟩
      exact At.pure ⟨rfl,hs⟩
    | some check =>
      have gateResult := d.preGate
      simp only [Setup.preGate,hc] at gateResult
      simp only [Setup.gate,hc,gateResult]
      exact Service.pure live (.ok () : Except Failure Unit)
  unfold NU8Acceptance.collectWithGate NU8Acceptance.withTransparent
  simp only [d.coinReport]
  have scopeLog : At (NU8Acceptance.logScope a.log (collectorOrigin session c) c d.coins) s
      (fun _ t => live t) := by
    unfold NU8Acceptance.logScope NU8Acceptance.Log.document
    apply (refs.modify _ _ writes.documents s hs).bind
    intro _ t ht
    exact refs.modify _ _ writes.fields t ht
  apply (At.capture scopeLog).bind
  intro ⟨⟩ t ⟨logged,ht⟩
  apply (At.capture (refs.read p.oldTranscriptLimit t ht)).bind
  intro cap u ⟨read,hu⟩
  have scriptsAt : ScriptsAt a p session c plan entry pool d.coins cap u :=
    ⟨s,t,owned,logged,read⟩
  apply (At.capture (d.scriptDelivery pool cap u scriptsAt hu)).bind
  intro rows v ⟨ranScripts,hrows,hv⟩
  subst rows
  simp only [pure_bind,join_when,join_unless]
  have oldReset := d.oldReset pool cap u v scriptsAt ranScripts hv
  apply (At.capture oldReset).bind
  intro ⟨⟩ w ⟨resetDone,hw⟩
  rw [io_pure_bind]
  have recordScripts : At (NU8Acceptance.logTransparent a.log d.scripts) w (fun _ t => live t) := by
    unfold NU8Acceptance.logTransparent NU8Acceptance.Log.document
    apply (refs.modify _ _ writes.documents w hw).bind
    intro _ t ht
    exact refs.modify _ _ writes.fields t ht
  apply (At.capture recordScripts).bind
  intro ⟨⟩ z ⟨scriptLogged,hz⟩
  try simp only [scriptsOk]
  apply (At.capture (refs.alloc ([] : List Json) z hz)).bind
  intro trace a₁ ⟨allocated,h₁⟩
  apply (At.capture (refs.read p.shieldedLimits a₁ h₁)).bind
  intro limits a₂ ⟨limitsRead,h₂⟩
  try simp only [join_unless]
  have mixedRead : MixedReadAt a p check session c plan entry pool d.coins d.scripts limits trace a₂ :=
    ⟨cap,_,v,w,z,a₁,scriptsAt,ranScripts,resetDone,scriptLogged,allocated,limitsRead⟩
  have reset := d.mixedReset pool limits trace a₂ mixedRead h₂
  apply (At.capture reset).bind
  intro ⟨⟩ a₃ ⟨limitsReset,h₃⟩
  have bundleAt : BundleAt a p check session c plan entry pool d.coins d.scripts limits trace a₃ :=
    ⟨cap,_,v,w,z,a₁,a₂,scriptsAt,ranScripts,resetDone,scriptLogged,allocated,limitsRead,limitsReset⟩
  apply (At.capture (d.bundleDelivery pool limits trace a₃ bundleAt h₃)).bind
  intro reply a₄ ⟨ranBundle,hreply,h₄⟩
  subst reply
  apply (At.capture (refs.read trace a₄ h₄)).bind
  intro rows a₅ ⟨buffered,h₅⟩
  simp only [pure_bind,join_when,join_unless]
  have bufferedLog : At (noteBuffered a.log rows) a₅ (fun _ t => live t) := by
    unfold noteBuffered
    split <;> first | exact refs.modify _ _ writes.fields a₅ h₅ | exact At.pure h₅
  apply (At.capture bufferedLog).bind
  intro ⟨⟩ a₆ ⟨bufferLogged,h₆⟩
  try simp only [io_pure_bind,join_when,join_unless]
  have emptyLog : At (noteEmpty a.log d.rows) a₆ (fun _ t => live t) := by
    unfold noteEmpty
    split <;> first | exact refs.modify _ _ writes.fields a₆ h₆ | exact At.pure h₆
  apply (At.capture emptyLog).bind
  intro ⟨⟩ a₇ ⟨emptyLogged,h₇⟩
  apply (At.capture (gate a₇ h₇)).bind
  intro verdict a₈ ⟨ranGate,hverdict,h₈⟩
  subst verdict
  apply (At.capture (refs.alloc ([] : List Json) a₈ h₈)).bind
  intro recoveryTrace a₉ ⟨opened,h₉⟩
  have recoveryAt : RecoveryAt a p check session c plan entry pool d.coins d.scripts
      (r.shielded,d.rows) recoveryTrace a₉ :=
    ⟨limits,trace,a₃,a₄,rows,a₅,a₆,a₇,a₈,bundleAt,ranBundle,buffered,bufferLogged,emptyLogged,ranGate,opened⟩
  apply (d.recoveryDelivery pool recoveryTrace a₉ recoveryAt h₉).bind
  intro recovered a₁₀ ⟨hrecovered,h₁₀⟩
  subst recovered
  io_ref refs at a₁₀ using h₁₀; intro _ a₁₁ h₁₁
  apply (refs.modify _ _ writes.fields a₁₁ h₁₁).bind
  intro _ a₁₂ h₁₂
  exact At.pure ⟨by cases r; simp [Except.map,d.scriptRows.1,d.scriptRows.2],h₁₂⟩

private theorem collector_service {live a p check session c plan r s} (refs : References live)
    (writes : SetupWrites refs a)
    (d : Delivery live a p check session c plan r s)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger)
    (hs : live s) :
    At (a.workerCollector p check session c plan) s (fun value t => value = .ok r ∧ live t) := by
  rw [a.workerCollector_eq]
  unfold Setup.collector
  cases h : p.workers with
  | none => exact collector_body refs writes d checked none (.serial h) hs
  | some workers =>
    have limits : At (readLimits p workers) s (fun _ t => live t) := by
      unfold readLimits NU8Acceptance.planLimits
      io_ref refs at s using hs; intro _ u hu
      io_ref refs at u using hu; intro _ v hv
      exact At.pure hv
    apply (At.capture limits).bind
    intro limits u ⟨read,hu⟩
    apply (At.capture (d.pool workers h limits u read hu)).bind
    intro pool v ⟨opened,hv⟩
    have owned : PoolAt p session c plan s (some pool) v := .parallel h read opened
    apply at_finally (collector_body refs writes d checked (some pool) owned hv)
    intro result w ⟨same,hw⟩
    apply (d.report pool v owned w hw).bind
    intro _ z hz
    exact (refs.modify _ _ writes.fields z hz).weaken fun _ _ ht => ⟨same,ht⟩

theorem Delivery.realize {live a p check session c plan r rows s} (refs : References live)
    (writes : SetupWrites refs a) (observations : ∀ row ∈ rows.toList, refs.owns row)
    (d : Delivery live a p check session c plan r s)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger)
    (hs : live s) :
    At ((a.backend p check session rows).collect c plan) s (fun value t => value = .ok r ∧ live t) := by
  have raw := collector_service refs writes d checked hs
  have base : At ((a.base p check session).collect c plan) s (fun value t => value = .ok r ∧ live t) := by
    unfold Setup.base
    split <;> exact raw
  have inspected (gate : Setup.earlyGate p check = false) (enabled : Setup.postPallas p = true) :
      At ((RedPallas.withObserver (rows.elim (fun _ => pure ()) NU8RedPallas.observe)
        (a.base p check session)).collect c plan) s (fun value t => value = .ok r ∧ live t) := by
    simp only [RedPallas.withObserver,RedPallas.collect]
    apply base.bind
    intro value u ⟨got,hu⟩
    subst value
    have observe : Service live
        (rows.elim (fun _ => pure ()) NU8RedPallas.observe (RedPallas.inspect plan r.shielded).observations) () := by
      cases rows with
      | none => exact Service.pure live ()
      | some row =>
        simp only [Option.elim,NU8RedPallas.observe]
        intro s hs
        exact (refs.write _ _ (observations row (by simp)) s hs).weaken (fun _ _ h => ⟨rfl,h⟩)
    apply (observe u hu).bind
    intro _ v ⟨_,hv⟩
    rw [d.postGate gate enabled]
    exact At.pure ⟨rfl,hv⟩
  unfold Setup.backend
  cases gate : Setup.earlyGate p check with
  | true =>
    simp only [gate,↓reduceIte,Setup.actionTree]
    split <;> exact base
  | false =>
    cases sinsemilla : p.localSinsemilla with
    | false =>
      cases compare : p.redpallas.isSome
      · simpa only [gate,sinsemilla,compare,Bool.false_eq_true,↓reduceIte] using base
      · simpa only [gate,sinsemilla,compare,Bool.false_eq_true,↓reduceIte] using
          inspected gate (by simp [Setup.postPallas,sinsemilla,compare])
    | true =>
      simpa only [gate,sinsemilla,Bool.false_eq_true,↓reduceIte,ProtocolSinsemilla.backend,
        ProtocolSinsemilla.withLocalTree,RedPallas.withObserver] using
          inspected gate (by simp [Setup.postPallas,sinsemilla])

/-- Pure condition of the actual local profile wrapper. It is not a
successful-tree or validator premise. -/
def Profile (p : NU8Acceptance.Providers) (q : Scope) : Prop :=
  p.localPedersen = true → ConcretePedersen.checkProfile q.before.profile = true

private theorem checked_run {p : NU8Acceptance.Providers} {q : Scope} {validate : IO (Except Failure (Ready q))}
    {s : World} {post : Except Failure (Ready q) → World → Prop} (profile : Profile p q)
    (ok : At validate s post) : At (try
      if p.localPedersen then ProtocolPedersen.withProfile q validate else validate
      catch _ => pure (.error (.operational "native exchange"))) s post := by
  apply at_catch _
  cases h : p.localPedersen with
  | false => simpa only [h,Bool.false_eq_true,↓reduceIte] using ok
  | true => simpa only [h,↓reduceIte,ProtocolPedersen.withProfile,profile h] using ok

/-- Setup availability allocates private cells; it grants neither another
round nor retirement of any provider in an unrelated world. -/
structure Effects (_p : NU8Acceptance.Providers) (live : World → Prop) where
  refs : References live

/-- The actual serial allocations for a single attempt. The result is not
available again from the post-world; a retry must supply its own transition. -/
structure RoundSetup (p : NU8Acceptance.Providers) (live : World → Prop) (s : World) (job : Nat) where
  width : job < 2 ^ 64
  middle : World
  finish : World
  sapling : p.sapling.allocateJob s = .ok (.ok job) middle
  action : p.action.allocateJob middle = .ok (.ok job) finish
  ready : live finish

/-- The pure initialization data is part of the attempt, not a second choice
of original owner, source or context. -/
private def initialLog (q : Scope) (job : Nat) : NU8Acceptance.Fields :=
  [("generation",toJson q.input.job),("treeJob",toJson job),
    ("profile",.str q.before.profile.profileSha256),("receivedAt",toJson q.receivedAt),
    ("height",toJson (q.before.height + 1)),("parent",.str q.before.tip.displayHex)]

/-- Exact initializations of the cells used by the worker's backend. -/
def Setup.allocate (q : Scope) (job : Nat) : IO Setup := do
  let s ← IO.mkRef #[]
  let a ← IO.mkRef #[]
  let stages ← IO.mkRef (#[] : Array String)
  let log ← NU8Acceptance.Log.create (initialLog q job)
  let jubjub ← IO.mkRef #[]
  let localSapling ← IO.mkRef #[]
  let pallas ← IO.mkRef #[]
  pure ⟨job,s,a,stages,log,jubjub,localSapling,pallas⟩

/-- Bind a proof context to the actual paired round and the actual per-attempt
cells. The optional RedPallas observations are allocated only on their route. -/
structure SetupReach (p : NU8Acceptance.Providers) (live : World → Prop) (q : Scope)
    (entry : World) (job : Nat) (a : Setup) (s : World) : Prop where
  allocated : ∃ rounds : RoundSetup p live entry job, Setup.allocate q job rounds.finish = .ok a s
  job_eq : a.job = job

inductive ObservationAt (p : NU8Acceptance.Providers) (check : Action) :
    World → Option (IO.Ref Json) → World → Prop where
  | plain (skip : Setup.earlyGate p check = true ∨ Setup.postPallas p = false) : ObservationAt p check s none s
  | post (chosen : Setup.earlyGate p check = false ∧ Setup.postPallas p = true)
      (allocated : (IO.mkRef (Json.arr #[]) : IO (IO.Ref Json)) s = .ok rows t) :
      ObservationAt p check s (some rows) t

private theorem bind_at_ok {x : IO α} {next : α → IO β} {s : World} {a : α} {t : World}
    (ran : x s = .ok a t) : (x >>= next) s = next a t := by
  change EST.bind x next s = _
  simp only [EST.bind,ran]

private theorem record_compatibility {live : World → Prop} {traces : IO.Ref (Array Json)}
    (output : RecordOutput live traces none) (row : Report.AttemptRecord) {s : World}
    (initial : live s) {next : Unit → IO α} {post : α → World → Prop}
    (tail : ∀ t, live t → At (next ()) t post) :
    At (Report.collect row.document >>= fun j => traces.modify (·.push j) >>= next) s post := by
  rw [← io_bind_assoc]
  exact (output row s initial).bind fun ⟨⟩ t ht => tail t ht

syntax "attempt_tail " term " recording " term " into " term " at " term " with " term " and " term : tactic

macro_rules
  | `(tactic| attempt_tail $e recording $out into $traces at $w with $hw and $hr) =>
    `(tactic| (try simp only [io_pure_bind,NU8Acceptance.Log.get,NU8Acceptance.Log.modify]); first
      | exact At.pure ⟨$hw,$hr⟩
      | (apply record_compatibility $out _ $hw
         intro _ liveNext
         exact At.pure ⟨liveNext,$hr⟩)
      | (apply (note_record $traces $out _ $w $hw).bind
         intro _ next liveNext
         exact At.pure ⟨liveNext,$hr⟩)
      | (apply ($out _ $w $hw).bind
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (io_ref ($e).refs at $w using $hw
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (split <;> attempt_tail $e recording $out into $traces at $w with $hw and $hr))

/-- The refusal can close only after the actual failed core and its
diagnostic prefix. A prefix never contains a provider operation or a
write to an unowned reference. -/
inductive DiagnosticReach {live : World → Prop} (refs : References live) (start : World) :
    World → Prop where
  | here : DiagnosticReach refs start start
  | read {α : Type} {cell : IO.Ref α} {value : α} : DiagnosticReach refs start before →
      (cell.get : IO α) before = .ok value after → DiagnosticReach refs start after
  | update {α : Type} {cell : IO.Ref α} {update : α → α} : DiagnosticReach refs start before →
      refs.owns cell → (cell.modify update : IO Unit) before = .ok () after → DiagnosticReach refs start after

def closeRefused (p : NU8Acceptance.Providers) : IO Unit :=
  NU8Acceptance.close p

private def ErrorCleanup {live : World → Prop} (refs : References live) (p : NU8Acceptance.Providers)
    (r : Except Failure (Ready q)) (start : World) : Prop :=
  ∀ f, r = .error f → ∀ u, DiagnosticReach refs start u → live u →
    At (closeRefused p) u (fun _ t => live t)

private theorem append_diagnostic_read {live : World → Prop} (refs : References live)
    {α β : Type} {cell : IO.Ref α} {start s : World} {next : α → IO β} {post : β → World → Prop}
    (path : DiagnosticReach refs start s) (initial : live s)
    (tail : ∀ v t, DiagnosticReach refs start t → live t → At (next v) t post) :
    At ((cell.get : IO α) >>= next) s post := by
  obtain ⟨v,t,ran,alive⟩ := refs.read cell s initial
  exact At.bind (p := fun got atWorld => got = v ∧ atWorld = t) ⟨v,t,ran,rfl,rfl⟩ fun got atWorld h => by
    obtain ⟨gotEq,worldEq⟩ := h
    subst got atWorld
    exact tail v t (.read path ran) alive

private theorem append_diagnostic_update {live : World → Prop} (refs : References live)
    {α β : Type} {cell : IO.Ref α} {update : α → α} {start s : World} {next : Unit → IO β}
    {post : β → World → Prop}
    (path : DiagnosticReach refs start s) (initial : live s) (owns : refs.owns cell)
    (tail : ∀ t, DiagnosticReach refs start t → live t → At (next ()) t post) :
    At ((cell.modify update : IO Unit) >>= next) s post := by
  obtain ⟨⟨⟩,t,ran,alive⟩ := refs.modify cell update owns s initial
  exact At.bind (p := fun _ u => u = t) ⟨(),t,ran,rfl⟩ fun _ u h => by
    subst u
    exact tail t (.update path owns ran) alive

syntax "attempt_close " term " recording " term " into " term " at " term " with " term " and " term
  " via " term " using " term : tactic

macro_rules
  | `(tactic| attempt_close $e recording $out into $traces at $w with $hw and $hr via $path using $cleanup) =>
    `(tactic| (try simp only [io_pure_bind,NU8Acceptance.Log.get,NU8Acceptance.Log.modify]); first
      | (apply append_diagnostic_read ($e).refs $path $hw
         intro _ next reached liveNext
         attempt_close $e recording $out into $traces at next with liveNext and $hr
           via reached using $cleanup)
      | (apply append_diagnostic_update ($e).refs $path $hw (by assumption)
         intro next reached liveNext
         attempt_close $e recording $out into $traces at next with liveNext and $hr
           via reached using $cleanup)
      | (apply ($cleanup _ rfl $w $path $hw).bind
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (split <;> attempt_close $e recording $out into $traces at $w with $hw and $hr via $path using $cleanup))
local macro "attempt_diag " result:ident " at " state:ident " using " hl:ident ", " hp:ident ", " close:ident
    " providers " p:ident ", " effects:ident " recording " record:ident ", "
    out:ident ", " traces:ident " via " path:term : tactic =>
  `(tactic|
    cases hS : ($p).localSapling <;>
      (try contradiction) <;> (cases ($result) with
      | error reason =>
        cases ($record) <;>
          (try simp only [hS,Option.isSome_none,Option.isSome_some,
            Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte,io_pure_bind]) <;>
          attempt_close $effects recording $out into $traces at $state with $hl and $hp
            via $path using $close
      | ok verified =>
        cases ($record) <;>
          (try simp only [hS,Option.isSome_none,Option.isSome_some,
            Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte,io_pure_bind]) <;>
          attempt_tail $effects recording $out into $traces at $state with $hl and $hp))

/-- Name the common diagnostic continuation of every maintained worker arm
for proof reduction. The adapter below checks its equality to each actual
continuation; this is not a second runtime implementation. -/
private def finishAttempt (p : NU8Acceptance.Providers) (localSinsemilla : Bool) (check : Action) (a : Setup)
    (q : Scope) (traces : IO.Ref (Array Json)) (record : Option Recorder)
    (result : Except Failure (Ready q)) : IO (Except Failure (Ready q)) := do
  let logged ← a.log.get
  let origin : NU8Acceptance.Fields := if logged.any (fun field => field.1 == "scope") then [] else
    [("earlySource", .str (WireV7.Transport.encodeHex (Digest.sha q.input.cursor.bytes).val))]
  let fields := [("sapling",.arr (← a.sapling.get)),("action",.arr (← a.action.get)),
    ("stages",toJson (← a.stages.get))] ++ origin ++ logged
  let fields ← if p.localSapling.isSome then do
      let localRows ← a.localSapling.get
      pure ([("saplingProofMode",Json.str "local-sapling"),("localSapling",Json.arr localRows)] ++ fields)
    else pure fields
  let fields := if check.isSome then
    let rows := logged.foldl (fun rows (key,row) => if key == NU8Acceptance.actionObservationKey then row :: rows else rows) []
    [("actionAuthorizationMode",.str "local-action-authorization"),("localAction",toJson rows)] ++
      fields.filter (fun (key,_) => key != NU8Acceptance.actionObservationKey)
    else fields
  let fields := if localSinsemilla then ("actionMode",.str "local-sinsemilla") :: fields else fields
  let fields := if p.localPedersen then ("saplingTreeMode",.str "local-pedersen") :: fields else fields
  let script := p.scripts.legacy.script
  let fields := if script.enabled then ("scriptMode",.str script.name) :: fields else fields
  let fields := NU8Acceptance.releaseOperations p check fields
  let details ← match result with
    | .ok verified => pure [("status",.str "ok"),("charges",NU8Acceptance.charges verified.charges)]
    | .error e => do
      NU8Acceptance.close p
      pure [("status",.str (NU8Acceptance.failure e).1),("reason",.str (NU8Acceptance.failure e).2)]
  let trace : Report.AttemptRecord := ⟨.mkObj (details ++ fields), ← a.log.documents.get⟩
  match record with
  | none =>
    let j ← Report.collect trace.document
    traces.modify (·.push j)
  | some emit => emit trace
  return result

private theorem finish_at {live p localSinsemilla check a q traces record result start s}
    {P : Except Failure (Ready q) → Prop} (e : Effects p live) (output : RecordOutput live traces record)
    (path : DiagnosticReach e.refs start s) (initial : live s) (post : P result)
    (cleanup : ErrorCleanup e.refs p result start) :
    At (finishAttempt p localSinsemilla check a q traces record result) s (fun r t => live t ∧ P r) := by
  unfold finishAttempt
  attempt_diag result at s using initial, post, cleanup providers p, e recording record, output, traces via path

/-- The primitive output of the selected core, abstracted only within the
adapter proof. Public entrypoints discharge it with the core's theorems. -/
private def Core (live : World → Prop) (refs : References live) (p : NU8Acceptance.Providers)
    (action : Action) (session : Nat) (q : Scope) (entry : World) (job : Nat)
    (P : Except Failure (Ready q) → Prop) : Prop :=
  ∀ (a : Setup) u, SetupReach p live q entry job a u → SetupWrites refs a →
    ∀ observations s, ObservationAt p action u observations s →
      (∀ ref ∈ observations.toList, refs.owns ref) → live s →
      At (validateM (a.backend p action session observations) q) s
        (fun r t => live t ∧ P r ∧ ErrorCleanup refs p r t)

set_option maxHeartbeats 500000 in
/-- Ordinary selection does not enter the batch collector. The native or
local Action and Sapling authorization modes use the selected real core;
all observations stay at the exact worlds where they were produced. -/
private theorem ordinary_run {p : NU8Acceptance.Providers} {check : Action} {session traces record q s live P}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false)
    (actionMode : ActionMode p check)
    (profile : Profile p q) (e : Effects p live) {job : Nat} (rounds : RoundSetup p live s job)
    (core : Core live e.refs p check session q s job P) (output : RecordOutput live traces record) :
    At (NU8Acceptance.attemptWithAction p session traces id none
      (check.map fun c => (c,none)) q record) s (fun r t => live t ∧ P r) := by
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  simp only [noConflict,Bool.false_eq_true,↓reduceIte]
  refine At.bind (p := fun j u => j = .ok job ∧ u = rounds.middle)
    ⟨_,_,rounds.sapling,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun j u => j = .ok job ∧ u = rounds.finish)
    ⟨_,_,rounds.action,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  let s₂ := rounds.finish
  have l₂ := rounds.ready
  simp only [BEq.rfl,↓reduceIte]
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₂ l₂)).bind
  intro sapling s₃ ⟨rS,l₃⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₃ l₃)).bind
  intro action s₄ ⟨rA,l₄⟩
  apply (At.capture (e.refs.alloc (#[] : Array String) s₄ l₄)).bind
  intro stages s₅ ⟨rStages,l₅⟩
  apply (At.capture (log_alloc_owned e.refs _ s₅ l₅)).bind
  intro log s₆ ⟨rLog,fieldsOwned,docsOwned,l₆⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₆ l₆)).bind
  intro jubjub s₇ ⟨rJ,l₇⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₇ l₇)).bind
  intro localSapling s₈ ⟨rLS,l₈⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₈ l₈)).bind
  intro pallas s₉ ⟨rP,l₉⟩
  let a : Setup := ⟨job,sapling,action,stages,log,jubjub,localSapling,pallas⟩
  have allocated : Setup.allocate q job s₂ = .ok a s₉ := by
    unfold Setup.allocate initialLog
    rw [bind_at_ok rS,bind_at_ok rA,bind_at_ok rStages,bind_at_ok rLog,
      bind_at_ok rJ,bind_at_ok rLS,bind_at_ok rP]
    rfl
  have reached : SetupReach p live q s job a s₉ := ⟨⟨rounds,allocated⟩,rfl⟩
  have use (rows : Option (IO.Ref Json)) (t : World) (started : ObservationAt p check s₉ rows t)
      (owned : ∀ ref ∈ rows.toList, e.refs.owns ref) (available : live t) :=
    checked_run profile (core a s₉ reached ⟨fieldsOwned,docsOwned⟩ rows t started owned available)
  cases hc : check with
  | some ck =>
    simp only [hc,Option.map_some,Option.isSome_some,Option.isNone_some,Bool.false_and,Bool.true_or,↓reduceIte,id_eq]
    have gateAt : Setup.earlyGate p check = true := by simp [Setup.earlyGate,hc]
    have entered := use none s₉ (.plain (.inl gateAt)) (by simp) l₉
    simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_some,Bool.true_or,↓reduceIte] at entered
    apply entered.bind
    intro result w ⟨hw,hr,cleanup⟩
    cases jubjubMode : p.localRedJubjub
    · simp only [jubjubMode,Bool.false_eq_true,↓reduceIte,io_pure_bind]
      change At (finishAttempt p p.localSinsemilla (some ck) a q traces record result) w _
      exact finish_at e output .here hw hr cleanup
    · simp only [jubjubMode,Bool.false_eq_true,↓reduceIte,io_pure_bind,NU8Acceptance.Log.modify]
      apply append_diagnostic_read e.refs .here hw
      intro _ u reached hu
      apply append_diagnostic_update e.refs reached hu fieldsOwned
      intro t noted ht
      change At (finishAttempt p p.localSinsemilla (some ck) a q traces record result) t _
      exact finish_at e output noted ht hr cleanup
  | none =>
    simp only [hc,Option.map_none,Option.isSome_none,Bool.false_or,Option.isNone_none,Bool.true_and,id_eq]
    by_cases localAuth : (p.localRedJubjub || p.localSapling.isSome) = true
    · simp only [localAuth,↓reduceIte,EarlyReturn.runK]
      have gateAt : Setup.earlyGate p check = true := by simp [Setup.earlyGate,hc,localAuth]
      have entered := use none s₉ (.plain (.inl gateAt)) (by simp) l₉
      simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,localAuth,Bool.true_or,↓reduceIte,
        a,Setup.actionTree,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
        Option.isNone_none,Bool.true_and] at entered
      apply entered.bind
      intro result w ⟨hw,hr,cleanup⟩
      rw [show (p.localSinsemilla || p.redpallas.isSome) = Setup.postPallas p from rfl]
      cases jubjubMode : p.localRedJubjub <;> cases pallasMode : Setup.postPallas p <;>
        simp only [jubjubMode,pallasMode,Bool.false_eq_true,↓reduceIte,io_pure_bind,NU8Acceptance.Log.modify]
      · change At (finishAttempt p p.localSinsemilla none a q traces record result) w _
        exact finish_at e output .here hw hr cleanup
      · apply append_diagnostic_read e.refs .here hw
        intro _ u reached hu
        apply append_diagnostic_update e.refs reached hu fieldsOwned
        intro t noted ht
        change At (finishAttempt p p.localSinsemilla none a q traces record result) t _
        exact finish_at e output noted ht hr cleanup
      · apply append_diagnostic_read e.refs .here hw
        intro _ u reached hu
        apply append_diagnostic_update e.refs reached hu fieldsOwned
        intro t noted ht
        change At (finishAttempt p p.localSinsemilla none a q traces record result) t _
        exact finish_at e output noted ht hr cleanup
      · apply append_diagnostic_read e.refs .here hw
        intro _ u reached hu
        apply append_diagnostic_update e.refs reached hu fieldsOwned
        intro t noted ht
        apply append_diagnostic_read e.refs noted ht
        intro _ v seen hv
        apply append_diagnostic_update e.refs seen hv fieldsOwned
        intro z final hz
        change At (finishAttempt p p.localSinsemilla none a q traces record result) z _
        exact finish_at e output final hz hr cleanup
    · have notLocal := Bool.eq_false_iff.mpr localAuth
      simp only [notLocal,Bool.false_eq_true,↓reduceIte]
      by_cases gate : NU8Acceptance.gateBeforeRecovery p = true
      · simp only [gate,↓reduceIte,EarlyReturn.runK]
        have gateAt : Setup.earlyGate p check = true := by simp [Setup.earlyGate,hc,gate]
        have entered := use none s₉ (.plain (.inl gateAt)) (by simp) l₉
        simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,gate,↓reduceIte,
          a,Setup.actionTree,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
          Option.isNone_none,Bool.true_and] at entered
        apply entered.bind
        intro result w ⟨hw,hr,cleanup⟩
        change At (finishAttempt p p.localSinsemilla none a q traces record result) w _
        exact finish_at e output .here hw hr cleanup
      · have notGate := Bool.eq_false_iff.mpr gate
        simp only [notGate,Bool.false_eq_true,↓reduceIte]
        cases h : p.localSinsemilla with
        | false =>
          simp only [h,↓reduceIte,Bool.false_eq_true,EarlyReturn.runK]
          have gateAt : Setup.earlyGate p check = false := by simp [Setup.earlyGate,hc,notLocal,notGate]
          cases comparison : p.redpallas with
          | none =>
            simp only [comparison]
            have entered := use none s₉ (.plain (.inr (by simp [Setup.postPallas,h,comparison]))) (by simp) l₉
            simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,notGate,
              Bool.false_eq_true,h,↓reduceIte,a,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
              comparison,Option.isSome_none,Option.isNone_none,Bool.true_and,Bool.or_false] at entered
            apply entered.bind
            intro result w ⟨hw,hr,cleanup⟩
            change At (finishAttempt p false none a q traces record result) w _
            exact finish_at e output .here hw hr cleanup
          | some f =>
            simp only [comparison,actionMode.comparison f comparison,io_bind_assoc]
            apply (At.capture (e.refs.allocOwned (Json.arr #[]) s₉ l₉)).bind
            intro rows u ⟨made,rowsOwned,hu⟩
            have owns : ∀ ref ∈ (some rows).toList, e.refs.owns ref := by simpa using rowsOwned
            have enabled : Setup.postPallas p = true := by simp [Setup.postPallas,h,comparison]
            have entered := use (some rows) u (.post ⟨gateAt,enabled⟩ made) owns hu
            simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,notGate,
              Bool.false_eq_true,h,↓reduceIte,a,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
              comparison,Option.isSome_some,Option.isNone_none,Bool.true_and,Bool.or_false,NU8RedPallas.observed] at entered
            apply entered.bind
            intro result w ⟨hw,hr,cleanup⟩
            simp only [NU8Acceptance.Log.modify,io_pure_bind]
            apply append_diagnostic_read e.refs .here hw
            intro _ u reached hu
            apply append_diagnostic_update e.refs reached hu fieldsOwned
            intro v noted hv
            change At (finishAttempt p false none a q traces record result) v _
            exact finish_at e output noted hv hr cleanup
        | true =>
          simp only [h,↓reduceIte,EarlyReturn.runK,io_bind_assoc,ProtocolSinsemilla.validateM]
          apply (At.capture (e.refs.allocOwned (Json.arr #[]) s₉ l₉)).bind
          intro rows u ⟨made,rowsOwned,hu⟩
          have gateAt : Setup.earlyGate p check = false := by simp [Setup.earlyGate,hc,notLocal,notGate]
          have owns : ∀ ref ∈ (some rows).toList, e.refs.owns ref := by simpa using rowsOwned
          have enabled : Setup.postPallas p = true := by simp [Setup.postPallas,h]
          have entered := use (some rows) u (.post ⟨gateAt,enabled⟩ made) owns hu
          simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,notGate,
            Bool.false_eq_true,h,↓reduceIte,a,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
            Option.isNone_none,Bool.true_and,Bool.or_false] at entered
          apply entered.bind
          intro result w ⟨hw,hr,cleanup⟩
          simp only [NU8Acceptance.Log.modify,io_pure_bind]
          apply append_diagnostic_read e.refs .here hw
          intro _ u reached hu
          apply append_diagnostic_update e.refs reached hu fieldsOwned
          intro v noted hv
          change At (finishAttempt p true none a q traces record result) v _
          exact finish_at e output noted hv hr cleanup

/-- Snapshot the actual handle once. An installed but disabled owner does
not reserve any batch tickets; no owner is manufactured for the default
case. -/
def Individual (p : NU8Acceptance.Providers) (live : World → Prop) (s : World) : Prop :=
  ∀ h, p.batch = some h →
    At (NU8BatchOwner.mode h) s (fun mode t => mode = none ∧ live t)

inductive Individual.Entered (p : NU8Acceptance.Providers) (s : World) : World → Prop where
  | absent (selected : p.batch = none) : Entered p s s
  | disabled (selected : p.batch = some h) (read : NU8BatchOwner.mode h s = .ok none t) : Entered p s t

set_option maxHeartbeats 1500000 in
private theorem selected_ordinary {p : NU8Acceptance.Providers} {check : Action}
    {session traces record q s live} {P : Except Failure (Ready q) → Prop} (actionMode : ActionMode p check)
    (individual : Individual p live s) (initial : live s)
    (body : ∀ t, Individual.Entered p s t → live t → At (NU8Acceptance.attemptWithAction p session traces id none
      (check.map fun c => (c,none)) q record) t (fun r u => live u ∧ P r)) :
    At (selectedWorker p check session traces record q) s (fun r t => live t ∧ P r) := by
  cases record with
  | none =>
    cases check with
    | none =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,NU8Acceptance.attemptSelected]
      cases h : p.batch with
      | none => exact body s (.absent h) initial
      | some handle =>
        simp only [h]
        apply (At.capture (individual handle h)).bind
        intro mode t ⟨read,disabled,ht⟩
        subst mode
        exact body t (.disabled h read) ht
    | some check =>
      have compatible : p.redpallas.isSome = false := by simpa using actionMode.compatible
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,compatible,Bool.false_eq_true,↓reduceIte]
      cases h : p.batch with
      | none => exact body s (.absent h) initial
      | some handle =>
        simp only [h]
        apply (At.capture (individual handle h)).bind
        intro mode t ⟨read,disabled,ht⟩
        subst mode
        exact body t (.disabled h read) ht
  | some emit =>
    simp only [selectedWorker,NU8Acceptance.attemptRecordAuthorized,actionMode.compatible,Bool.false_eq_true,↓reduceIte]
    cases h : p.batch with
    | none => exact body s (.absent h) initial
    | some handle =>
      simp only [h]
      apply (At.capture (individual handle h)).bind
      intro mode t ⟨read,disabled,ht⟩
      subst mode
      exact body t (.disabled h read) ht

/-- Production invocation with no opt-in quota use. The provider premises
are on the exact selected header/tree primitives and ordered collectors,
never on a returned `Ready` ticket. -/
theorem individual_complete {p : NU8Acceptance.Providers} {check : Action} {m q x plan r session traces record s live job}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p check)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live s)
    (rounds : ∀ t, Individual.Entered p s t → RoundSetup p live t job)
    (source : Acceptance.Admitted m q x plan p.scripts.pq.identity r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (primitives : ∀ entry, Individual.Entered p s entry → ∀ (a : Setup) u, SetupReach p live q entry job a u →
      ∀ rows t, ObservationAt p check u rows t →
        Services live m (a.backend p check session rows) q x ∧
        OrdinarySelectedTrees live m p a (a.backend p check session rows) q x t)
    (collect : ∀ entry, Individual.Entered p s entry → ∀ (a : Setup) u, SetupReach p live q entry job a u →
      ∀ rows t, ObservationAt p check u rows t → ∀ c, Demanded q x c →
      ∀ v, CollectReached (a.backend p check session rows) q t c x.header v →
      Delivery live a p check session c plan r v)
    (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ ∃ out, result = .ok out ∧ out.after = x.after q.before ∧ out.assurance.entries = []) := by
  apply selected_ordinary actionMode individual initial
  intro entry entered _
  apply ordinary_run noConflict actionMode profile e (rounds entry entered) _ output
  intro a u reached writes rows t observed owned ht
  have ⟨services,trees⟩ := primitives entry entered a u reached rows t observed
  refine (ordinary_complete services ((a.build_eq p check session rows).symm ▸ source) prior initialS initialM time
    (fun c w t demand atTrees alive => (trees c w t demand atTrees alive).realize (a.channels p check session rows))
    ?_ ht).weaken ?_
  · intro c demand v hv opened
    apply (collect entry entered a u reached rows t observed c demand v opened).realize e.refs writes owned _ hv
    rw [demand.prepared]
    exact ⟨_,AuthorizationProgress.transparent_complete source.obligations.modern source.obligations.resources
      source.obligations.historical⟩
  · intro result w ⟨alive,out,hresult,after,deterministic⟩
    refine ⟨alive,⟨out,hresult,after,deterministic⟩,?_⟩
    intro f failed
    rw [hresult] at failed
    cases failed

/-- Refusal cleanup is available only after this checked invocation has
returned an error and the diagnostic prefix has actually reached the
close boundary. No successful edge or empty replay requires it. -/
def RefusalCleanup {live : World → Prop} (refs : References live) (p : NU8Acceptance.Providers)
    (check : Action) (session : Nat) (q : Scope) (entry : World) (job : Nat) : Prop :=
  ∀ (a : Setup) u, SetupReach p live q entry job a u →
    ∀ rows t, ObservationAt p check u rows t →
    ∀ f v, validateM (a.backend p check session rows) q t = .ok (.error f) v →
      ∀ w, DiagnosticReach refs v w → live w → At (closeRefused p) w (fun _ z => live z)

/-- A reached header refusal keeps the original categorization even when
the attempt runs local authorization. No collector or tree availability is
needed for this prefix. -/
theorem individual_header_refuses {p : NU8Acceptance.Providers} {check : Action} {q session traces record s live c f job}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p check)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live s)
    (rounds : ∀ t, Individual.Entered p s t → RoundSetup p live t job)
    (supported : Supported q) (staged : Economics.staged (Digest.send Digest.sha) q = .ok c)
    (observes : ∀ (a : Setup) rows stage, Service live ((a.backend p check session rows).milestone stage) ())
    (prepared : Header.prepare q c.prepared.block = .ok header)
    (received : ∀ (a : Setup) rows, Service live
      ((a.backend p check session rows).header (Header.request q c.prepared.block)) reply)
    (classified : Header.complete (Header.request q c.prepared.block) header reply = .error f)
    (cleanup : ∀ t, Individual.Entered p s t → RefusalCleanup e.refs p check session q t job)
    (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ result = .error f) := by
  apply selected_ordinary actionMode individual initial
  intro entry entered _
  apply ordinary_run noConflict actionMode profile e (rounds entry entered) _ output
  intro a enteredAt reached _ rows u observed _ hu
  have refused : Service live (Header.checkM (a.backend p check session rows).header q c.prepared.block) (.error f) := by
    simp only [Header.checkM,prepared]
    exact Service.bind (received a rows) (by rw [classified]; exact Service.pure live (.error f : Except Failure HeaderRecord))
  apply (At.capture (ordinary_header_refuses supported ((a.send_eq p check session rows).symm ▸ staged)
    (observes a rows) refused u hu)).weaken
  intro result v ⟨ran,exactResult,alive⟩
  refine ⟨alive,exactResult,?_⟩
  intro why error w diagnostic hw
  exact cleanup entry entered a enteredAt reached rows u observed why v (error ▸ ran) w diagnostic hw

/-- The selected collector may stop at a reached partial/failed exchange.
The exact failure reaches the worker caller; no availability of trees,
history, or publication is required. -/
theorem individual_collect_refuses {p : NU8Acceptance.Providers} {check : Action}
    {q session traces record s live c f w header reply job}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p check)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live s)
    (rounds : ∀ t, Individual.Entered p s t → RoundSetup p live t job)
    (supported : Supported q) (staged : Economics.staged (Digest.send Digest.sha) q = .ok c)
    (observes : ∀ (a : Setup) rows stage, Service live ((a.backend p check session rows).milestone stage) ())
    (prepared : Header.prepare q c.prepared.block = .ok header)
    (received : ∀ (a : Setup) rows, Service live
      ((a.backend p check session rows).header (Header.request q c.prepared.block)) reply)
    (checked : Header.complete (Header.request q c.prepared.block) header reply = .ok header)
    (planned : beginWithHeader q c (.ok header) = .ok w)
    (refused : ∀ (a : Setup) rows, Service live ((a.backend p check session rows).collect c w.plan) (.error f))
    (cleanup : ∀ t, Individual.Entered p s t → RefusalCleanup e.refs p check session q t job)
    (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ result = .error f) := by
  apply selected_ordinary actionMode individual initial
  intro entry entered _
  apply ordinary_run noConflict actionMode profile e (rounds entry entered) _ output
  intro a enteredAt reached _ rows u observed _ hu
  have completed : Service live (Header.checkM (a.backend p check session rows).header q c.prepared.block) (.ok header) := by
    simp only [Header.checkM,prepared]
    exact Service.bind (received a rows) (by rw [checked]; exact Service.pure live (.ok header : Except Failure HeaderRecord))
  apply (At.capture (ordinary_collect_refuses supported ((a.send_eq p check session rows).symm ▸ staged)
    (observes a rows) completed planned (refused a rows) u hu)).weaken
  intro result v ⟨ran,exactResult,alive⟩
  refine ⟨alive,exactResult,?_⟩
  intro why error w diagnostic hw
  exact cleanup entry entered a enteredAt reached rows u observed why v (error ▸ ran) w diagnostic hw

/-- Failure to pair the allocated tree rounds is a provider association
refusal, before any check, owner begin, or recording callback. -/
theorem individual_round_mismatch {p : NU8Acceptance.Providers} {check : Action}
    {session traces record s live q job paired}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p check)
    (individual : Individual p live s)
    (sapling : ∀ t, Individual.Entered p s t → At p.sapling.allocateJob t (fun j u => j = .ok job ∧
      At p.action.allocateJob u (fun pairedJob v => pairedJob = .ok paired ∧ live v)))
    (different : (job == paired) = false)
    (retire : ∀ t u v, Individual.Entered p s t →
      p.sapling.allocateJob t = .ok (.ok job) u → p.action.allocateJob u = .ok (.ok paired) v →
      live v → At (closeRefused p) v (fun _ w => live w))
    (initial : live s) :
    At (selectedWorker p check session traces record q) s
      (fun r t => live t ∧ r = .error (.provider "tree sessions")) := by
  apply selected_ordinary actionMode individual initial
  intro t entered _
  unfold NU8Acceptance.attemptWithAction
  simp only [noConflict,Bool.false_eq_true,↓reduceIte]
  apply (At.capture (sapling t entered)).bind
  intro first u ⟨firstAt,hfirst,action⟩
  subst first
  apply (At.capture action).bind
  intro second v ⟨secondAt,hsecond,hv⟩
  subst second
  simp only [different,Bool.false_eq_true,↓reduceIte]
  exact (retire t u v entered firstAt secondAt hv).bind fun _ w hw => At.pure ⟨hw,rfl⟩

/-- Production acceptance with the configured attempt spool. -/
def observedWorker (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (attempts : Report.Attempts) (execution : Option ExecutionConfig := none) : Retained.Checker IO :=
  NU8Acceptance.observedCheck p check session id attempts execution

private def attemptedRow (session : Nat) (q : Scope) (checked : Except Failure (Ready q))
    (record : Option Report.AttemptRecord) : Report.AttemptRecord :=
  match record with
  | some row => row
  | none => ⟨Json.mkObj [
    ("session",toJson session),("generation",toJson q.input.job),("height",toJson (q.before.height + 1)),
    ("parent",toJson q.before.tip.displayHex),("receivedAt",toJson q.receivedAt),
    ("profile",toJson q.before.profile.profileSha256),
    ("earlySource",toJson (WireV7.Transport.encodeHex (Digest.sha q.input.cursor.bytes).val)),
    ("status",toJson (match checked with | .error e => (NU8Acceptance.failure e).1 | .ok _ => "ok"))],[]⟩

/-- Allocations made by the live acceptance wrapper before it enters the
selected checker. -/
def ObservedCells (s : World) (cell : IO.Ref (Option Report.AttemptRecord))
    (trace : IO.Ref (Array Json)) (entered : World) : Prop :=
  ∃ middle, (IO.mkRef none : IO _) s = .ok cell middle ∧
    (IO.mkRef #[] : IO _) middle = .ok trace entered

/-- Diagnostic capacity is needed for exactly the selected attempt's row,
after its real callback and record read. A refused attempt without a
callback has the worker's own fallback row, not a proof-chosen diagnostic. -/
def ObservedAt (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (q : Scope)
    (s : World) (row : Report.AttemptRecord) (t : World) (execution : Option ExecutionConfig := none) : Prop :=
  ∃ (cell : IO.Ref (Option Report.AttemptRecord)) (trace : IO.Ref (Array Json)) (v w : World)
      (checked : Except Failure (Ready q)) (seen : Option Report.AttemptRecord),
    ObservedCells s cell trace v ∧
    selectedWorker p check session trace (some (cell.set ∘ some)) q v = .ok checked w ∧
    (cell.get : IO _) w = .ok seen t ∧ row = NU8Prefix.withAttemptFields execution (attemptedRow session q checked seen)

/-- The live acceptance adapter preserves the prescribed worker result
when the actual attempt spool has capacity. Its callback writes only the
allocated record; a record is not a second invocation. -/
theorem observedCheck_records {live : World → Prop} {p : NU8Acceptance.Providers} {check : Action}
    {session attempts q s execution} {P : Except Failure (Ready q) → Prop}
    (refs : References live)
    (attempt : ∀ (record : IO.Ref (Option Report.AttemptRecord)) trace u, ObservedCells s record trace u → live u →
      RecordOutput live trace (some (record.set ∘ some)) →
      At (selectedWorker p check session trace (some (record.set ∘ some)) q) u
        (fun result t => live t ∧ P result))
    (spool : ∀ row t, ObservedAt p check session q s row t execution → live t →
      At (attempts.record row) t (fun accepted u => accepted = true ∧ live u))
    (initial : live s) :
    At (observedWorker p check session attempts execution q) s (fun r t => live t ∧ P r) := by
  unfold observedWorker NU8Acceptance.observedCheck
  apply (At.capture (refs.allocOwned (none : Option Report.AttemptRecord) s initial)).bind
  intro record u ⟨created,owned,hu⟩
  apply (At.capture (refs.alloc (#[] : Array Json) u hu)).bind
  intro trace v ⟨traceCreated,hv⟩
  have write : RecordOutput live trace (some (record.set ∘ some)) :=
    fun row => refs.write record (some row) owned
  have allocated : ObservedCells s record trace v := ⟨u,created,traceCreated⟩
  apply (At.capture (attempt record trace v allocated hv write)).bind
  intro result w ⟨ran,hl,hr⟩
  apply (At.capture (refs.read record w hl)).bind
  intro seen t ⟨read,ht⟩
  have reached : ObservedAt p check session q s
      (NU8Prefix.withAttemptFields execution (attemptedRow session q result seen)) t execution :=
    ⟨record,trace,v,w,result,seen,allocated,ran,read,rfl⟩
  apply (spool _ t reached ht).bind
  intro written _ ⟨done,available⟩
  subst written
  exact At.pure ⟨available,hr⟩

/-- Conflicting Action selection is refused before tree allocation or a
batch-mode read. The caller's world is unchanged. -/
theorem action_conflict {p : NU8Acceptance.Providers} {check session traces q} (s : World)
    (conflict : p.redpallas.isSome = true) :
    NU8Acceptance.attemptAuthorized p (some check) session traces id q s =
      .ok (.error (.unsupported "conflicting Action authorization modes")) s := by
  simp only [NU8Acceptance.attemptAuthorized,conflict,↓reduceIte]
  rfl

end Zcash.Runtime.NU8AttemptCapacity
