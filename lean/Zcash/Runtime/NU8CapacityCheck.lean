module

import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.NoteTreeStaged
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Experimental.NU8.Acceptance.Progress
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Zcash.Validation.Historical ShieldedState
open Zcash.Pools.Orchard.NoteTree (Plan Call)

/-- Calls on the unique ideal interpreter path. Advancing to another round
requires success of the preceding checked reply, not arbitrary membership
among all well-typed compression calls. -/
inductive TreeCall {α ρ ε β : Type} {d : Nat} (answer : Nat → Call α ρ d → Except ε α) :
    Nat → Nat → Plan α ρ d β → Nat → Call α ρ d → Prop where
  | first : TreeCall answer (fuel+1) round (.call call resume) round call
  | next : answer round call = .ok node →
      TreeCall answer fuel (round+1) (resume node) i next →
      TreeCall answer (fuel+1) round (.call call resume) i next

private theorem rounds_io {live : World → Prop} {α ρ ε β : Type} {d : Nat} {limit : ε}
    {io : Nat → Call α ρ d → IO (Except ε α)} {pureResolve : Nat → Call α ρ d → Except ε α}
    (fuel round : Nat) (program : Plan α ρ d β)
    (available : ∀ i c, TreeCall pureResolve fuel round program i c →
      Service live (io i c) (pureResolve i c)) :
    Service live (TreeRounds.run limit io fuel round program)
      (TreeRounds.run (m := Id) limit pureResolve fuel round program) := by
  induction fuel generalizing round program with
  | zero => cases program <;> exact Service.pure _ _
  | succ fuel ih =>
    cases program with
    | done => exact Service.pure _ _
    | call call resume =>
      simp only [TreeRounds.run, bind]
      apply Service.bind (available round call .first)
      cases resolved : pureResolve round call with
      | error => exact Service.pure _ _
      | ok node => exact ih (round + 1) (resume node) (fun i c hit => available i c (.next resolved hit))

def saplingAnswer (m : Meaning) (context : SaplingTreeStaged.Context)
    (i : Nat) (call : SaplingTreeStaged.CompressionCall) :=
  match SaplingTreeStaged.checkRequest context i call with
  | .error e => Except.error e
  | .ok request => (SaplingTreeStaged.idealExchange m.pedersen request).bind (SaplingTreeStaged.checkReply request)

def actionAnswer (m : Meaning) (context : NoteTreeStaged.Context)
    (i : Nat) (call : NoteTreeStaged.CompressionCall) :=
  match NoteTreeStaged.checkRequest context i call with
  | .error e => Except.error e
  | .ok request => (NoteTreeStaged.idealExchange m.sinsemilla request).bind (NoteTreeStaged.checkReply request)

def SaplingPrimitives (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : SaplingTreeStaged.Context) (program : SaplingTreeStaged.Program α) : Prop :=
  ∀ i call, TreeCall (saplingAnswer m context) SaplingTreeStaged.maxRounds 0 program i call →
    ∀ request, SaplingTreeStaged.checkRequest context i call = .ok request →
      Service live (b.sapling request) (SaplingTreeStaged.idealExchange m.pedersen request)

def ActionPrimitives (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : NoteTreeStaged.Context) (program : NoteTreeStaged.Program α) : Prop :=
  ∀ i call, TreeCall (actionAnswer m context) NoteTreeStaged.maxRounds 0 program i call →
    ∀ request, NoteTreeStaged.checkRequest context i call = .ok request →
      Service live (b.action request) (NoteTreeStaged.idealExchange m.sinsemilla request)

/-- The selected request inherits numerically representable scope and round
coordinates from the actual guard, before the native adapter is entered. -/
theorem sapling_request_coordinates {context i call request}
    (selected : SaplingTreeStaged.checkRequest context i call = .ok request) :
    request.context = context ∧ request.round = i ∧ request.context.job < 2 ^ 64 ∧ request.round < 2 ^ 32 := by
  unfold SaplingTreeStaged.checkRequest at selected
  split at selected
  · rename_i check
    cases selected
    exact ⟨rfl,rfl,check.1,check.2.1⟩
  · cases selected

theorem action_request_coordinates {context i call request}
    (selected : NoteTreeStaged.checkRequest context i call = .ok request) :
    request.context = context ∧ request.round = i ∧ request.context.job < 2 ^ 64 ∧ request.round < 2 ^ 32 := by
  unfold NoteTreeStaged.checkRequest at selected
  split at selected
  · rename_i check
    cases selected
    exact ⟨rfl,rfl,check.1,check.2.1⟩
  · cases selected

private theorem sapling_io {live : World → Prop} {m : Meaning} {b : Backend IO}
    (context : SaplingTreeStaged.Context) (program : SaplingTreeStaged.Program α)
    (available : SaplingPrimitives live m b context program) :
    Service live (SaplingTreeStaged.run b.sapling context program)
      (SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) context program) := by
  unfold SaplingTreeStaged.run
  apply rounds_io
  intro i call hit
  have reached : TreeCall (saplingAnswer m context) SaplingTreeStaged.maxRounds 0 program i call := by
    exact hit
  cases h : SaplingTreeStaged.checkRequest context i call with
  | error => simp only [SaplingTreeStaged.resolve,h]; exact Service.pure _ _
  | ok r =>
    simp only [SaplingTreeStaged.resolve,h,bind,pure]
    exact Service.bind (available i call reached r h) (Service.pure _ _)

private theorem action_io {live : World → Prop} {m : Meaning} {b : Backend IO}
    (context : NoteTreeStaged.Context) (program : NoteTreeStaged.Program α)
    (available : ActionPrimitives live m b context program) :
    Service live (NoteTreeStaged.run b.action context program)
      (NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) context program) := by
  unfold NoteTreeStaged.run
  apply rounds_io
  intro i call hit
  have reached : TreeCall (actionAnswer m context) NoteTreeStaged.maxRounds 0 program i call := by
    exact hit
  cases h : NoteTreeStaged.checkRequest context i call with
  | error => simp only [NoteTreeStaged.resolve,h]; exact Service.pure _ _
  | ok r =>
    simp only [NoteTreeStaged.resolve,h,bind,pure]
    exact Service.bind (available i call reached r h) (Service.pure _ _)

/-- The actual compressed requests, reply association and branch order of
both tree providers. The conclusion mentions the maintained IO function. -/
theorem trees_io {live : World → Prop} {m : Meaning} {b : Backend IO}
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : Trees.Inputs)
    (sapling : SaplingPrimitives live m b sc (Trees.saplingPlan inputs))
    (action : ActionPrimitives live m b mc (Trees.modernPlan inputs)) :
    Service live (Trees.run b.sapling b.action sc mc inputs)
      (Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) sc mc inputs) := by
  unfold Trees.run
  simp only [bind]
  apply Service.bind (sapling_io sc _ sapling)
  cases SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) sc (Trees.saplingPlan inputs) with
  | error => exact Service.pure _ _
  | ok a =>
    cases a with
    | error => exact Service.pure _ _
    | ok node =>
      apply Service.bind (action_io mc _ action)
      cases NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) mc (Trees.modernPlan inputs) with
      | error => exact Service.pure _ _
      | ok a => cases a with
        | error => exact Service.pure _ _
        | ok nodes => obtain ⟨_,_⟩ := nodes; exact Service.pure _ _

private theorem header_io {live : World → Prop} {m : Meaning} {b : Backend IO} {q block record}
    (source : Header.Admissible m.equihash q block record) (time : Header.Eligible q block)
    (available : Service live (b.header (Header.request q block)) (.result (Header.request q block) true)) :
    Service live (Header.checkM b.header q block) (.ok record) := by
  have expected := Header.Admissible.complete _ _ _ _ source time
  unfold Header.check Header.checkM at expected
  cases h : Header.prepare q block with
  | error e => simp only [h,pure] at expected; cases expected
  | ok prepared =>
    simp only [Header.checkM,h]
    have result : Header.complete (Header.request q block) prepared (.result (Header.request q block) true) =
        .ok record := by simpa [h,bind,pure] using expected
    apply Service.bind available
    rw [← result]
    exact Service.pure _ _

/-- The environment supplies only reached primitive answers and observation
writes. This contract does not mention success of a block checker or of its
preparation, authorization, tree builder, history, or issuance. -/
structure Services (live : World → Prop) (m : Meaning) (b : Backend IO) (q : Scope)
    (x : Prescription) : Prop where
  send : b.send = Digest.send m.sha
  job : b.treeJob < 2 ^ 64
  header : Service live (b.header (Header.request q x.block)) (.result (Header.request q x.block) true)
  milestone : ∀ stage, Service live (b.milestone stage) ()
  sapling : ∀ c e, Demanded q x c → effects q.before c.prepared = .ok e →
    SaplingPrimitives live m b (saplingContext q b.treeJob c) (Trees.saplingPlan e.inputs)
  action : ∀ c e, Demanded q x c → effects q.before c.prepared = .ok e →
    ActionPrimitives live m b (actionContext q b.treeJob c) (Trees.modernPlan e.inputs)
  compare : Service live (b.compare x.mmr) (.ok none)

def Services.ideal {live m b q x} (_ : Services live m b q x) (_plan : MixedShielded.Plan)
    (r : Answers) : Backend Id :=
  ⟨Digest.send m.sha, fun request => .result request true, b.build, fun _ _ => .ok r,
    SaplingTreeStaged.idealExchange m.pedersen, NoteTreeStaged.idealExchange m.sinsemilla,
    b.treeJob, fun _ => (), fun _ => .ok none⟩

private theorem Services.ideal_realizes {live m b q x} (env : Services live m b q x) (plan r) :
    Realizes m q x plan r (env.ideal plan r) := ⟨rfl,rfl,fun _ _ => rfl,rfl,rfl,env.job,rfl⟩

/-- The actual world at the collector entrance, before any provider bundle
or batch claim is called. No future world with a replaced batch handle or
already retired round is required to realize that collection. -/
structure CollectReached (b : Backend IO) (_q : Scope) (initial : World)
    (c : Economics.Candidate) (record : HeaderRecord) (reached : World) : Prop where
  worlds : ∃ admitted prepared checked,
    b.milestone "admitted" initial = .ok () admitted ∧
    b.milestone "prepared" admitted = .ok () prepared ∧
    Header.checkM b.header _q c.prepared.block prepared = .ok (.ok record) checked ∧
    b.milestone "planned" checked = .ok () reached

/-- Compose source preparation and construction with actual primitive
rounds. The authorization subprogram is the ordinary reader or the batch
reader: the two paths use the same eventual consensus issuance. The
condition on that subprogram relates the candidate ledger, not any issued
state image or `Ready` ticket. -/
private theorem validate_complete {live m b q x plan r} (env : Services live m b q x)
    (source : Admitted m q x plan b.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    {authorizeIO : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance))}
    {evidence : Economics.Candidate → Assurance → Prop} {s : World}
    (checked : ∀ c e, Demanded q x c → effects q.before c.prepared = .ok e →
      ∀ u, live u → CollectReached b q s c x.header u → At (authorizeIO c ⟨x.header,e,plan⟩) u (fun result t =>
        live t ∧ ∃ a assurance, result = .ok (a,assurance) ∧
          a.ledger.candidate = c ∧ evidence c assurance))
    (liveAt : live s) :
    At (validateWithM b q authorizeIO) s (fun result t =>
      live t ∧ ∃ out, result = .ok out ∧ out.after = x.after q.before ∧
        ∃ c, Demanded q x c ∧ evidence c out.assurance) := by
  obtain ⟨c,_,staged,demand⟩ := source.toPreparedSource.complete
  obtain ⟨inputs,effect,_,ran,history⟩ := source.construction.complete
    (env.ideal_realizes plan r) prior initialS initialM demand
  let e : ShieldedState.Prepared := ⟨x.block,(x.view q).request,x.proposal,x.proposal.rows.map events,x.fresh,inputs⟩
  let w : Work := ⟨x.header,e,plan⟩
  have planned := (source.authorized demand e).1
  have block : c.prepared.block = x.block := by rw [demand.prepared]; rfl
  have opened : beginWithHeader q c (.ok x.header) = .ok w := by
    simp [beginWithHeader,effect,planned,e,w,bind,Except.bind,pure,Except.pure,Except.mapError]
  have h := header_io source.header time env.header
  rw [← block] at h
  have built := trees_io (saplingContext q b.treeJob c) (actionContext q b.treeJob c) inputs
    (env.sapling c e demand effect) (env.action c e demand effect)
  have builtEq : Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
      (NoteTreeStaged.idealExchange m.sinsemilla) (saplingContext q b.treeJob c) (actionContext q b.treeJob c) inputs =
      .ok x.trees := ran
  rw [builtEq] at built
  have constructed : historyFor q c w x.trees = .ok x.mmr := history
  simp only [validateWithM,admit,source.domain,↓reduceIte,env.send,staged]
  obtain ⟨⟨⟩,s₁,admitted,_,live₁⟩ := env.milestone "admitted" s liveAt
  refine At.bind (p := fun _ u => u = s₁) ⟨(),s₁,admitted,rfl⟩ ?_
  intro _ afterAdmission ha
  subst afterAdmission
  obtain ⟨⟨⟩,s₂,prepared,_,live₂⟩ := env.milestone "prepared" s₁ live₁
  refine At.bind (p := fun _ u => u = s₂) ⟨(),s₂,prepared,rfl⟩ ?_
  intro _ afterPreparation hp
  subst afterPreparation
  obtain ⟨result,s₃,observed,returned,live₃⟩ := h s₂ live₂
  subst result
  refine At.bind (p := fun out u => out = .ok x.header ∧ u = s₃) ⟨_,s₃,observed,rfl,rfl⟩ ?_
  intro actual afterHeader ⟨rh,sh⟩
  subst actual afterHeader
  rw [opened]
  obtain ⟨⟨⟩,s₄,plannedAt,_,live₄⟩ := env.milestone "planned" s₃ live₃
  refine At.bind (p := fun _ u => u = s₄) ⟨(),s₄,plannedAt,rfl⟩ ?_
  intro _ afterPlanning lp
  subst afterPlanning
  apply (checked c e demand effect s₄ live₄ ⟨s₁,s₂,s₃,admitted,prepared,observed,plannedAt⟩).bind
  intro authorization s₅ h₅
  obtain ⟨live₅,a,assurance,checkedAt,money,reached⟩ := h₅
  subst authorization
  apply (env.milestone "authorized" s₅ live₅).bind
  intro _ s₆ ⟨_,live₆⟩
  apply (built s₆ live₆).bind
  intro treeResult s₇ h₇
  obtain ⟨returnedTrees,live₇⟩ := h₇
  subst treeResult
  apply (env.milestone "built" s₇ live₇).bind
  intro _ s₈ ⟨_,live₈⟩
  rw [constructed]
  apply (env.milestone "constructed" s₈ live₈).bind
  intro _ s₉ ⟨_,live₉⟩
  apply (env.compare s₉ live₉).bind
  intro compared sFinal hFinal
  obtain ⟨comparisonAt,liveFinal⟩ := hFinal
  subst compared
  have ledger : a.ledger.candidate.prepared.proposal = x.proposal := by rw [money,demand.prepared]; rfl
  have untouched : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout := by
    rw [Economics.Checked.balances,ledger]; exact source.unchanged
  simp only [comparison,issue,untouched,↓reduceIte]
  refine At.pure ⟨liveFinal,_,rfl,?_,c,demand,reached⟩
  simp only [child,w,e,block,assemble,Economics.Checked.balances,Economics.Checked.reserve,ledger]
  rfl

/-- Runtime IO sufficiency at the ordinary validator, including selected
local primitives. Extent guards belong to the availability of the matching
collection; the source itself contains only associated ordered records. -/
theorem ordinary_complete {live m b q x plan r} (env : Services live m b q x)
    (source : Admitted m q x plan b.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    {s : World}
    (collect : ∀ c, Demanded q x c → ∀ u, live u → CollectReached b q s c x.header u →
      At (b.collect c plan) u (fun out t => out = .ok r ∧ live t))
    (liveAt : live s) :
    At (validateM b q) s (fun result t => live t ∧ ∃ out, result = .ok out ∧ out.after = x.after q.before) := by
  refine (validate_complete (evidence := fun _ _ => True) env source prior initialS initialM time ?_ liveAt).weaken ?_
  · intro c e demand _ u hu reached
    obtain ⟨_,a,authorized,same⟩ := source.authorized demand e
    unfold readOrdinary
    apply (collect c demand u hu reached).bind
    intro collected s₁ h₁
    obtain ⟨collectionAt,hs₁⟩ := h₁
    subst collected
    apply (env.milestone "collected" s₁ hs₁).bind
    intro _ _ ⟨_,hs₂⟩
    simp only [authorized,Except.map]
    exact At.pure ⟨hs₂,_,_,rfl,same,trivial⟩
  · intro result t h
    obtain ⟨live,out,returned,post,_⟩ := h
    exact ⟨live,out,returned,post⟩

/-- Each row retains the actual evidence kind, constructor and group slot.
A positive group uses its issued aggregate evidence, not counterfactual
individual signatures. These are row conditions, not `Batch.finish` success. -/
inductive BatchRows (p : Parallel.Plan) :
    Nat → List MixedShielded.Job → List (Batch.Reply p) → Prop where
  | nil : BatchRows p i [] []
  | individual (owner : MixedShielded.association j e = true)
      (accepted : e.receipts.all Authorization.Shielded.Receipt.accepted = true)
      (rest : BatchRows p (i + 1) js rs) :
      BatchRows p i (j :: js) (.individual e mark :: rs)
  | aggregate {g : Parallel.SpendBatch.Group p} {positive : Parallel.SpendBatch.Positive g}
      (slot : g.position = i) (eligible : Batch.eligible g = true)
      (owner : Batch.Residual.associated g residual = true) (accepted : residual.accepted = true)
      (rest : BatchRows p (i + 1) js rs) :
      BatchRows p i (.modern g.modern :: js) (.aggregate g residual positive :: rs)
  | localAggregate {g : Parallel.SpendBatch.Group p} {positive : Parallel.SpendBatch.Positive g}
      (slot : g.position = i) (eligible : Batch.eligible g = true)
      (owner : Batch.Residual.associated g (Batch.localBatchView residual) = true)
      (spends : residual.spendCalls = g.members.map Parallel.SpendBatch.Member.call)
      (rest : BatchRows p (i + 1) js rs) :
      BatchRows p i (.modern g.modern :: js) (.localAggregate g residual positive :: rs)

private theorem BatchRows.scan {p i js rs} (h : BatchRows p i js rs) : Batch.scan i js rs = .ok () := by
  induction h with
  | nil => rfl
  | individual owner accepted _ done =>
    simp [Batch.scan,Batch.check,owner,accepted,done]; rfl
  | aggregate slot eligible owner accepted _ done =>
    simp [Batch.scan,Batch.check,slot,eligible,owner,accepted,done]; rfl
  | localAggregate slot eligible owner spends _ done =>
    simp [Batch.scan,Batch.check,slot,eligible,owner,spends,done]; rfl

structure BatchSource (p : Parallel.Plan) (ordinary : Answers) (batch : Batch.Answers p) : Prop where
  scripts : batch.scripts = ordinary.scripts
  old : batch.old = ordinary.old
  recovery : batch.recovery = ordinary.recovery
  rows : BatchRows p 0 p.shielded batch.shielded
  sapling : MixedShielded.owners p.mixed.prepared Batch.Reply.local? 0 p.shielded batch.shielded = true
  action : MixedShielded.actionOwners p.mixed.prepared (some p.owner.session)
    Batch.Reply.action? 0 p.shielded batch.shielded = true

private theorem BatchSource.finish {p ordinary batch} (h : BatchSource p ordinary batch) :
    Batch.finish p batch.shielded = .ok () := by
  simp [Batch.finish,h.rows.scan,h.sapling,h.action]; rfl

/-- On the exact funded batch schedule, derive issuance using the collected
owned evidence and unchanged transparent and recovery witnesses. Quota and
availability of approved draws are required at their owner through the
batch collector service; they are not allocated by a wire capacity vector. -/
theorem batch_complete_owned {live m backend q x plan r} (env : Services live m backend.ordinary q x)
    (source : Admitted m q x plan backend.ordinary.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block) {s : World}
    (collect : ∀ c, Demanded q x c →
      let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
      ∀ u, live u → CollectReached backend.ordinary q s c x.header u →
      At (backend.collect p) u (fun result t =>
        live t ∧ ∃ observed, result = .ok observed ∧ BatchSource p r observed))
    (liveAt : live s) :
    At (validateBatchM backend q) s (fun result t => live t ∧
      ∃ out, result = .ok out ∧ out.after = x.after q.before ∧
        ∃ c, Demanded q x c ∧
          let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
          ∃ observed : Batch.Answers p, (∃ start finish, CollectReached backend.ordinary q s c x.header start ∧
              backend.collect p start = .ok (.ok observed) finish) ∧
            BatchSource p r observed ∧ out.assurance.entries = observed.entries ∧
            out.assurance.audited = observed.audited) := by
  apply validate_complete (evidence := fun c assurance =>
    let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
    ∃ observed : Batch.Answers p, (∃ start finish, CollectReached backend.ordinary q s c x.header start ∧
        backend.collect p start = .ok (.ok observed) finish) ∧ BatchSource p r observed ∧
      assurance.entries = observed.entries ∧ assurance.audited = observed.audited)
      env source prior initialS initialM time _ liveAt
  intro c e demand _ u hu entered
  have recovery := source.obligations
  have same : r.recovery.job = c.job := recovery.recoveryOwner.trans demand.job.symm
  have job : c.job = Economics.recoveryJob c.prepared := by rw [demand.job,demand.prepared]
  have coinbase : RecoveryCoinbase c.prepared := demand.prepared.symm ▸ source.coinbase
  have payouts : Economics.Payouts c.schedule.required c.prepared.proposal.rows := by
    rw [demand.schedule,demand.prepared]; exact source.paid
  obtain ⟨ledger,econ,ledgerOwner,_⟩ := finish_resolution same job coinbase
    (by rw [demand.job]; exact recovery.recovery) payouts
  unfold readBatch
  obtain ⟨_,s₁,observedAt,hs₁,observed,rfl,rows⟩ := collect c demand u hu entered
  have reached : ∃ start finish, CollectReached backend.ordinary q s c x.header start ∧
      backend.collect (Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan)
        start = .ok (.ok observed) finish :=
    ⟨u,s₁,entered,observedAt⟩
  refine At.bind (p := fun result t => result = .ok observed ∧ t = s₁)
    ⟨_,s₁,observedAt,rfl,rfl⟩ ?_
  intro collected t h
  obtain ⟨collectionAt,worldAt⟩ := h
  subst collected t
  apply (env.milestone "collected" s₁ hs₁).bind
  intro _ _ ⟨_,hs₂⟩
  have transparent := AuthorizationProgress.transparent_complete source.obligations.modern
    source.obligations.resources source.obligations.historical
  have accepted : Transparent.check c.prepared backend.ordinary.build r.scripts r.old =
      .ok ⟨(x.view q).flight.context, x.block.fingerprint, x.block.headerId,
        AuthorizationProgress.charges (x.view q) r.scripts⟩ := by
    rw [demand.prepared]; exact transparent
  let authorized : Authorized := ⟨⟨(x.view q).flight.context,x.block.fingerprint,x.block.headerId,
      AuthorizationProgress.charges (x.view q) r.scripts⟩,ledger,
    observed.shielded.filterMap Batch.Reply.local?,observed.shielded.filterMap Batch.Reply.action?⟩
  have auth : authorizeBatch backend.ordinary.build
      (Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan) observed = .ok authorized := by
    unfold authorizeBatch
    change authorizeWith _ c observed.scripts observed.old (Batch.finish _ observed.shielded) observed.recovery _ _ = _
    rw [rows.finish,rows.scripts,rows.old,rows.recovery]
    simp only [authorizeWith,accepted,Except.mapError,bind,Except.bind,econ,pure,Except.pure,authorized]
  simp only [auth,Except.map]
  exact At.pure ⟨hs₂,authorized,⟨observed.entries,observed.audited,observed.entries_positive⟩,rfl,
    ledgerOwner,observed,reached,rows,rfl,rfl⟩

theorem batch_complete {live m backend q x plan r} (env : Services live m backend.ordinary q x)
    (source : Admitted m q x plan backend.ordinary.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (collect : ∀ c, Demanded q x c →
      let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
      ∀ s, live s → At (backend.collect p) s (fun result t =>
        live t ∧ ∃ observed, result = .ok observed ∧ BatchSource p r observed))
    {s : World} (liveAt : live s) :
    At (validateBatchM backend q) s (fun result t => live t ∧
      ∃ out, result = .ok out ∧ out.after = x.after q.before) :=
  (batch_complete_owned env source prior initialS initialM time
    (fun c demand u hu _ => collect c demand u hu) liveAt).weaken
    (fun _ _ ⟨live,out,returned,post,_⟩ => ⟨live,out,returned,post⟩)

/-- A refused header does not enter the collector, either during standard
validation or when an optional batch backend is selected. -/
private theorem header_prefix {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {check : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance))} {f : Failure}
    (supported : Supported q) (staged : Economics.staged b.send q = .ok c)
    (milestone : ∀ stage, Service live (b.milestone stage) ())
    (reply : Service live (Header.checkM b.header q c.prepared.block) (.error f)) :
    Service live (validateWithM b q check) (.error f) := by
  simp only [validateWithM,admit,supported,↓reduceIte,staged]
  exact (milestone "admitted").bind ((milestone "prepared").bind (reply.bind (Service.pure _ _)))

theorem ordinary_header_refuses {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {f : Failure} (supported : Supported q) (staged : Economics.staged b.send q = .ok c)
    (milestone : ∀ stage, Service live (b.milestone stage) ())
    (reply : Service live (Header.checkM b.header q c.prepared.block) (.error f)) :
    Service live (validateM b q) (.error f) := header_prefix supported staged milestone reply

theorem batch_header_refuses {live : World → Prop} {b : BatchBackend IO} {q : Scope} {c : Economics.Candidate}
    {f : Failure} (supported : Supported q) (staged : Economics.staged b.ordinary.send q = .ok c)
    (milestone : ∀ stage, Service live (b.ordinary.milestone stage) ())
    (reply : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.error f)) :
    Service live (validateBatchM b q) (.error f) := header_prefix supported staged milestone reply

private theorem collector_prefix {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {check : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance))} {f : Failure}
    {record : HeaderRecord} {w : Work}
    (supported : Supported q) (staged : Economics.staged b.send q = .ok c)
    (milestone : ∀ stage, Service live (b.milestone stage) ())
    (reply : Service live (Header.checkM b.header q c.prepared.block) (.ok record))
    (planned : beginWithHeader q c (.ok record) = .ok w)
    (collection : Service live (check c w) (.error f)) :
    Service live (validateWithM b q check) (.error f) := by
  simp only [validateWithM,admit,supported,↓reduceIte,staged]
  exact (milestone "admitted").bind ((milestone "prepared").bind (reply.bind (by
    rw [planned]
    exact (milestone "planned").bind (collection.bind (Service.pure _ _)))))

/-- In particular, `.operational` and `.provider` refusals cannot be
promoted to consensus `.rejected`, even after some records were delivered. -/
theorem ordinary_collect_refuses {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {f : Failure} {record : HeaderRecord} {w : Work}
    (supported : Supported q) (staged : Economics.staged b.send q = .ok c)
    (milestone : ∀ stage, Service live (b.milestone stage) ())
    (reply : Service live (Header.checkM b.header q c.prepared.block) (.ok record))
    (planned : beginWithHeader q c (.ok record) = .ok w)
    (collection : Service live (b.collect c w.plan) (.error f)) :
    Service live (validateM b q) (.error f) :=
  collector_prefix supported staged milestone reply planned
    (Service.bind collection (Service.pure _ _))

theorem batch_collect_refuses {live : World → Prop} {b : BatchBackend IO} {q : Scope} {c : Economics.Candidate}
    {f : Failure} {record : HeaderRecord} {w : Work}
    (supported : Supported q) (staged : Economics.staged b.ordinary.send q = .ok c)
    (milestone : ∀ stage, Service live (b.ordinary.milestone stage) ())
    (reply : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok record))
    (planned : beginWithHeader q c (.ok record) = .ok w)
    (collection : Service live (b.collect
      (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan)) (.error f)) :
    Service live (validateBatchM b q) (.error f) :=
  collector_prefix supported staged milestone reply planned
    (Service.bind collection (Service.pure _ _))

end Zcash.Runtime.NU8Capacity
