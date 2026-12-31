module

import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.NoteTreeStaged
public import Zcash.Runtime.Historical.NoteTreeCapacity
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

/-- Each continuation is reached from this exact tree entry by the actual
successful IO exchanges, with replies agreeing with the ideal schedule. -/
inductive RoundPrefix {α ρ ε β : Type} {d : Nat}
    (io : Nat → Call α ρ d → IO (Except ε α)) (answer : Nat → Call α ρ d → Except ε α)
    (fuel round : Nat) (program : Plan α ρ d β) (start : World) :
    Nat → Nat → Plan α ρ d β → World → Prop where
  | here : RoundPrefix io answer fuel round program start fuel round program start
  | next : RoundPrefix io answer fuel round program start (rem+1) i (.call call resume) before →
      answer i call = .ok node → io i call before = .ok (.ok node) after →
      RoundPrefix io answer fuel round program start rem (i+1) (resume node) after

/-- The actual world-indexed prefix selects only calls priced by the ideal
ordered schedule: transport states do not create an extra compression. -/
theorem RoundPrefix.call {α ρ ε β : Type} {d : Nat} {io : Nat → Call α ρ d → IO (Except ε α)}
    {ideal : Nat → Call α ρ d → Except ε α} {fuel round : Nat} {program : Plan α ρ d β} {start : World}
    {rem i : Nat} {step : Plan α ρ d β} {s : World}
    (reached : RoundPrefix io ideal fuel round program start rem i step s)
    {j request} (call : TreeCall ideal rem i step j request) : TreeCall ideal fuel round program j request := by
  induction reached with
  | here => exact call
  | next _ idealReply _ ih => exact ih (.next idealReply call)

private theorem rounds_io {live : World → Prop} {α ρ ε β : Type} {d : Nat} {limit : ε}
    {io : Nat → Call α ρ d → IO (Except ε α)} {ideal : Nat → Call α ρ d → Except ε α}
    {fuel round : Nat} {program : Plan α ρ d β} {start : World}
    (available : ∀ rem i call resume s,
      RoundPrefix io ideal fuel round program start (rem+1) i (.call call resume) s → live s →
      At (io i call) s (fun a t => a = ideal i call ∧ live t))
    {rem i : Nat} {step : Plan α ρ d β} {s : World}
    (entered : RoundPrefix io ideal fuel round program start rem i step s) (initial : live s) :
    At (TreeRounds.run limit io rem i step) s
      (fun a t => a = TreeRounds.run (m := Id) limit ideal rem i step ∧ live t) := by
  induction rem generalizing i step s with
  | zero => cases step <;> exact At.pure ⟨rfl,initial⟩
  | succ rem ih =>
    cases step with
    | done => exact At.pure ⟨rfl,initial⟩
    | call call resume =>
      simp only [TreeRounds.run,bind]
      obtain ⟨a,t,reached,expected,ht⟩ := available rem i call resume s entered initial
      subst a
      refine At.bind (p := fun value u => value = ideal i call ∧ u = t) ⟨_,t,reached,rfl,rfl⟩ ?_
      intro got u ⟨same,world⟩
      subst got u
      cases answer : ideal i call with
      | error => exact At.pure ⟨rfl,ht⟩
      | ok node => exact ih (.next entered answer (answer ▸ reached)) ht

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

@[no_expose] def saplingIO (b : Backend IO) (context : SaplingTreeStaged.Context) :=
  SaplingTreeStaged.resolve b.sapling context

@[no_expose] def actionIO (b : Backend IO) (context : NoteTreeStaged.Context) :=
  NoteTreeStaged.resolve b.action context

def SaplingTurns (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : SaplingTreeStaged.Context) (program : SaplingTreeStaged.Program α) (start : World)
    (turn : SaplingTreeStaged.Request → Zcash.Runtime.Historical.NoteTree.Wire.Query → World → Prop) : Prop :=
  ∀ rem i call resume s,
    RoundPrefix (saplingIO b context) (saplingAnswer m context) SaplingTreeStaged.maxRounds 0 program start
      (rem+1) i (.call call resume) s → live s →
    ∀ request, SaplingTreeStaged.checkRequest context i call = .ok request →
      ∀ query, Zcash.Runtime.Historical.SaplingTree.requestWire request = .ok query →
      Zcash.Runtime.Historical.NoteTree.CanonicalSingletonFits query →
      turn request query s

abbrev SaplingPrimitives (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : SaplingTreeStaged.Context) (program : SaplingTreeStaged.Program α) (start : World) :=
  SaplingTurns live m b context program start fun request _ s =>
    At (b.sapling request) s (fun out t => out = SaplingTreeStaged.idealExchange m.pedersen request ∧ live t)

def ActionTurns (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : NoteTreeStaged.Context) (program : NoteTreeStaged.Program α) (start : World)
    (turn : NoteTreeStaged.Request → Zcash.Runtime.Historical.NoteTree.Wire.Query → World → Prop) : Prop :=
  ∀ rem i call resume s,
    RoundPrefix (actionIO b context) (actionAnswer m context) NoteTreeStaged.maxRounds 0 program start
      (rem+1) i (.call call resume) s → live s →
    ∀ request, NoteTreeStaged.checkRequest context i call = .ok request →
      ∀ query, Zcash.Runtime.Historical.NoteTree.requestWire request = .ok query →
      Zcash.Runtime.Historical.NoteTree.CanonicalSingletonFits query →
      turn request query s

abbrev ActionPrimitives (live : World → Prop) (m : Meaning) (b : Backend IO)
    (context : NoteTreeStaged.Context) (program : NoteTreeStaged.Program α) (start : World) :=
  ActionTurns live m b context program start fun request _ s =>
    At (b.action request) s (fun out t => out = NoteTreeStaged.idealExchange m.sinsemilla request ∧ live t)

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
    (context : SaplingTreeStaged.Context) (program : SaplingTreeStaged.Program α) {start : World}
    (available : SaplingPrimitives live m b context program start) (initial : live start) :
    At (SaplingTreeStaged.run b.sapling context program) start (fun out t =>
      out = SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) context program ∧ live t) := by
  unfold SaplingTreeStaged.run
  refine rounds_io ?_ .here initial
  intro rem i call resume s reached hs
  cases h : SaplingTreeStaged.checkRequest context i call with
  | error => simp only [SaplingTreeStaged.resolve,h]; exact At.pure ⟨rfl,hs⟩
  | ok r =>
    simp only [SaplingTreeStaged.resolve,h,bind,pure]
    obtain ⟨query,encoded,frame⟩ := Zcash.Runtime.Historical.NoteTree.sapling_frame_capacity h
    exact (available rem i call resume s reached hs r h query encoded frame).bind
      fun _ _ ⟨rfl,ht⟩ => At.pure ⟨rfl,ht⟩

private theorem action_io {live : World → Prop} {m : Meaning} {b : Backend IO}
    (context : NoteTreeStaged.Context) (program : NoteTreeStaged.Program α) {start : World}
    (available : ActionPrimitives live m b context program start) (initial : live start) :
    At (NoteTreeStaged.run b.action context program) start (fun out t =>
      out = NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) context program ∧ live t) := by
  unfold NoteTreeStaged.run
  refine rounds_io ?_ .here initial
  intro rem i call resume s reached hs
  cases h : NoteTreeStaged.checkRequest context i call with
  | error => simp only [NoteTreeStaged.resolve,h]; exact At.pure ⟨rfl,hs⟩
  | ok r =>
    simp only [NoteTreeStaged.resolve,h,bind,pure]
    obtain ⟨query,encoded,frame⟩ := Zcash.Runtime.Historical.NoteTree.action_frame_capacity h
    exact (available rem i call resume s reached hs r h query encoded frame).bind
      fun _ _ ⟨rfl,ht⟩ => At.pure ⟨rfl,ht⟩

def TreePrimitives (live : World → Prop) (m : Meaning) (b : Backend IO)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : Trees.Inputs) (s : World) : Prop :=
  SaplingPrimitives live m b sc (Trees.saplingPlan inputs) s ∧
    ∀ sapling t, SaplingTreeStaged.run b.sapling sc (Trees.saplingPlan inputs) s = .ok (.ok (.ok sapling)) t →
      ActionPrimitives live m b mc (Trees.modernPlan inputs) t

/-- Each native child is consulted only at the actual entered tree world
and the exact reached compression rounds. Neither retirement nor an
unrelated live state grants another exchange. -/
theorem trees_io {live : World → Prop} {m : Meaning} {b : Backend IO}
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : Trees.Inputs) {s : World}
    (available : TreePrimitives live m b sc mc inputs s) (initial : live s) :
    At (Trees.run b.sapling b.action sc mc inputs) s (fun out t =>
      out = Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) sc mc inputs ∧ live t) := by
  unfold Trees.run
  simp only [bind]
  obtain ⟨result,t,ran,expected,ht⟩ := sapling_io sc _ available.1 initial
  subst result
  refine At.bind (p := fun found u => found =
    SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) sc (Trees.saplingPlan inputs) ∧ u = t)
    ⟨_,t,ran,rfl,rfl⟩ ?_
  intro found u ⟨same,world⟩
  subst found u
  cases pureSapling : SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
      sc (Trees.saplingPlan inputs) with
  | error => exact At.pure ⟨rfl,ht⟩
  | ok a =>
    cases a with
    | error => exact At.pure ⟨rfl,ht⟩
    | ok node =>
      apply (action_io mc _ (available.2 node t (pureSapling ▸ ran)) ht).bind
      intro got v ⟨asExpected,hv⟩
      subst got
      cases NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) mc
          (Trees.modernPlan inputs) with
      | error => exact At.pure ⟨rfl,hv⟩
      | ok a =>
        cases a with
        | error => exact At.pure ⟨rfl,hv⟩
        | ok nodes => obtain ⟨_,_⟩ := nodes; exact At.pure ⟨rfl,hv⟩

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

/-- The selected validation has actually reached the tree boundary after
authorization; an earlier or already retired world is not an entry. -/
structure TreeReached (b : Backend IO) (q : Scope)
    (authorize : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance)))
    (initial : World) (c : Economics.Candidate) (w : Work) (reached : World) : Prop where
  worlds : ∃ start t a assurance, CollectReached b q initial c w.header start ∧
    beginWithHeader q c (.ok w.header) = .ok w ∧
    authorize c w start = .ok (.ok (a,assurance)) t ∧ b.milestone "authorized" t = .ok () reached

def TreeServices (live : World → Prop) (m : Meaning) (b : Backend IO) (q : Scope) (x : Prescription)
    (authorize : Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance)))
    (initial : World) : Prop :=
  ∀ c w t, Demanded q x c → TreeReached b q authorize initial c w t → live t →
    TreePrimitives live m b (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs t

@[no_expose] def OrdinaryTrees (live : World → Prop) (m : Meaning) (b : Backend IO)
    (q : Scope) (x : Prescription) (initial : World) : Prop :=
  TreeServices live m b q x (readOrdinary b) initial

@[no_expose] def BatchTrees (live : World → Prop) (m : Meaning) (backend : BatchBackend IO)
    (q : Scope) (x : Prescription) (initial : World) : Prop :=
  TreeServices live m backend.ordinary q x (readBatch backend) initial

/-- All effects after authorization, in order, through the actual world of
the returned certificate. In particular a batch lifetime may only be
read after these exact effects, not in an arbitrary live world. -/
structure ValidateTailReached (b : Backend IO) (q : Scope) (c : Economics.Candidate)
    (w : Work) (x : Prescription) (start finish : World) : Prop where
  worlds : ∃ entered built checked constructed,
    b.milestone "authorized" start = .ok () entered ∧
    Trees.run b.sapling b.action (saplingContext q b.treeJob c) (actionContext q b.treeJob c)
      w.effects.inputs entered = .ok (.ok x.trees) built ∧
    b.milestone "built" built = .ok () checked ∧
    b.milestone "constructed" checked = .ok () constructed ∧
    b.compare x.mmr constructed = .ok (.ok none) finish

def BatchTailReached (backend : BatchBackend IO) (q : Scope) (c : Economics.Candidate)
    (w : Work) (x : Prescription) (collected finished : World) : Prop :=
  ∃ authorized, backend.ordinary.milestone "collected" collected = .ok () authorized ∧
    ValidateTailReached backend.ordinary q c w x authorized finished

private theorem captured {act : IO α} {s : World} {P : α → World → Prop} (h : At act s P) :
    At act s (fun a t => act s = .ok a t ∧ P a t) := by
  obtain ⟨a,t,ran,post⟩ := h
  exact ⟨a,t,ran,ran,post⟩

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
    {evidence : Economics.Candidate → Work → Assurance → World → Prop} {s : World}
    (trees : TreeServices live m b q x authorizeIO s)
    (checked : ∀ c e, Demanded q x c → effects q.before c.prepared = .ok e →
      ∀ u, live u → CollectReached b q s c x.header u → At (authorizeIO c ⟨x.header,e,plan⟩) u (fun result t =>
        live t ∧ ∃ a assurance, result = .ok (a,assurance) ∧
          a.ledger.candidate = c ∧ evidence c ⟨x.header,e,plan⟩ assurance t))
    (liveAt : live s) :
    At (validateWithM b q authorizeIO) s (fun result t =>
      live t ∧ ∃ out, result = .ok out ∧ out.after = x.after q.before ∧
        ∃ c w authorized, Demanded q x c ∧ evidence c w out.assurance authorized ∧
          ValidateTailReached b q c w x authorized t) := by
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
  have builtEq : Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
      (NoteTreeStaged.idealExchange m.sinsemilla) (saplingContext q b.treeJob c) (actionContext q b.treeJob c) inputs =
      .ok x.trees := ran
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
  have collectReached : CollectReached b q s c x.header s₄ := ⟨s₁,s₂,s₃,admitted,prepared,observed,plannedAt⟩
  apply (captured (checked c e demand effect s₄ live₄ collectReached)).bind
  intro authorization s₅ ⟨actualAuth,live₅,a,assurance,checkedAt,money,reached⟩
  subst authorization
  apply (captured (env.milestone "authorized" s₅ live₅)).bind
  intro signaled s₆ ⟨authorizedAt,unit,live₆⟩
  subst signaled
  have arrived : TreeReached b q authorizeIO s c w s₆ :=
    ⟨s₄,s₅,a,assurance,collectReached,opened,actualAuth,authorizedAt⟩
  have built := trees_io (saplingContext q b.treeJob c) (actionContext q b.treeJob c) inputs
    (trees c w s₆ demand arrived live₆) live₆
  rw [builtEq] at built
  apply (captured built).bind
  intro treeResult s₇ ⟨actualTrees,returnedTrees,live₇⟩
  subst treeResult
  apply (captured (env.milestone "built" s₇ live₇)).bind
  intro builtValue s₈ ⟨actualBuilt,unit,live₈⟩
  subst builtValue
  rw [constructed]
  apply (captured (env.milestone "constructed" s₈ live₈)).bind
  intro constructedValue s₉ ⟨actualConstructed,unit,live₉⟩
  subst constructedValue
  apply (captured (env.compare s₉ live₉)).bind
  intro compared sFinal ⟨actualCompare,comparisonAt,liveFinal⟩
  subst compared
  have ledger : a.ledger.candidate.prepared.proposal = x.proposal := by rw [money,demand.prepared]; rfl
  have untouched : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout := by
    rw [Economics.Checked.balances,ledger]; exact source.unchanged
  simp only [comparison,issue,untouched,↓reduceIte]
  refine At.pure ⟨liveFinal,_,rfl,?_,c,w,s₅,demand,reached,
    ⟨s₆,s₇,s₈,s₉,authorizedAt,actualTrees,actualBuilt,actualConstructed,actualCompare⟩⟩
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
    {s : World} (trees : OrdinaryTrees live m b q x s)
    (collect : ∀ c, Demanded q x c → ∀ u, live u → CollectReached b q s c x.header u →
      At (b.collect c plan) u (fun out t => out = .ok r ∧ live t))
    (liveAt : live s) :
    At (validateM b q) s (fun result t => live t ∧
      ∃ out, result = .ok out ∧ out.after = x.after q.before ∧ out.assurance.entries = []) := by
  refine (validate_complete (evidence := fun _ _ assurance _ => assurance.entries = []) env source prior initialS initialM time
    trees ?_ liveAt).weaken ?_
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
    exact At.pure ⟨hs₂,_,_,rfl,same,rfl⟩
  · intro result t ⟨live,out,returned,post,_,_,_,_,deterministic,_⟩
    exact ⟨live,out,returned,post,deterministic⟩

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
    {collectedEvidence : ∀ c : Economics.Candidate, World → World →
      Batch.Answers (Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan) → Prop}
    (trees : BatchTrees live m backend q x s)
    (collect : ∀ c, Demanded q x c →
      let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
      ∀ u, live u → CollectReached backend.ordinary q s c x.header u →
      At (backend.collect p) u (fun result t =>
        live t ∧ ∃ observed, result = .ok observed ∧ BatchSource p r observed ∧ collectedEvidence c u t observed))
    (liveAt : live s) :
    At (validateBatchM backend q) s (fun result t => live t ∧
      ∃ out, result = .ok out ∧ out.after = x.after q.before ∧
        ∃ c, Demanded q x c ∧
          let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
          ∃ observed : Batch.Answers p, (∃ start finish, CollectReached backend.ordinary q s c x.header start ∧
              backend.collect p start = .ok (.ok observed) finish ∧ collectedEvidence c start finish observed ∧
              ∃ w, BatchTailReached backend q c w x finish t) ∧
            BatchSource p r observed ∧ out.assurance.entries = observed.entries ∧
            out.assurance.audited = observed.audited) := by
  refine (validate_complete (evidence := fun c _ assurance authorized =>
    let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
    ∃ observed : Batch.Answers p, (∃ start finish, CollectReached backend.ordinary q s c x.header start ∧
        backend.collect p start = .ok (.ok observed) finish ∧ collectedEvidence c start finish observed ∧
        backend.ordinary.milestone "collected" finish = .ok () authorized) ∧ BatchSource p r observed ∧
      assurance.entries = observed.entries ∧ assurance.audited = observed.audited)
      env source prior initialS initialM time trees ?_ liveAt).weaken ?_
  · intro c e demand _ u hu entered
    have recovery := source.obligations
    have same : r.recovery.job = c.job := recovery.recoveryOwner.trans demand.job.symm
    have job : c.job = Economics.recoveryJob c.prepared := by rw [demand.job,demand.prepared]
    have coinbase : RecoveryCoinbase c.prepared := demand.prepared.symm ▸ source.coinbase
    have payouts : Economics.Payouts c.schedule.required c.prepared.proposal.rows := by
      rw [demand.schedule,demand.prepared]; exact source.paid
    obtain ⟨ledger,econ,ledgerOwner,_⟩ := finish_resolution same job coinbase
      (by rw [demand.job]; exact recovery.recovery) payouts
    unfold readBatch
    obtain ⟨_,s₁,observedAt,hs₁,observed,rfl,rows,evidence⟩ := collect c demand u hu entered
    refine At.bind (p := fun result t => result = .ok observed ∧ t = s₁)
      ⟨_,s₁,observedAt,rfl,rfl⟩ ?_
    intro collected t ⟨collectionAt,worldAt⟩
    subst collected t
    apply (captured (env.milestone "collected" s₁ hs₁)).bind
    intro reportReady authorizedAt ⟨reportRan,unit,hs₂⟩
    subst reportReady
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
      ledgerOwner,observed,⟨u,s₁,entered,observedAt,evidence,reportRan⟩,rows,rfl,rfl⟩
  · intro result t h
    obtain ⟨alive,out,accepted,after,c,w,authorized,sourceAt,⟨observed,⟨u,v,entered,collected,evidence,signal⟩,
      rows,entries,audited⟩,tail⟩ := h
    exact ⟨alive,out,accepted,after,c,sourceAt,observed,⟨u,v,entered,collected,evidence,w,authorized,signal,tail⟩,
      rows,entries,audited⟩

theorem batch_complete {live m backend q x plan r} (env : Services live m backend.ordinary q x)
    (source : Admitted m q x plan backend.ordinary.build r) (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (collect : ∀ c, Demanded q x c →
      let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c plan
      ∀ s, live s → At (backend.collect p) s (fun result t =>
        live t ∧ ∃ observed, result = .ok observed ∧ BatchSource p r observed))
    {s : World} (trees : BatchTrees live m backend q x s) (liveAt : live s) :
    At (validateBatchM backend q) s (fun result t => live t ∧
      ∃ out, result = .ok out ∧ out.after = x.after q.before) :=
  (batch_complete_owned (collectedEvidence := fun _ _ _ _ => True) env source prior initialS initialM time trees
    (fun c demand u hu _ => (collect c demand u hu).weaken fun _ _ ⟨alive,out,ready,rows⟩ =>
      ⟨alive,out,ready,rows,trivial⟩) liveAt).weaken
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
