module

public import Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8CapacityReplay
public import Zcash.Experimental.NU8.Resources.Sufficiency
public import Zcash.Experimental.NU8.Resources.Hash
public import Zcash.Experimental.NU8.Resources.OldDigest
public import Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Selection
public import Zcash.Runtime.NU8ReportRefinement
public import Zcash.Experimental.NU8.Selection.LiveBook

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Chain.Historical
open Zcash.Validation.Historical hiding State

/-- The selected deployment, actual parent, original wire grammar and owner
coordinates. This domain has no transcript extent, request count, measured
peak, operational quota, or successful worker invocation. -/
structure SupportedSource (m : Meaning) (s : State) (generation : Nat) (raw : Branch.Input)
    (i : SourceHistory.Input) : Prop where
  original : Resources.Domain m s generation raw i
  configured : Configured s
  active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1
  generationABI : generation < 2 ^ 64
  faithful : Fidelity m s
  initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile
  initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla

/-- Validity of the source occurrences is separate from representability and
from actual provider availability. The receipt time is independently eligible;
retry is on a freshly issued scope and does not change the original bytes. -/
structure SourceAllowed (m : Meaning) (s : State) (generation : Nat) (raw : Branch.Input)
    (i : SourceHistory.Input) (build : Authorization.PQ.Build) : Prop where
  replies : SourceReplies.Source m (scope s generation raw) (i.retained s) build
  time : Header.Eligible (scope s generation raw) i.block

namespace Workspace
open Zcash.Transaction.Digest.V7

/-- Count a preimage, its personalization and the checked 32-byte reply.
Sharing is not needed for this estimate: separately retained projections of
one object can each be charged its full byte payload. -/
def traceBytes (xs : List Observation) : Nat :=
  (xs.map (·.request.input.size)).sum + 48 * xs.length

private def scheduleBytes (widths : List Nat) : Nat :=
  widths.sum + 48 * widths.length

private theorem scheduleBytes_append (a b : List Nat) :
    scheduleBytes (a ++ b) = scheduleBytes a + scheduleBytes b := by
  simp [scheduleBytes, List.sum_append, Nat.mul_add]
  omega

private theorem traceBytes_eq (xs : List Observation) :
    traceBytes xs = scheduleBytes (xs.map (·.request.input.size)) := by
  simp [traceBytes, scheduleBytes]

private def rootsReserved (p : Plan) : Nat :=
  scheduleBytes (Resources.Hash.planLengths p)

private theorem purePlan_bytes (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Zcash.Transaction.Digest.V7.Scope) (plan : Plan) :
    traceBytes (purePlan hash scope plan).trace = rootsReserved plan := by
  rw [traceBytes_eq, Resources.Hash.purePlan_lengths]
  rfl

private def itemRetained : Block.Item → Nat
  | .old _ => 0
  | .v7 _ _ plan => Resources.Capacity.space plan.txid.body + Resources.Capacity.space plan.auth.body + rootsReserved plan

private def projectedTrace (r : Block.Row) : Nat :=
  match r.body with | .old _ => 0 | .v7 _ roots => traceBytes roots.trace

private def itemPayload : Block.Item → Nat
  | .old _ => 0
  | .v7 _ _ plan => Resources.Capacity.space plan.txid.body + Resources.Capacity.space plan.auth.body

private theorem project_bytes (sha hash job offset) (items : List Block.Item) :
    (items.map itemPayload).sum +
      ((items.zipIdx offset).map (fun item => projectedTrace (Block.project sha hash job item))).sum =
      (items.map itemRetained).sum := by
  induction items generalizing offset with
  | nil => rfl
  | cons item rest ih =>
    have tail := ih (offset + 1)
    cases item with
    | old plan =>
      cases plan <;>
        simpa [List.zipIdx, itemPayload, itemRetained, projectedTrace, Block.project, Block.row5, Block.row6] using tail
    | v7 original joined plan =>
      have head : projectedTrace (Block.project sha hash job (.v7 original joined plan, offset)) =
          rootsReserved plan := purePlan_bytes hash ⟨job,offset⟩ plan
      simp only [List.zipIdx, List.map_cons, List.sum_cons, itemPayload, itemRetained, head]
      omega

private def cachedTrace (r : Coins.Resolved) : Nat :=
  match r.frame.body with | .old _ => 0 | .modern _ roots => traceBytes roots.trace

private def cacheReserved (r : Coins.Resolved) : Nat :=
  match r.frame.body with
  | .old _ => 0
  | .modern view _ => rootsReserved (Build.plan (fields view) none)

private theorem read_bytes {p x f} (original : Resources.ResolutionCost.Read p x f) :
    ∀ r : Coins.Resolved, r.frame = f → cachedTrace r = cacheReserved r := by
  intro r same
  rcases original with old | ⟨view, result, _, _, _, _, computed, eq⟩
  · cases old <;> simp [cachedTrace, cacheReserved, same]
  · simp [cachedTrace, cacheReserved, same, eq, computed, purePlan_bytes, Build.to_source]

private theorem cache_bytes {co h p parent n seen table xs rows after}
    (walk : Coins.Walk co h (Resources.ResolutionCost.Read p) parent n seen table xs rows after) :
    (rows.map cachedTrace).sum = (rows.map cacheReserved).sum := by
  induction walk with
  | nil => rfl
  | cons _ source _ _ _ _ _ _ _ _ _ ih =>
    simp [read_bytes source _ rfl, ih]

private def signingExtra (s : Option Computed) : Nat :=
  Resources.ResolutionCost.signingBytes s + (s.bind (·.work)).elim 0 (fun (_, sites) =>
    48 * (3 + sites.length))

private def computedTrace (s : Option Computed) : Nat :=
  s.elim 0 (fun x => traceBytes x.result.trace)

private def signingScratch (s : Option Computed) : Nat :=
  (s.bind (·.work)).elim 0 (fun (coins, sites) =>
    let widths := Resources.Hash.signingLengths (Build.sign coins sites)
    widths.sum + scheduleBytes widths)

private theorem signed_bytes {p r s} (source : Coins.Signed p r s) :
    computedTrace s = cachedTrace r + signingExtra s ∧ signingScratch s ≤ 2 * signingExtra s := by
  cases h : r.frame.body with
  | old old =>
    have none : s = none := by simpa [Coins.Signed, h] using source
    subst s
    simp [computedTrace, cachedTrace, h, signingExtra, signingScratch, Resources.ResolutionCost.signingBytes]
  | modern view roots =>
    simp only [Coins.Signed, h] at source
    obtain ⟨_,sites,_,rfl⟩ := source
    let x : Computed := ⟨Coins.signingQuery p r, view, some (Coins.signingCoins r, sites),
      Coins.cachedMeaning (Coins.signingQuery p r).scope roots (Build.sign (Coins.signingCoins r) sites)⟩
    have ran : x.result =
        Coins.signCached x.query.scope roots (Build.sign (Coins.signingCoins r) sites) :=
      (Coins.signCached_model ..).symm
    have newer := Resources.ResolutionCost.signingBytes_exact x _ sites rfl roots ran
    have lengths : x.result.trace.map (·.request.input.size) =
        roots.trace.map (·.request.input.size) ++ Resources.Hash.signingLengths
          (Build.sign (Coins.signingCoins r) sites) :=
      congrArg (fun (res : Result) => res.trace.map (·.request.input.size)) ran |>.trans
        (Resources.Hash.signCached_lengths ..)
    let widths := Resources.Hash.signingLengths (Build.sign (Coins.signingCoins r) sites)
    have trimmed : ((roots.trace.map (·.request.input.size)) ++ widths).drop roots.trace.length = widths := by
      simpa only [List.length_map] using
        (List.drop_left (l₁ := roots.trace.map (·.request.input.size)) (l₂ := widths))
    rw [List.map_drop, lengths, trimmed] at newer
    have count : widths.length = 3 + sites.length := by
      simp [widths, Resources.Hash.signingLengths, Build.sign, Resources.Hash.rootEdges,
        Resources.Hash.messageEdges]
      omega
    have extra : signingExtra (some x) = scheduleBytes widths := by
      change Resources.ResolutionCost.signingBytes (some x) + 48 * (3 + sites.length) = _
      simp only [scheduleBytes, count, newer]
    constructor
    · change computedTrace (some x) = _
      rw [show computedTrace (some x) = traceBytes x.result.trace from rfl, traceBytes_eq,
        lengths, scheduleBytes_append, extra, cachedTrace, h]
      change _ = traceBytes roots.trace + scheduleBytes widths
      rw [traceBytes_eq]
    · change widths.sum + scheduleBytes widths ≤ 2 * signingExtra (some x)
      rw [extra]
      simp only [scheduleBytes]
      omega

private theorem signed_rows_bytes {p rs ss} (source : Coins.SignedRows p rs ss) :
    (ss.map computedTrace).sum = (rs.map cachedTrace).sum + (ss.map signingExtra).sum ∧
    (ss.map signingScratch).sum ≤ 2 * (ss.map signingExtra).sum := by
  induction source with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons hd _ ih =>
    have head := signed_bytes hd
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Simultaneous input/output payloads at the V7 expression evaluator's
actual left-to-right cuts. Byte sizes come from the operands and result of
the maintained evaluator, not from a resource counter. Checked observations
are accounted for separately by `traceBytes`, including completed siblings. -/
inductive MessageWindow (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Zcash.Transaction.Digest.V7.Scope) : Message → Nat → Prop where
  | literal (b : ByteArray) : MessageWindow hash scope (.bytes b) b.size
  | left : MessageWindow hash scope a n → MessageWindow hash scope (.cat a b) n
  | right : MessageWindow hash scope b n →
      MessageWindow hash scope (.cat a b) ((Staged.pureMessage hash scope a).1.size + n)
  | append : MessageWindow hash scope (.cat a b)
      ((Staged.pureMessage hash scope a).1.size + (Staged.pureMessage hash scope b).1.size +
        (Staged.pureMessage hash scope (.cat a b)).1.size)
  | beforeHash : MessageWindow hash scope a n → MessageWindow hash scope (.hash role person a) n
  | hashReply : MessageWindow hash scope (.hash role person a)
      ((Staged.pureMessage hash scope a).1.size +
        (Staged.pureMessage hash scope (.hash role person a)).1.size)

private theorem messageWindow_le {hash scope msg n} (cut : MessageWindow hash scope msg n) :
    n ≤ Resources.Capacity.evalPeak msg := by
  induction cut with
  | literal => exact Nat.le_refl _
  | left _ ih => exact ih.trans (Nat.le_max_left ..)
  | right _ ih =>
    simp only [Resources.Capacity.evalPeak, Staged.pureMessage_value, Message.eval_size]
    exact (Nat.add_le_add_left ih _).trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
  | @append a b =>
    simp only [Resources.Capacity.evalPeak, Staged.pureMessage_value, Message.eval_size, Message.size]
    have same : a.size + b.size + (a.size + b.size) = 2 * (a.size + b.size) := by omega
    rw [same]
    exact (Nat.le_max_right ..).trans (Nat.le_max_right ..)
  | beforeHash _ ih => exact ih.trans (Nat.le_max_left ..)
  | hashReply =>
    simp only [Resources.Capacity.evalPeak, Staged.pureMessage_value, Message.eval_size, Message.size]
    exact Nat.le_max_right ..

/-- A hash root owns the final checked reply as well as the bytes retained
across the call. -/
inductive RootWindow (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Zcash.Transaction.Digest.V7.Scope) (root : Root) : Nat → Prop where
  | body : MessageWindow hash scope root.body n → RootWindow hash scope root n
  | reply : RootWindow hash scope root ((Staged.pureMessage hash scope root.body).1.size +
      (Staged.pureRoot hash scope root).1.val.size)

private theorem rootWindow_le {hash scope root n} (cut : RootWindow hash scope root n) :
    n ≤ max (Resources.Capacity.evalPeak root.body) (root.body.size + 32) := by
  cases cut with
  | body reached => exact (messageWindow_le reached).trans (Nat.le_max_left ..)
  | reply =>
    rw [Staged.pureMessage_value, Message.eval_size, (Staged.pureRoot hash scope root).1.property]
    exact Nat.le_max_right ..

private def rootScratch (plan : Plan) : Nat :=
  max (max (Resources.Capacity.evalPeak plan.txid.body) (plan.txid.body.size + 32))
      (max (Resources.Capacity.evalPeak plan.auth.body) (plan.auth.body.size + 32))

private def rootRoom (plan : Plan) : Nat :=
  2 * (Resources.Capacity.space plan.txid.body + Resources.Capacity.space plan.auth.body) + 32

private theorem rootScratch_le (plan : Plan) : rootScratch plan ≤ rootRoom plan := by
  have tx := Resources.Capacity.evalPeak_le plan.txid.body
  have auth := Resources.Capacity.evalPeak_le plan.auth.body
  have txSize := (Resources.Capacity.space_enough plan.txid.body _ (Nat.le_refl _)).2
  have authSize := (Resources.Capacity.space_enough plan.auth.body _ (Nat.le_refl _)).2
  simp only [rootScratch, rootRoom, Nat.max_le]
  omega

private def zipBytes (node : Zcash.Transaction.Digest.V5.Node) : Nat :=
  2 * (Resources.OldDigest.actualLengths Zcash.Primitives.Blake2b256.Model.hash node).sum +
    48 * Resources.OldDigest.calls node

private def zipReserve (node : Zcash.Transaction.Digest.V5.Node) : Nat :=
  2 * Resources.OldDigest.bytes node + 48 * Resources.OldDigest.calls node

private theorem zipBytes_eq (node : Zcash.Transaction.Digest.V5.Node) :
    zipBytes node = zipReserve node := by
  simp [zipBytes, zipReserve, Resources.OldDigest.actualLengths_eq, Resources.OldDigest.bytes]

private def oldProjection (measure : Zcash.Transaction.Digest.V5.Node → Nat)
    (plan : MixedBlockProjection.PlannedTransaction) : Nat :=
  match plan with
  | .preV5 v _ _ =>
    2 * (Zcash.Transaction.Identity.PreV5.originalBytes
      (SupportedBlockProjection.restrictedCursor v)).size + 64
  | .v5 v _ => measure (Resources.OldDigest.identityTree (.v5 v)) +
      measure (Resources.OldDigest.authorizationTree (.v5 v))
  | .v6 v _ => measure (Resources.OldDigest.identityTree (.v6 v)) +
      measure (Resources.OldDigest.authorizationTree (.v6 v))

private def itemScratch : Block.Item → Nat
  | .old item => oldProjection zipBytes item
  | .v7 _ _ plan => rootScratch plan

private def itemRoom : Block.Item → Nat
  | .old item => oldProjection zipReserve item
  | .v7 _ _ plan => rootRoom plan

private theorem itemScratch_le (item : Block.Item) : itemScratch item ≤ itemRoom item := by
  cases item with
  | old p => cases p <;> simp [itemScratch, itemRoom, oldProjection, zipBytes_eq]
  | v7 _ _ plan => exact rootScratch_le plan

private def cachedScratch (r : Coins.Resolved) : Nat :=
  match r.frame.body with
  | .old _ => 0
  | .modern view _ =>
    let plan := Build.plan (fields view) none
    Resources.Capacity.space plan.txid.body + Resources.Capacity.space plan.auth.body + rootScratch plan

private def cachedRoom (r : Coins.Resolved) : Nat :=
  match r.frame.body with
  | .old _ => 0
  | .modern view _ =>
    let plan := Build.plan (fields view) none
    Resources.Capacity.space plan.txid.body + Resources.Capacity.space plan.auth.body + rootRoom plan

private theorem sum_bound {α : Type} (xs : List α) (observed reserved : α → Nat)
    (fits : ∀ x, observed x ≤ reserved x) :
    (xs.map observed).sum ≤ (xs.map reserved).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (fits x) ih

@[no_expose] def planBytes (p : Policy.Prepared) : Nat :=
  (p.flight.plan.items.map itemPayload).sum + (p.block.rows.map projectedTrace).sum +
  (p.proposal.rows.map cachedTrace).sum + (p.proposal.signatures.map computedTrace).sum

private def planRoom (f : Policy.Flight) (p : Coins.Proposal) : Nat :=
  (f.plan.items.map itemRetained).sum + 2 * (p.rows.map cacheReserved).sum +
  (p.signatures.map signingExtra).sum

private def oldJobsRoom (jobs : List OldScript.Job) : Nat :=
  (jobs.map (Resources.OldDigest.tagBudget zipReserve)).sum

private def oldSigningRoom (epoch : Nat) (rows : List Coins.Resolved) : Nat :=
  (rows.map fun row => (OldScript.jobsFor epoch row).toOption.elim 0 oldJobsRoom).sum

private theorem old_jobs_room {epoch rows jobs}
    (planned : OldScript.planRows epoch rows = .ok jobs) :
    oldJobsRoom jobs = oldSigningRoom epoch rows := by
  induction rows generalizing jobs with
  | nil => cases planned; rfl
  | cons row rows ih =>
    cases head : OldScript.jobsFor epoch row with
    | error err => simp [OldScript.planRows, head, bind, Except.bind] at planned
    | ok front =>
      cases tail : OldScript.planRows epoch rows with
      | error err => simp [OldScript.planRows, head, tail, bind, Except.bind] at planned
      | ok back =>
        simp [OldScript.planRows, head, tail, bind, Except.bind, pure, Except.pure] at planned
        subst jobs
        have rest := ih tail
        simp only [oldSigningRoom, List.map_cons, List.sum_cons, head, Except.toOption, Option.elim_some]
        change oldJobsRoom (front ++ back) = oldJobsRoom front + oldSigningRoom epoch rows
        rw [← rest]
        simp [oldJobsRoom]

private theorem member_sum {α : Type} (f : α → Nat) {xs : List α} {x : α} (member : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with rfl | m
    · exact Nat.le_add_right ..
    · exact (ih m).trans (Nat.le_add_left ..)

private def oldBindingTree (source : Block.Wire.Tx × Coins.Resolved) :
    Option Zcash.Transaction.Digest.V5.Node := do
  let outputs ← (MixedShielded.previous source.2).toOption
  match source.1 with
  | .old (.v5 v) => (Zcash.Transaction.SignatureDigest.V5.tree v
      (V5SignatureDigest.shieldedContext outputs)).toOption
  | .old (.v6 v) => (Zcash.Transaction.SignatureDigest.V6.tree v
      (V6SignatureDigest.shieldedContext outputs)).toOption
  | _ => none

private def bindingBuffers (measure : Zcash.Transaction.Digest.V5.Node → Nat)
    (txs : List Block.Wire.Tx) (rows : List Coins.Resolved) : Nat :=
  ((txs.zip rows).map fun row => (oldBindingTree row).elim 0 measure).sum

private theorem bindingBuffers_eq (txs : List Block.Wire.Tx) (rows : List Coins.Resolved) :
    bindingBuffers zipBytes txs rows = bindingBuffers zipReserve txs rows := by
  simp only [bindingBuffers]
  congr 1
  apply List.map_congr_left
  intro source _
  cases oldBindingTree source <;> simp [zipBytes_eq]

private def signingBuffers (p : Coins.Proposal) : Nat :=
  (p.signatures.map signingScratch).sum + (p.rows.map Resources.ResolutionCost.spentScriptBytes).sum

private def signingRoom (p : Coins.Proposal) : Nat :=
  2 * (p.signatures.map signingExtra).sum + (p.rows.map Resources.ResolutionCost.spentScriptBytes).sum

@[no_expose] def live (p : Policy.Prepared) : Nat :=
  planBytes p + (p.flight.plan.items.map itemScratch).sum +
    (p.proposal.rows.map cachedScratch).sum + signingBuffers p.proposal +
    bindingBuffers zipBytes p.block.view.transactions p.proposal.rows

@[no_expose] def reserve (f : Policy.Flight) (p : Coins.Proposal) : Vector :=
  let kept := planRoom f p
  workspace (kept + (f.plan.items.map itemRoom).sum +
    (p.rows.map cachedRoom).sum + signingRoom p +
    bindingBuffers zipReserve f.plan.view.transactions p.rows +
    oldSigningRoom f.context.block.epoch p.rows) kept

/-- Digest expression operands and output, plus all simultaneously retained
plan payloads and checked traces. The sums intentionally overestimate
overlap across occurrences and count aliases independently. This is a
byte-payload model, not Lean's allocator, primitive state or object headers.
Source backing arrays, Script verification records, provider frames, state
objects and observations have separate owners and capacity coordinates. -/
structure Room (host : Vector) (p : Policy.Prepared) : Prop where
  retained : planBytes p ≤ host .retainedPlanBytes
  liveBytes : live p ≤ host .scratchBytes
  oldTrial : ∀ jobs, OldScript.plan p = .ok jobs → ∀ j ∈ jobs, ∀ trial node,
    Resources.OldDigest.trialPlan j trial = .ok (.modern node) →
    live p + (2 * (Resources.OldDigest.actualLengths Zcash.Primitives.Blake2b256.Model.hash node).sum +
      48 * Resources.OldDigest.calls node) ≤ host .scratchBytes

/-- When projection reaches one root of an original V7 item, the already
retained plan/trace payloads and that evaluator's simultaneous operands fit
together, rather than obtaining two unrelated upper bounds. -/
theorem Room.project_v7 {host p} (room : Room host p) {original joined plan}
    (member : Block.Item.v7 original joined plan ∈ p.flight.plan.items)
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {scope : Zcash.Transaction.Digest.V7.Scope}
    {root : Root} (role : root = plan.txid ∨ root = plan.auth)
    {n : Nat} (window : RootWindow hash scope root n) :
    planBytes p + n ≤ host .scratchBytes := by
  have within := rootWindow_le window
  have here : n ≤ itemScratch (.v7 original joined plan) := by
    rcases role with rfl | rfl
    · exact within.trans (Nat.le_max_left ..)
    · exact within.trans (Nat.le_max_right ..)
  have capacity := room.liveBytes
  unfold live at capacity
  have item := here.trans (member_sum itemScratch member)
  omega

/-- In cached signing the same already resolved occurrence selects the
three spent-vector roots and every suffix. Their existing trace is covered
by `planBytes`; charge a second copy of the scheduled inputs for concurrent
construction, together with the checked outputs. -/
theorem Room.signing_v7 {host p} (room : Room host p) {signed : Computed}
    (member : some signed ∈ p.proposal.signatures) {coins sites}
    (selected : signed.work = some (coins, sites)) :
    let widths := Resources.Hash.signingLengths (Build.sign coins sites)
    planBytes p + widths.sum + (widths.sum + 48 * widths.length) ≤ host .scratchBytes := by
  have reached := member_sum signingScratch member
  simp only [signingScratch, Option.bind_some, selected, Option.elim_some, scheduleBytes] at reached
  have capacity := room.liveBytes
  unfold live signingBuffers at capacity
  dsimp only
  omega

end Workspace

/-- Conservative sum of owned byte payloads, including both live V7 roots,
resolver caches, and the complete selected signing extension. -/
def sourceWorkspace (i : SourceHistory.Input) : Vector :=
  Workspace.reserve i.flight i.proposal

/-- Exact source coordinates are used for work and state. Individual wire
producers choose their own envelopes, including association echoes and
transport framing. This makes prices independent of whether the worker
later reaches a guard or stops at its first refused occurrence. -/
def need (m : Meaning) (s : State) (g : Nat) (raw : Branch.Input) (i : SourceHistory.Input) (wire : Wire) : Vector :=
  let q := scope s g raw
  schedule [attempt m q (some ((i.retained s).view q)), sourceWorkspace i, wire.vector]

theorem wire_covered {m s g raw i w h} (cover : Covers h (need m s g raw i w)) : Covers h w.vector :=
  cover.trans (schedule_member (by simp))

/-- Instantiate the aggregate payload bound at the prepared view used by the
actual source job. The view equality is obtained from staged preparation or
the source-indexed shielded plan; no observed size or success is a premise. -/
theorem workspace_covered {m s g raw i w h p}
    (source : SupportedSource m s g raw i) (cover : Covers h (need m s g raw i w))
    (prepared : p = (i.retained s).view (scope s g raw)) : Workspace.Room h p := by
  subst p
  have room : Covers h (sourceWorkspace i) := cover.trans (schedule_member (by simp))
  obtain ⟨_,_,_,_,_,table,imported,walk,signed,_⟩ := source.original.resolution.coins
  have cached := Workspace.cache_bytes walk
  obtain ⟨extension,signing⟩ := Workspace.signed_rows_bytes signed
  have kept : Workspace.planBytes ((i.retained s).view (scope s g raw)) =
      Workspace.planRoom i.flight i.proposal := by
    change (i.flight.plan.items.map Workspace.itemPayload).sum + (i.block.rows.map Workspace.projectedTrace).sum +
      (i.proposal.rows.map Workspace.cachedTrace).sum + (i.proposal.signatures.map Workspace.computedTrace).sum = _
    rw [source.original.projections.rows, List.map_map]
    have projected := Workspace.project_bytes m.sha Zcash.Primitives.Blake2b256.Model.hash g 0 i.flight.plan.items
    simp only [Function.comp_def, Workspace.planRoom] at *
    omega
  have peak :
      Workspace.live ((i.retained s).view (scope s g raw)) ≤
        Workspace.planRoom i.flight i.proposal + (i.flight.plan.items.map Workspace.itemRoom).sum +
        (i.proposal.rows.map Workspace.cachedRoom).sum + Workspace.signingRoom i.proposal +
        Workspace.bindingBuffers Workspace.zipReserve i.flight.plan.view.transactions i.proposal.rows := by
    change Workspace.planBytes ((i.retained s).view (scope s g raw)) +
      (i.flight.plan.items.map Workspace.itemScratch).sum + (i.proposal.rows.map Workspace.cachedScratch).sum +
      Workspace.signingBuffers i.proposal +
      Workspace.bindingBuffers Workspace.zipBytes i.block.view.transactions i.proposal.rows ≤ _
    rw [kept, source.original.projections.view, Workspace.bindingBuffers_eq]
    apply Nat.add_le_add_right
    apply Nat.add_le_add _ (Nat.add_le_add_right signing _)
    apply Nat.add_le_add
    · exact Nat.add_le_add_left (Workspace.sum_bound _ _ _ Workspace.itemScratch_le) _
    · exact Workspace.sum_bound _ _ _ (fun row => by
        unfold Workspace.cachedScratch Workspace.cachedRoom
        split
        · rfl
        · exact Nat.add_le_add_left (Workspace.rootScratch_le _) _)
  have full := room .scratchBytes
  refine ⟨kept.le.trans (room .retainedPlanBytes), peak.trans (Nat.le_trans (Nat.le_add_right ..) full), ?_⟩
  intro jobs planned j member trial node demanded
  have cost := Resources.OldDigest.trial_tree_bound Workspace.zipReserve j trial demanded
  have due := Workspace.member_sum (Resources.OldDigest.tagBudget Workspace.zipReserve) member
  have allocation := Workspace.old_jobs_room planned
  have reserved : Workspace.zipBytes node ≤ Workspace.oldSigningRoom i.flight.context.block.epoch i.proposal.rows :=
    (Workspace.zipBytes_eq node).le.trans (cost.trans (due.trans allocation.le))
  exact (Nat.add_le_add peak reserved).trans full

/-- In the same source scope and original generation, this is the actual
staged preparer's candidate, not an independently proposed worker image. -/
theorem staged_workspace {m s g raw i w h trees mmr}
    (source : SupportedSource m s g raw i) (cover : Covers h (need m s g raw i w)) :
    ∃ c, Economics.staged (Digest.send m.sha) (scope s g raw) = .ok c ∧
      Demanded (scope s g raw) (i.fill trees mmr) c ∧ Workspace.Room h c.prepared := by
  have facts := source.original.facts.prepared source.configured source.active source.generationABI trees mmr
  obtain ⟨c,_,staged,demand⟩ := facts.complete
  exact ⟨c,staged,demand,workspace_covered source cover demand.prepared⟩

/-- The supported source determines the canonical cache extensions and
original proof demand without any executable success premise. -/
theorem SupportedSource.admitted {m s g raw i build} (d : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i build) :
    ∃ trees mmr plan answers, SourceHistory.Canonical m s g raw i trees mmr ∧
      Admitted m (scope s g raw) (i.fill trees mmr) plan build answers :=
  d.original.facts.admitted allowed.replies d.configured d.active d.generationABI d.faithful d.initialS d.initialM

/-- Report extent computed by the immutable snapshot's reached encoding
schedule. The terminal LF record is included even though the emitted
high-water counters describe only the already sent prefix. -/
def reportExtent (o : Report.Outcome) (measured : Report.Extent) : Resources.RouteCapacity.Extent :=
  ⟨measured.wireBytes,ReportRefinement.requiredFrameBytes o measured,measured.frames⟩

/-- Deleting an optional detail document does not delete the mandatory
attempt row. `selectedRows` accounts for the bytes of whichever document
is selected and includes the whole first attempted append on failure. -/
def attemptSpool (selectedRows : List Nat) : Vector
  | .attemptSpoolBytes => ReportRefinement.requiredAttemptSpoolBytes selectedRows
  | .attemptSpoolEntries => selectedRows.length
  | _ => 0

theorem attempted_spool_storage {pre tail : List Nat} {first : Nat} {host : Vector}
    (room : Covers host (attemptSpool (pre ++ first :: tail))) :
    ReportRefinement.requiredAttemptSpoolBytes (pre ++ [first]) ≤ host .attemptSpoolBytes := by
  apply Nat.le_trans (ReportRefinement.requiredAttemptSpoolBytes_mono (pre ++ [first]) tail)
  simpa only [List.append_assoc,List.singleton_append,attemptSpool] using room .attemptSpoolBytes

/-- Compose with the shared worker publication boundary. A failed oversized
output, short pipe or incomplete report propagates the actual IO error
after the already prescribed publication. The command is not reissued. -/
theorem report_stopped {publish : IO α} {report : α → IO Unit} {s : World} {p : α → World → Prop}
    (source : At publish s p)
    (incomplete : ∀ a t, p a t → ∃ e u, report a t = .error e u) :
    ∃ a t e u, publish s = .ok a t ∧ p a t ∧
      Report.publishThenReport publish report s = .error e u := by
  obtain ⟨a,t,ran,ha⟩ := source
  obtain ⟨e,u,error⟩ := incomplete a t ha
  exact ⟨a,t,e,u,ran,ha,ReportRefinement.publishThenReport_output_error ran error⟩

namespace BatchSchedule
open Parallel.SpendBatch

private def groupAt (p : Parallel.Plan) (localAction localSapling : Bool)
    (slot : MixedShielded.Job × Nat) : Option (Group p) :=
  if (localAction && LocalActionCheck.covers slot.1) ||
      !(localSapling && slot.1.pool == .sapling) then
    (select p slot.2).filter Batch.eligible
  else none

/-- Only logical source occurrences create groups. Neither a split JSON
record nor a separately drained child process creates another opportunity. -/
@[no_expose] def groups (p : Parallel.Plan) (localAction localSapling : Bool) : List (Group p) :=
  p.shielded.zipIdx.filterMap (groupAt p localAction localSapling)

private theorem ordinary_group {p limits localSapling slot r}
    (h : NU8BatchWire.request p limits localSapling slot = .ok r) :
    r.group = groupAt p false localSapling slot := by
  obtain ⟨j,i⟩ := slot
  by_cases localOnly : (localSapling && j.pool == .sapling) = true
  · simp [NU8BatchWire.request,localOnly,pure,Except.pure] at h
    subst r
    simp [groupAt,localOnly]
  · cases sent : NU8RedJubjub.prepareRequest p.owner.session p.mixed limits i j with
    | error e => simp [NU8BatchWire.request,localOnly,sent,bind,Except.bind] at h
    | ok msg =>
      simp [NU8BatchWire.request,localOnly,sent,bind,Except.bind,pure,Except.pure] at h
      subst r
      simp [groupAt,localOnly]

private theorem local_group {p limits localSapling slot r}
    (h : NU8BatchWire.requestLocalAction p limits localSapling slot = .ok r) :
    r.group = groupAt p true localSapling slot := by
  by_cases covered : LocalActionCheck.covers slot.1 = true
  · simp [NU8BatchWire.requestLocalAction,covered] at h
    subst r
    simp [groupAt,covered]
  · exact (ordinary_group (by simpa [NU8BatchWire.requestLocalAction,covered] using h)).trans
      (by simp [groupAt,covered])

private theorem map_group {α β γ : Type} {build : α → Except String β}
    {expected : α → Option γ} {owned : β → Option γ}
    (atSlot : ∀ j r, build j = .ok r → owned r = expected j)
    {jobs : List α} {rows : List β} (same : jobs.mapM build = .ok rows) :
    rows.filterMap owned = jobs.filterMap expected := by
  induction jobs generalizing rows with
  | nil => cases same; rfl
  | cons j jobs ih =>
    cases first : build j with
    | error e => simp [List.mapM_cons,first,bind,Except.bind] at same
    | ok r =>
      cases tail : jobs.mapM build with
      | error e => simp [List.mapM_cons,first,tail,bind,Except.bind] at same
      | ok rest =>
        simp [List.mapM_cons,first,tail,bind,Except.bind,pure,Except.pure] at same
        subst rows
        simp only [List.filterMap_cons,atSlot j r first,ih tail]

@[no_expose] def ordinaryRequests (p : Parallel.Plan) (k : NU8MixedShieldedWire.Limits) (localSapling : Bool) :
    Except String (List (NU8BatchWire.Request p)) :=
  p.shielded.zipIdx.mapM (NU8BatchWire.request p k localSapling)

@[no_expose] def localRequests (p : Parallel.Plan) (k : NU8MixedShieldedWire.Limits) (localSapling : Bool) :
    Except String (List (NU8BatchWire.Request p)) :=
  p.shielded.zipIdx.mapM (NU8BatchWire.requestLocalAction p k localSapling)

theorem ordinary_groups {p limits localSapling rows}
    (h : ordinaryRequests p limits localSapling = .ok rows) :
    rows.filterMap NU8BatchWire.Request.group = groups p false localSapling :=
  map_group (fun _ _ => ordinary_group) h

theorem local_groups {p limits localSapling rows}
    (h : localRequests p limits localSapling = .ok rows) :
    rows.filterMap NU8BatchWire.Request.group = groups p true localSapling :=
  map_group (fun _ _ => local_group) h

end BatchSchedule

namespace Selection
open Lean Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical

/-- The wrapper the real selector invokes, including the mandatory attempt
spool and deadline confirmation. The callback changes neither the result nor
the selected checker; it owns only that attempt's private diagnostics. -/
@[no_expose] def recordedValidators := @NU8Selection.observedValidators

@[no_expose] def decodeOwner : Json → Except String Owner := NU8Selection.readOwner

/-- A canonical publish command supplies only an owner, its saved ticket
owner, the observe bit and the caller's attempt budget. `tip`, work,
retained inputs and authorization evidence are not command fields. -/
structure PublishCommand (ss : NU8Selection.Session) (line : String) (key : Ticket)
    (budget : Nat) (full : Bool) where
  value : Json
  parsed : Json.parse line = .ok value
  canonical : value.compress = line
  shape : value.getObj?.toOption.map (·.size) = some 5
  owner : (value.getObjVal? "owner" >>= decodeOwner) = .ok (owner ss.book)
  op : value.getObjValAs? String "op" = .ok "publish"
  observe : value.getObjValAs? Bool "observe" = .ok full
  budgetField : value.getObjValAs? Nat "budget" = .ok budget
  saved : ss.saved = some key
  ticket : (value.getObjVal? "ticket" >>= decodeOwner) = .ok key.owner

/-- The CLI publication uses the actual saved key, exact derived edge
capacity and same recorded checker. The insufficient caller-capacity arm
does not consume the saved ticket or run any original suffix. -/
private theorem operate_publish {r ss line key budget full old p attempts memo action}
    (command : PublishCommand ss line key budget full) :
    NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action =
      if key.owner = owner ss.book ∧ key.withinCapacity (ss.capacityFor key) = false then
        pure (ss, ⟨.blocked, some key.rank, 0, full,
          Report.json (NU8Selection.cost key (ss.capacityFor key)), none, .publish false, none⟩)
      else do
        let result ← publishM
          (recordedValidators old p action attempts id (fun _ => none) memo (ss.book.current.generation + budget))
          ss.book key
        return NU8Selection.publishResponse ss key.rank full result
          (NU8Selection.publicationPlan old.execution ss.book key budget result) := by
  cases h : command.value.getObj? with
  | error reason =>
    have shape := command.shape
    simp [h,Except.toOption] at shape
  | ok object =>
    have count : object.size = 5 := by simpa [h,Except.toOption] using command.shape
    have owns := command.owner
    have saved := command.ticket
    unfold decodeOwner at owns saved
    simp [NU8Selection.operate,command.parsed,command.canonical,h,count,owns,command.op,
      command.observe,command.budgetField,command.saved,saved,recordedValidators,NU8Selection.refusedPublication]

/-- Public observation of the exact result the CLI hands to its reporter,
without exposing the private response record that owns its document. -/
@[no_expose] def operated (r : NU8Prefix.Replay) (ss : NU8Selection.Session) (line : String)
    (old : BranchProbe.Providers) (p : NU8Acceptance.Providers) (attempts : Report.Attempts)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (action : Option NU8Acceptance.ActionCheck) :
    IO (NU8Selection.Session × Bool) := do
  let (next,response) ← NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action
  return (next,response.publication.committed)

theorem operate_publish_covered {r ss line key budget full old p attempts memo action s} {live : World → Prop}
    (command : PublishCommand ss line key budget full)
    (room : key.withinCapacity (ss.capacityFor key) = true)
    (publish : At (publishM
      (recordedValidators old p action attempts id (fun _ => none) memo (ss.book.current.generation + budget))
      ss.book key) s (fun result t => live t ∧ result.status = .published)) :
    At (operated r ss line old p attempts memo action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) := by
  have reached : At (NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action) s
      (fun result t => live t ∧ result.2.publication.committed = true ∧ result.1.saved = none) := by
    simp only [operate_publish command,room,Bool.true_eq_false,and_false,↓reduceIte]
    apply publish.bind
    intro result t h
    exact At.pure ⟨h.1,by simp [NU8Selection.publishResponse,NU8Selection.PublicationEffect.committed,h.2],rfl⟩
  unfold operated
  apply reached.bind
  intro result t ⟨hl,committed,retired⟩
  exact At.pure ⟨hl,committed,retired⟩

/-- All eligibility and ancestry restrictions still come from the retained
book. These ceilings cover the selection's *actual* published suffix. -/
structure SupportedBook (m : Meaning) (recipes : SourcePlan) (root : Branch.Path) (paid : Parallel.SpendBatch.OwnedEntry → Prop)
    (book : Book) (tip : Tip) : Prop where
  history : RetainedBook m recipes root paid book
  nominated : nominate book = .ok tip
  live : LiveFrames book.current.session book.current.generation book.current.active
  sessionABI : book.current.session < 2 ^ 64
  generationABI : book.current.generation + (replacement book.current.active tip.path).length ≤ 2 ^ 64

theorem SupportedBook.generation {m recipes root paid book tip} (d : SupportedBook m recipes root paid book tip)
    {i : Nat} (reached : i < (replacement book.current.active tip.path).length) :
    book.current.generation + i < 2 ^ 64 := by
  have bound := d.generationABI
  omega

theorem capacity_default (session : NU8Selection.Session) (tip : Tip) (automatic : session.capacity = none) :
    (ticket session.book tip).withinCapacity (session.capacityFor (ticket session.book tip)) = true := by
  simp [NU8Selection.Session.capacityFor,automatic,Ticket.withinCapacity]

theorem capacity_supplied {session : NU8Selection.Session} {tip host room}
    (explicit : session.capacity = some room) (enough : Covers host (selectionReplay session.book tip))
    (selected : host .replayEdges ≤ room) :
    (ticket session.book tip).withinCapacity (session.capacityFor (ticket session.book tip)) = true := by
  simp only [NU8Selection.Session.capacityFor,explicit,Option.getD_some]
  exact (within_capacity_iff session.book tip _).2 (Nat.le_trans (enough .replayEdges) selected)

/-- Strengthen the actual adequate run with the selected source winner and
retained contenders, using its own reached calls and existing tie policy.
A conditional claim excludes bad batch observations only on the returned
winner and the original eligible set. This does not refund any issued ticket. -/
theorem published_source {m root paid book key} {v : Validators IO} {s : World}
    (prior : LiveBook.Sound m root paid book)
    (streamed : At (publishM v book key) s (fun result _ => result.status = .published))
    (laws : ∀ result t, publishM v book key s = .ok result t →
      ∀ call a w, LiveBook.PublishCall v book key s t call a w → call.Facts m paid) :
    At (publishM v book key) s (fun result _ => LiveBook.Sound m root paid result.book ∧
      (∀ e ∈ LiveBook.entries book result, paid e) ∧
      (¬ Parallel.SpendBatch.TranscriptBad ((LiveBook.entries book result).map Parallel.SpendBatch.OwnedEntry.observation) →
        LiveBook.Authorized m root book key result)) := by
  obtain ⟨result,t,ran,success⟩ := streamed
  obtain ⟨retained,after⟩ := LiveBook.publishIO prior ran (laws result t ran)
  exact ⟨result,t,ran,retained,after success⟩

/-- Cover includes the actual retained book and derived unwind/suffix
geometry as well as each source edge in its new parent context. A successful
return is forced by the prescribed source sequence and available local
effects, before receipt-level paid/batch claims are applied. -/
theorem publish_sufficient {m recipes root paid book tip} {v : Validators IO} {s : World} {D : Type}
    {demand host} {edgeNeed : D → Vector} {permits : Controller → Request → D → Prop}
    {follows : ∀ c x, D → Checked c x → Prop} {live : World → Prop}
    (domain : SupportedBook m recipes root paid book tip)
    (native : LiveBook.Sound m root paid book)
    (cover : Covers host (schedule [selectionStorage book, selectionReplay book tip,demand]))
    (source : ∀ base, rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Prescribed (@install) edgeNeed permits follows (fun out => Matches out.active tip.path)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) demand)
    (available : ∀ c x d s, permits c x d → live s → Covers host (edgeNeed d) → At (checkM v c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ follows c x d ok))
    (laws : ∀ result t, publishM v book (ticket book tip) s = .ok result t →
      ∀ call a w, LiveBook.PublishCall v book (ticket book tip) s t call a w → call.Facts m paid)
    (liveAt : live s) :
    At (publishM v book (ticket book tip)) s (fun result t => live t ∧ result.status = .published ∧
      Matches result.book.current.active tip.path ∧
      result.progress = (replacement book.current.active tip.path).length ∧
      LiveBook.Sound m root paid result.book ∧
      (∀ e ∈ LiveBook.entries book result, paid e) ∧
      (¬ Parallel.SpendBatch.TranscriptBad ((LiveBook.entries book result).map Parallel.SpendBatch.OwnedEntry.observation) →
        LiveBook.Authorized m root book (ticket book tip) result)) := by
  obtain ⟨base,cut⟩ := selected_rewind book tip domain.live
  have streamed := publish_complete (s := s) domain.nominated rfl cut (source base cut)
    (cover.trans (schedule_member (by simp))) available liveAt
  have certified := published_source native (streamed.weaken fun _ _ h => h.2.1) laws
  exact (At.unique streamed certified).weaken (fun _ _ ⟨work,readback⟩ =>
    ⟨work.1,work.2.1,work.2.2.1,work.2.2.2.1,readback⟩)

end Selection
end Zcash.Runtime.NU8Capacity
