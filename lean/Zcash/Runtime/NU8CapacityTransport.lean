module

public import Zcash.Runtime.NU8RouteCapacity
public import Zcash.Runtime.NU8ResourceTransport
public import Zcash.Runtime.NU8ParallelWireIO
public import Zcash.Runtime.NU8SelectedMixedCapacity
import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Experimental.NU8.Parallel.PlanProofs
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8ResourceTransport
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Experimental.NU8.Parallel.Plan
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
import all Zcash.Experimental.NU8.Authorization.Shielded.Exec
public import Zcash.Pools.Sapling.WireV5.Proofs
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Chain.Historical

namespace Transport
open NU8ResourceTransport
open Zcash.Validation.Historical hiding State
open Zcash.Pools.Orchard.NoteTree (Plan Call)

@[no_expose] def headerRequestBytes (request : Header.Request) : Nat :=
  NU8Framing.extent (NU8Acceptance.headerWire request)

/-- Reserve the line used by the actual header producer and the exact
child spool ceiling it installs. Local-only Equihash opens no child. -/
@[no_expose] def headerExtent (mode : NU8Acceptance.HeaderMode) (request : Header.Request) : ProviderExtent :=
  if mode = .lean then .zero else
    let bytes := headerRequestBytes request
    ProviderExtent.record bytes (bytes + 32) (bytes + 32)

theorem header_wire_covered {mode request host} (native : mode ≠ .lean)
    (room : Covers host (headerExtent mode request).vector) :
    headerRequestBytes request ≤ host .peakRequestBytes ∧
      headerRequestBytes request + 32 ≤ host .peakReplyBytes := by
  have req := room .peakRequestBytes
  have rep := room .peakReplyBytes
  simp [headerExtent, native, ProviderExtent.vector, ProviderExtent.record] at req rep
  exact ⟨req,rep⟩

theorem header_wire_positive {mode request} (native : mode ≠ .lean) :
    0 < (headerExtent mode request).vector .requestBytes := by
  simp only [headerExtent, native, ↓reduceIte, ProviderExtent.record, ProviderExtent.vector, headerRequestBytes,
    NU8Framing.extent]
  split <;> omega

/-- One sent tree request uses the actual single-element array envelope.
The receive side reserves the physical bounded reader including its LF;
a short, unsolicited or malformed answer is not a new successful round. -/
@[no_expose] def treeRecord (query : Lean.Json) : ProviderExtent :=
  let sent := ((Lean.Json.arr #[query]).compress ++ "\n").utf8ByteSize
  let receive := Historical.NoteTree.maxFrameBytes
  ProviderExtent.record sent receive (sent + receive)

def treeExtent {α ρ ε β R : Type} {d : Nat}
    (check : Nat → Call α ρ d → Except ε R) (finish : R → Except ε α)
    (charge : R → ProviderExtent) : Nat → Nat → Plan α ρ d β → ProviderExtent
  | 0, _, _ => .zero
  | _+1, _, .done _ => .zero
  | fuel+1, round, .call call resume =>
    match check round call with
    | .error _ => .zero
    | .ok request =>
      (charge request).serial (match finish request with
        | .error _ => .zero
        | .ok node => treeExtent check finish charge fuel (round+1) (resume node))

/-- If the actual pure schedule reaches a compression row and its request
guard succeeds, the row is charged before the reply or any later round. -/
theorem tree_row_covered {α ρ ε β R : Type} {d : Nat}
    {check : Nat → Call α ρ d → Except ε R} {finish : R → Except ε α} {charge : R → ProviderExtent}
    {fuel round : Nat} {program : Plan α ρ d β} {i call request}
    (reached : TreeCall (fun n c => (check n c).bind finish) fuel round program i call)
    (selected : check i call = .ok request) :
    Covers (treeExtent check finish charge fuel round program).vector (charge request).vector := by
  induction reached with
  | first =>
    simp only [treeExtent,selected]
    exact ProviderExtent.left _ _
  | @next round call node fuel resume i called step _ ih =>
    cases prior : check round call with
    | error e => simp [prior,Except.bind] at step
    | ok first =>
      have done : finish first = .ok node := by simpa [prior,Except.bind] using step
      simpa only [treeExtent,prior,done] using
        (ProviderExtent.right (charge first) (treeExtent check finish charge fuel (round+1) (resume node))).trans
          (ih selected)

@[no_expose] def saplingEncoded (request : SaplingTreeStaged.Request) :=
  Historical.SaplingTree.requestJson request

@[no_expose] def saplingRecord (request : SaplingTreeStaged.Request) : ProviderExtent :=
  match saplingEncoded request with
  | .error _ => .zero
  | .ok query => treeRecord query

@[no_expose] def actionRecord (request : NoteTreeStaged.Request) : ProviderExtent :=
  match Historical.NoteTree.requestJson request with
  | .error _ => .zero
  | .ok query => treeRecord query

theorem sapling_encoding_available {context i call request}
    (checked : SaplingTreeStaged.checkRequest context i call = .ok request) :
    (saplingEncoded request).isOk = true := by
  unfold SaplingTreeStaged.checkRequest at checked
  split at checked
  · rename_i fits
    cases checked
    obtain ⟨job,round,position⟩ := fits
    change call.role.position < 2 ^ 32 at position
    cases role : call.role <;>
      simp only [role,SaplingTreeStaged.Site.position] at position <;>
      simp [saplingEncoded,Historical.SaplingTree.requestJson,role,Nat.not_le_of_lt job,Nat.not_le_of_lt round,
        Nat.not_le_of_lt position,pure,Except.pure,Except.isOk] <;> rfl
  · cases checked

theorem action_encoding_available {context i call request}
    (checked : NoteTreeStaged.checkRequest context i call = .ok request) :
    (Historical.NoteTree.requestJson request).isOk = true := by
  unfold NoteTreeStaged.checkRequest at checked
  split at checked
  · rename_i fits
    cases checked
    obtain ⟨job,round,position⟩ := fits
    change call.role.position < 2 ^ 32 at position
    cases role : call.role <;>
      simp only [role,NoteTreeStaged.Site.position] at position <;>
      simp [Historical.NoteTree.requestJson,Historical.NoteTree.jobBound,Historical.NoteTree.wordBound,role,
        Nat.not_le_of_lt job,Nat.not_le_of_lt round,Nat.not_le_of_lt position,pure,Except.pure,Except.isOk] <;> rfl
  · cases checked

/-- Tree demand follows the source inputs, selected tree algorithm and the
actual allocated round owner. No measured number of calls is supplied. -/
@[no_expose] def treeWire (localSapling localAction : Bool) (m : Meaning)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : ShieldedState.Trees.Inputs) :
    ProviderExtent :=
  let s := if localSapling then .zero else treeExtent (SaplingTreeStaged.checkRequest sc)
    (fun r => (SaplingTreeStaged.idealExchange m.pedersen r).bind (SaplingTreeStaged.checkReply r))
    saplingRecord SaplingTreeStaged.maxRounds 0 (ShieldedState.Trees.saplingPlan inputs)
  let a := if localAction then .zero else treeExtent (NoteTreeStaged.checkRequest mc)
    (fun r => (NoteTreeStaged.idealExchange m.sinsemilla r).bind (NoteTreeStaged.checkReply r))
    actionRecord NoteTreeStaged.maxRounds 0 (ShieldedState.Trees.modernPlan inputs)
  s.serial a

theorem sapling_row_covered {localAction m sc mc inputs i call request host}
    (reached : TreeCall (saplingAnswer m sc) SaplingTreeStaged.maxRounds 0
      (ShieldedState.Trees.saplingPlan inputs) i call)
    (selected : SaplingTreeStaged.checkRequest sc i call = .ok request)
    (room : Covers host (treeWire false localAction m sc mc inputs).vector) :
    Covers host (saplingRecord request).vector := by
  let finish := fun r => (SaplingTreeStaged.idealExchange m.pedersen r).bind (SaplingTreeStaged.checkReply r)
  have same : saplingAnswer m sc = fun n c => (SaplingTreeStaged.checkRequest sc n c).bind finish := by
    funext round operation
    cases eq : SaplingTreeStaged.checkRequest sc round operation <;>
      simp only [saplingAnswer,eq,Except.bind,finish]
  rw [same] at reached
  have subtree := tree_row_covered (check := SaplingTreeStaged.checkRequest sc) (finish := finish)
    (charge := saplingRecord) reached selected
  simp only [treeWire,Bool.false_eq_true,↓reduceIte] at room
  exact room.trans ((ProviderExtent.left _ _).trans subtree)

theorem action_row_covered {localSapling m sc mc inputs i call request host}
    (reached : TreeCall (actionAnswer m mc) NoteTreeStaged.maxRounds 0
      (ShieldedState.Trees.modernPlan inputs) i call)
    (selected : NoteTreeStaged.checkRequest mc i call = .ok request)
    (room : Covers host (treeWire localSapling false m sc mc inputs).vector) :
    Covers host (actionRecord request).vector := by
  let finish := fun r => (NoteTreeStaged.idealExchange m.sinsemilla r).bind (NoteTreeStaged.checkReply r)
  have same : actionAnswer m mc = fun n c => (NoteTreeStaged.checkRequest mc n c).bind finish := by
    funext round operation
    cases eq : NoteTreeStaged.checkRequest mc round operation <;>
      simp only [actionAnswer,eq,Except.bind,finish]
  rw [same] at reached
  have subtree := tree_row_covered (check := NoteTreeStaged.checkRequest mc) (finish := finish)
    (charge := actionRecord) reached selected
  simp only [treeWire,Bool.false_eq_true,↓reduceIte] at room
  exact room.trans ((ProviderExtent.right _ _).trans subtree)

/-- The selected mixed demand is a sequence of typed source jobs, not
whatever number of bytes the child wrote. Transparent retention uses the
three ordered source VM transcripts, including repeated scripts and events. -/
def wire (input report : Resources.RouteCapacity.Extent) (rows : List (Nat × Lean.Json))
    (r : Answers) : Wire :=
  let p := providerNeed rows
  let l := legacy r.scripts
  let pqRows := pq r.scripts
  let oldRows := old r.old
  ⟨input, ⟨p.requests,p.requestPeak,rows.length⟩, ⟨p.replies,p.replyPeak,rows.length⟩,
    ⟨recordNeed l + recordNeed pqRows + recordNeed oldRows,
      0,l.length + pqRows.length + oldRows.length⟩, report⟩

def capacity (host : Vector) : Capacity :=
  let mixed : NU8MixedShieldedWire.Limits := {
    requestBytes := host .requestBytes
    outputBytes := host .replyBytes }
  ⟨mixed,host .recordBytes,host .recordBytes,host .recordBytes⟩

theorem delivery {rows plan r input report host}
    (shape : (MixedShielded.jobs plan).mapM (project plan.prepared) = .ok rows)
    (native : NativeDomain rows) (cover : Covers host (wire input report rows r).vector) :
    Delivered (capacity host) plan r := by
  apply deliver ((derived shape native).mono ?_)
  have room : recordNeed (legacy r.scripts) + recordNeed (pq r.scripts) + recordNeed (old r.old) ≤
      host .recordBytes := cover .recordBytes
  refine ⟨Nat.le_refl _, cover .requestBytes, cover .replyBytes,?_,?_,?_⟩ <;>
    simp only [derivedCapacity,capacity] <;> omega

/-- Larger host resources preserve the proven local deliveries for the same
source jobs. The canonical data, answer order and quota remain unchanged. -/
theorem delivery_mono {rows plan r input report host larger}
    (shape : (MixedShielded.jobs plan).mapM (project plan.prepared) = .ok rows)
    (native : NativeDomain rows) (cover : Covers host (wire input report rows r).vector)
    (more : Covers larger host) : Delivered (capacity larger) plan r :=
  delivery shape native (more.trans cover)

/-- Additional retained packets of the actual parallel exchange. The
cumulative reserve includes replies joined speculatively during retirement,
even if the ordered decoder never enters their authorization slots. -/
def parallelRetention (limits : NU8MixedShieldedWire.Limits) (plan : MixedShielded.Plan) : Vector
  | .recordBytes => 2 * NU8ParallelWireIO.planReplyBound limits plan
  | .recordEntries => 2 * (MixedShielded.jobs plan).length
  | _ => 0

theorem parallel_retained_bound {pool limits exe plan packet rows host}
    (reached : NU8ParallelWireIO.Entered pool limits exe plan packet rows)
    (cover : Covers host (parallelRetention limits plan)) :
    (NU8ParallelResults.measure rows).output ≤ host .recordBytes := by
  have observed := NU8ParallelWireIO.response_bound reached
  have reserved := cover .recordBytes
  change 2 * NU8ParallelWireIO.planReplyBound limits plan ≤ host .recordBytes at reserved
  omega

/-- A 32-byte physical minimum per counted item inside the original
two-megabyte block is already stronger than the native adapter's ABI limit.
This consumes a bound for the actual projected rows, not their announced
item counters. -/
theorem native_abi_from_extent {rows : List (Nat × Lean.Json)} {original : Nat}
    (block : original ≤ 2000000) (physical : ∀ row ∈ rows, row.1 * 32 ≤ original) :
    NativeDomain rows := by
  intro row member
  have item := physical row member
  change row.1 < 65536
  omega

open AuthorizationProgress.ShieldedPreparation
open Authorization.Shielded

private def bundleItems : Bundle → Nat
  | .sapling b => max b.spends.length b.outputs.length
  | .protocol b => b.actions.length

private theorem fill_small {t : Required} (counts : t.Counts) (segment) (binding) :
    bundleItems (fill t segment binding) < 65536 := by
  cases t with
  | sapling x =>
    simp only [Required.Counts] at counts
    simp only [fill,bundleItems,List.length_map,List.length_zip]
    exact max_lt
      (Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.lt_of_le_of_lt (min_le_left _ _) counts.1))
      (Nat.lt_of_le_of_lt (min_le_left _ _) counts.2)
  | protocol pool x =>
    simp only [Required.Counts] at counts
    simp only [fill,bundleItems,List.length_map,List.length_zip]
    exact Nat.lt_of_le_of_lt (min_le_left _ _) counts

private theorem allocation_small {ts ds bs} (allocation : Allocation ts ds bs)
    (counts : ∀ t ∈ ts, t.Counts) :
    ∀ b ∈ bs, bundleItems b < 65536 := by
  induction allocation with
  | nil => simp
  | @cons t ts segment binding rest bs _ _ ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | tail
    · exact fill_small (counts t (by simp)) segment binding
    · exact ih (fun x mem => counts x (by simp [mem])) b tail

private def rowJobs : MixedShielded.Row → List MixedShielded.Job
  | .old r => r.pools.map (MixedShielded.Job.old r)
  | .modern js => js.map MixedShielded.Job.modern

private theorem planned_small {cut ordinal txs resolved signed rows}
    (planned : PlannedRows cut ordinal txs resolved signed rows) {j : Authorization.Shielded.Job}
    (member : MixedShielded.Job.modern j ∈ rows.flatMap rowJobs) :
    bundleItems j.bundle < 65536 := by
  induction planned with
  | nil => simp at member
  | cons front _ ih =>
    simp only [List.flatMap_cons, List.mem_append] at member
    rcases member with head | tail
    · cases front with
      | old5 | old6 =>
        simp only [rowJobs,List.mem_map] at head
        obtain ⟨_,_,impossible⟩ := head
        cases impossible
      | modern _ _ _ _ _ _ _ _ _ _ _ _ _ _ counts _ allocation =>
        simp only [rowJobs,List.mem_map] at head
        obtain ⟨_,⟨b,hb,rfl⟩,equal⟩ := head
        cases equal
        exact allocation_small allocation counts b hb
    · exact ih tail

/-- Only old-format jobs require the original source-coordinate byte
witness; their schema counts come directly from the parsed original vectors.
Modern jobs use the existing checked V7 owner count predicate. -/
def OldCoordinates (plan : MixedShielded.Plan) (original : Nat) : Prop :=
  ∀ r pool, MixedShielded.Job.old r pool ∈ MixedShielded.jobs plan →
    ∀ schema, NU8MixedShieldedWire.schema plan.prepared (.old r pool) = .ok schema →
      schema.items * 32 ≤ original

theorem OldCoordinates.of_modern {plan : MixedShielded.Plan} {original : Nat}
    (modern : ∀ r pool, MixedShielded.Job.old r pool ∉ MixedShielded.jobs plan) :
    OldCoordinates plan original :=
  fun r pool member => False.elim (modern r pool member)

open Zcash.Validation.Historical
open Zcash.Pools

/-- The selected original pool has a bounded counted-wire window.
The geometry is stated before adapting or encoding the request. -/
inductive OldWireWindow (r : MixedShielded.OldRow) (original : Nat) :
    MixedShielded.OldPool → Prop where
  | sapling {start next} :
      Sapling.WireV5.ViewWireSpec start (SaplingAuthorization.componentOf r.view) next →
      start.remaining ≤ original → OldWireWindow r original .sapling
  | orchard {start next component} :
      r.view.region .orchard = some component →
      Orchard.WireV5.ViewWireSpec start component next →
      start.remaining ≤ original → OldWireWindow r original .orchard
  | ironwood {start next component} :
      r.view.region .ironwood = some component →
      Orchard.WireV5.ViewWireSpec start component next →
      start.remaining ≤ original → OldWireWindow r original .ironwood

private theorem counted_bytes {n room width : Nat} (widthBytes : 32 ≤ width)
    (fit : n ≤ room / width) : n * 32 ≤ room := by
  apply Nat.le_trans (Nat.mul_le_mul_left n widthBytes)
  exact (Nat.le_div_iff_mul_le (by omega)).mp fit

theorem OldWireWindow.schema_extent {r original pool p shape}
    (window : OldWireWindow r original pool)
    (projected : NU8MixedShieldedWire.schema p (.old r pool) = .ok shape) :
    shape.items * 32 ≤ original := by
  cases window with
  | sapling wire extent =>
    let v := SaplingAuthorization.componentOf r.view
    have ⟨spends,outputs⟩ := wire.counts_fit
    cases bal : v.balance with
    | none => simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.sapling,← show v =
        SaplingAuthorization.componentOf r.view from rfl,bal] at projected
    | some balance =>
      cases sig : v.bindingSig with
      | none => simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.sapling,← show v =
          SaplingAuthorization.componentOf r.view from rfl,bal,sig] at projected
      | some binding =>
        simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.sapling,← show v =
          SaplingAuthorization.componentOf r.view from rfl,bal,sig,bind,Except.bind,pure,Except.pure] at projected
        split at projected
        all_goals first
          | change Except.error _ = Except.ok shape at projected; cases projected
          | simp only [Except.ok.injEq] at projected
        subst shape
        have sp := (counted_bytes (by decide : 32 ≤ Sapling.WireV5.Spend.wireBytes) spends).trans extent
        have out := (counted_bytes (by decide : 32 ≤ Sapling.WireV5.Output.wireBytes) outputs).trans extent
        change max v.spends.length v.outputs.length * 32 ≤ original
        by_cases more : v.spends.length ≤ v.outputs.length
        · rwa [max_eq_right more]
        · rwa [max_eq_left (by omega)]
  | orchard region wire extent =>
    have fit := (counted_bytes (by decide : 32 ≤ Orchard.WireV5.Action.wireBytes) wire.counts_fit.1).trans extent
    rename_i _ _ component
    cases tail : component.tail with
    | none => simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.action,region,tail] at projected
    | some value =>
      simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.action,region,tail,bind,Except.bind,pure,Except.pure] at projected
      split at projected
      all_goals first
        | change Except.error _ = Except.ok shape at projected; cases projected
        | simp only [Except.ok.injEq] at projected
      subst shape
      exact fit
  | ironwood region wire extent =>
    have fit := (counted_bytes (by decide : 32 ≤ Orchard.WireV5.Action.wireBytes) wire.counts_fit.1).trans extent
    rename_i _ _ component
    cases tail : component.tail with
    | none => simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.action,region,tail] at projected
    | some value =>
      simp [NU8MixedShieldedWire.schema,NU8MixedShieldedWire.action,region,tail,bind,Except.bind,pure,Except.pure] at projected
      split at projected
      all_goals first
        | change Except.error _ = Except.ok shape at projected; cases projected
        | simp only [Except.ok.injEq] at projected
      subst shape
      exact fit

theorem OldCoordinates.of_windows {plan : MixedShielded.Plan} {original : Nat}
    (windows : ∀ r pool, MixedShielded.Job.old r pool ∈ MixedShielded.jobs plan →
      OldWireWindow r original pool) :
    OldCoordinates plan original :=
  fun r pool member _ shape => (windows r pool member).schema_extent shape

private theorem mapM_preserves {xs : List α} {ys : List β} {f : α → Except String β} {P : β → Prop}
    (shape : xs.mapM f = .ok ys) (point : ∀ x ∈ xs, ∀ y, f x = .ok y → P y) :
    ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at shape
    subst ys
    simp
  | cons x xs ih =>
    cases head : f x with
    | error e => simp [List.mapM_cons,head,bind,Except.bind] at shape
    | ok y =>
      cases tail : xs.mapM f with
      | error e => simp [List.mapM_cons,head,tail,bind,Except.bind] at shape
      | ok rest =>
        simp [List.mapM_cons,head,tail,bind,Except.bind,pure,Except.pure] at shape
        subst ys
        intro z member
        rcases List.mem_cons.mp member with rfl | h
        · exact point x (by simp) z head
        · exact ih tail (fun a ha => point a (by simp [ha])) z h

/-- The selected native route needs no ABI premise on the V7 projections.
For old-format projections the independent premise is a physical bound on
the actual source coordinates, not a smaller configured adapter limit. -/
theorem native_of_coordinates {view plan rows original}
    (planned : Planned view plan) (bytes : original ≤ 2000000)
    (coordinates : OldCoordinates plan original)
    (shape : (MixedShielded.jobs plan).mapM (project plan.prepared) = .ok rows) :
    NativeDomain rows := by
  refine mapM_preserves (P := fun row => row.1 < NU8MixedShieldedWire.productionLimits.itemBound) shape ?_
  intro j hit row projected
  change row.1 < 65536
  cases j with
  | modern j =>
    have small := planned_small planned.rows (show MixedShielded.Job.modern j ∈
      plan.rows.flatMap rowJobs from hit)
    have same : bundleItems j.bundle = row.1 := by
      cases h : j.bundle <;>
        simp [project,NU8MixedShieldedWire.schema,bind,Except.bind,pure,Except.pure,h,bundleItems] at projected ⊢ <;>
        exact congrArg Prod.fst projected
    exact same ▸ small
  | old r pool =>
    cases schemaAt : NU8MixedShieldedWire.schema plan.prepared (.old r pool) with
    | error e => simp [project,schemaAt,bind,Except.bind] at projected
    | ok schema =>
      have bound := coordinates r pool hit schema schemaAt
      simp [project,schemaAt,bind,Except.bind,pure,Except.pure] at projected
      have items := congrArg Prod.fst projected
      change schema.items = row.1 at items
      omega

theorem mixedItems_of_projection {plan : MixedShielded.Plan} {rows : List (Nat × Lean.Json)}
    {limits : NU8MixedShieldedWire.Limits}
    (shape : (MixedShielded.jobs plan).mapM (project plan.prepared) = .ok rows)
    (native : NativeDomain rows)
    (configured : ∀ row ∈ rows, row.1 < limits.itemBound) :
    MixedItems plan (MixedShielded.jobs plan)
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound) := by
  suffices all : ∀ (jobs : List MixedShielded.Job) rendered,
      jobs.mapM (project plan.prepared) = .ok rendered →
      NativeDomain rendered → (∀ row ∈ rendered, row.1 < limits.itemBound) →
      MixedItems plan jobs (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound) from
    all _ _ shape native configured
  intro jobs
  induction jobs with
  | nil => simp [MixedItems]
  | cons j js ih =>
    intro rows mapped abi quota job member
    cases checked : NU8MixedShieldedWire.schema plan.prepared j with
    | error e => simp [List.mapM_cons,project,checked,bind,Except.bind] at mapped
    | ok row =>
      cases rest : js.mapM (project plan.prepared) with
      | error e => simp [List.mapM_cons,project,checked,rest,bind,Except.bind,pure,Except.pure] at mapped
      | ok tail =>
        simp [List.mapM_cons,project,checked,rest,bind,Except.bind,pure,Except.pure] at mapped
        subst rows
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨row,checked,lt_min (abi _ List.mem_cons_self) (quota _ List.mem_cons_self)⟩
        · exact ih _ rest (fun p hit => abi p (List.mem_cons_of_mem _ hit))
            (fun p hit => quota p (List.mem_cons_of_mem _ hit)) job later

theorem mixedItems_of_abi {plan : MixedShielded.Plan} {rows : List (Nat × Lean.Json)}
    {limits : NU8MixedShieldedWire.Limits}
    (shape : (MixedShielded.jobs plan).mapM (project plan.prepared) = .ok rows)
    (native : NativeDomain rows)
    (configured : NU8MixedShieldedWire.productionLimits.itemBound ≤ limits.itemBound) :
    MixedItems plan (MixedShielded.jobs plan)
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound) :=
  mixedItems_of_projection shape native (fun r member => (native r member).trans_le configured)

/-- Recover original positions and spent vectors from the exact selected
parallel plan, without asking any native provider to parse an owner. -/
theorem mixedOwners_of_coverage {sha q} {p : Parallel.Plan} (coverage : p.Coverage sha q) :
    MixedOwners p.mixed := by
  intro job seen
  obtain ⟨pos,lt,atPos⟩ := List.mem_iff_getElem.mp (show job ∈ p.shielded from seen)
  have hit : p.shielded[pos]? = some job := List.getElem?_eq_some_iff.mpr ⟨lt,atPos⟩
  let task : Parallel.Task .shielded := ⟨p.owner,pos,job⟩
  obtain ⟨tx,original,_⟩ := coverage.shielded_source (Parallel.Plan.slot_lookup rfl hit)
  obtain ⟨_,resolved,_,_,_,spent,_,_,_,_,_,_,_,_⟩ := coverage.original_at original
  have ordinal : task.occurrence = (NU8RedJubjub.transaction job).1 := by
    cases job <;> simp [task,Parallel.Task.occurrence,NU8RedJubjub.transaction]
  exact ⟨tx,resolved,by simpa only [coverage.mixedPrepared,← ordinal] using original,
    by simpa only [coverage.mixedPrepared,← ordinal] using spent⟩

/-- On the all-native batch route the checked packet list is live before
the first owner issuance. Price its actual compact representation in
addition to the source-associated typed results. -/
theorem nativeBatch_retention {p : Parallel.Plan} {reqs : List (NU8BatchWire.Request p)}
    {limits native trace initial final packets rows host}
    (admission : MixedAdmission limits (batchMixedExtent p false false rows) (reqs.map (·.emit)))
    (opened : NU8BatchWire.collectNative limits native reqs trace initial = .ok (.ok packets) final)
    (room : Covers host (batchMixedExtent p false false rows).vector) :
    packets.length = reqs.length ∧ (rows.map batchRecordBytes).sum +
      (packets.map fun q => q.compress.utf8ByteSize + 1).sum ≤ host .recordBytes := by
  obtain ⟨count,actual⟩ := NU8BatchWire.packets_inventory opened
  have required := canonicalReply_need reqs NU8BatchWire.Request.emit admission.replies
  have same : (fun r : NU8BatchWire.Request p =>
      (MixedSlot.packet r.emit).elim (Except.error "provider") Except.ok) = NU8BatchWire.Request.native := by
    funext r
    change r.packet.elim (Except.error "provider") Except.ok = _
    cases h : r.packet <;> simp [NU8BatchWire.Request.native,h]
  rw [same,← NU8BatchWire.nativeReplyCapacity] at required
  have sum := Nat.add_le_add_left (actual.trans required) (rows.map batchRecordBytes).sum
  rw [← batch_bulk_reserved] at sum
  exact ⟨count,sum.trans (room .recordBytes)⟩

theorem mixedOwners_of_source {m q x plan build r} (source : Admitted m q x plan build r)
    (session : Nat) (realization : Parallel.Realization) (limits : Parallel.Limits) :
    MixedOwners plan := by
  obtain ⟨candidate,prepared,_,demand⟩ := source.toPreparedSource.complete
  have scheduled := planned_complete source.obligations.schedule
  rw [← demand.prepared] at scheduled
  exact mixedOwners_of_coverage
    (Parallel.Plan.coverage_of_prepared (Economics.prepare_sound prepared) scheduled session realization limits)

end Transport

theorem SupportedSource.native_of_coordinates {m s g raw i view plan rows}
    (domain : SupportedSource m s g raw i)
    (planned : AuthorizationProgress.ShieldedPreparation.Planned view plan)
    (coordinates : Transport.OldCoordinates plan raw.raw.size)
    (shape : (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows) :
    NU8ResourceTransport.NativeDomain rows := by
  apply Transport.native_of_coordinates planned _ coordinates shape
  have bytes := domain.original.frame.policy.bytes
  change raw.raw.size - 0 ≤ 2000000 at bytes
  simpa only [Nat.sub_zero] using bytes

/-- Interior validation has no command decoder or public report stage. The
endpoint charges those two schedules separately, against its real input
and immutable selected output. -/
def Transport.edgeWire (rows : List (Nat × Lean.Json)) (r : Answers) : Wire :=
  Transport.wire ⟨0,0,0⟩ ⟨0,0,0⟩ rows r

@[no_expose] def Transport.sourceTreeExtent (p : NU8Acceptance.Providers) (m : Meaning)
    (q : Scope) (plan : MixedShielded.Plan) (job : Nat) : ProviderExtent :=
  match effects q.before plan.prepared with
  | .error _ => .zero
  | .ok e =>
    let block := plan.prepared.block
    treeWire p.localPedersen p.localSinsemilla m
      ⟨job,block.headerId,q.before.tip,block.fingerprint⟩
      ⟨job,block.headerId,q.before.tip,block.fingerprint⟩ e.inputs

/-- Source-complete IO validator with independently derived mixed transport
and mandatory record capacities. Provider availability is demand-local and
conditional on the local delivery theorem, including the native ABI domain;
it is not a successful worker or an assumed-fit predicate. -/
theorem streamed_complete {m s g raw i b live atWorld}
    (domain : SupportedSource m s g raw i) (valid : SourceAllowed m s g raw i b.build)
    (liveAt : live atWorld) :
    ∃ trees mmr plan r rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) plan b.build r ∧
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows ∧
      ∀ host,
      Transport.OldCoordinates plan raw.raw.size →
      Covers host (need m s g raw i (Transport.edgeWire rows r)) →
      Services live m b (scope s g raw) (i.fill trees mmr) →
      OrdinaryTrees live m b (scope s g raw) (i.fill trees mmr) atWorld →
      (∀ c, Demanded (scope s g raw) (i.fill trees mmr) c →
        NU8ResourceTransport.Delivered (Transport.capacity host) plan r →
        Service live (b.collect c plan) (.ok r)) →
      At (validateM b (scope s g raw)) atWorld (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,r,canonical,source⟩ := domain.admitted valid
  obtain ⟨rows,shape⟩ := NU8ResourceTransport.projected plan.prepared source.obligations.shielded
  refine ⟨trees,mmr,plan,r,rows,canonical,source.obligations,shape,?_⟩
  intro host coordinates cover services treeCalls available
  have native := domain.native_of_coordinates source.obligations.schedule coordinates shape
  have delivered := Transport.delivery (input := ⟨0,0,0⟩) (report := ⟨0,0,0⟩) shape native (wire_covered cover)
  have success := ordinary_complete services source domain.faithful domain.initialS domain.initialM
    valid.time treeCalls (fun c demand u hu _ => available c demand delivered u hu) liveAt
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  exact success.weaken fun _ _ ⟨live,out,seen,post⟩ => ⟨live,out,seen,post,post.symm ▸ validSource⟩

end Zcash.Runtime.NU8Capacity
