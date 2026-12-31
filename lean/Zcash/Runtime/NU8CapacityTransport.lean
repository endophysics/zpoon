module

public import Zcash.Runtime.NU8RouteCapacity
public import Zcash.Runtime.NU8ResourceTransport
public import Zcash.Runtime.NU8ParallelWireIO
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8ResourceTransport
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
  | .recordBytes => NU8ParallelWireIO.planReplyBound limits plan
  | .recordEntries => (MixedShielded.jobs plan).length
  | _ => 0

theorem parallel_retained_bound {pool limits exe plan packet rows host}
    (law : NU8ParallelWireIO.Transport limits exe packet) (s : World)
    (reached : NU8ParallelWireIO.Entered pool limits exe plan packet rows)
    (cover : Covers host (parallelRetention limits plan)) :
    (NU8ParallelResults.measure rows).output ≤ host .recordBytes :=
  (NU8ParallelWireIO.response_bound law s reached).trans (cover .recordBytes)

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

/-- All capacities of one worker invocation. Parallel speculative reply
slots and mandatory attempt rows overlap with verification records and
must not be identified with the report delivered after publication. -/
def workerNeed (m : Meaning) (s : State) (g : Nat) (raw : Branch.Input) (i : SourceHistory.Input)
    (wire : Wire) (plan : MixedShielded.Plan) (parallel : Option NU8MixedShieldedWire.Limits)
    (selectedRows : List Nat) : Vector :=
  schedule [need m s g raw i wire, attemptSpool selectedRows, parallel.elim zero (fun limits =>
    Transport.parallelRetention limits plan)]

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
      ∀ input report host,
      Transport.OldCoordinates plan raw.raw.size →
      Covers host (need m s g raw i (Transport.wire input report rows r)) →
      Services live m b (scope s g raw) (i.fill trees mmr) →
      (∀ c, Demanded (scope s g raw) (i.fill trees mmr) c →
        NU8ResourceTransport.Delivered (Transport.capacity host) plan r →
        Service live (b.collect c plan) (.ok r)) →
      At (validateM b (scope s g raw)) atWorld (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,r,canonical,source⟩ := domain.admitted valid
  obtain ⟨rows,shape⟩ := NU8ResourceTransport.projected plan.prepared source.obligations.shielded
  refine ⟨trees,mmr,plan,r,rows,canonical,source.obligations,shape,?_⟩
  intro input report host coordinates cover services available
  have native := domain.native_of_coordinates source.obligations.schedule coordinates shape
  have delivered := Transport.delivery (input := input) (report := report) shape native (wire_covered cover)
  have success := ordinary_complete services source domain.faithful domain.initialS domain.initialM
    valid.time (fun c demand => available c demand delivered) liveAt
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  exact success.weaken fun _ _ ⟨live,out,seen,post⟩ => ⟨live,out,seen,post,post.symm ▸ validSource⟩

end Zcash.Runtime.NU8Capacity
