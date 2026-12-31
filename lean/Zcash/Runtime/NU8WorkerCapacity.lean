module

public import Zcash.Runtime.NU8CapacityTransport
public import Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8RouteCapacity
import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Lean Zcash.Runtime.Historical

/-- The selected individual worker (including the local Sapling/Action arms)
allocates its real provider rounds and mandatory observation sink. The
subeffect contract is demand-local and receives the derived transport proof;
no successful worker return is a premise. -/
theorem individual_worker_complete {m s g raw i live p check session}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : NU8AttemptCapacity.Profile p (scope s g raw)) (effects : NU8AttemptCapacity.Effects p live)
    (individual : NU8AttemptCapacity.Individual p live) :
    ∃ trees mmr plan r rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r ∧
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows ∧
      ∀ input report selectedRows parallel host traces record atWorld, live atWorld →
      Transport.OldCoordinates plan raw.raw.size →
      Covers host (workerNeed m s g raw i (Transport.wire input report rows r) plan parallel selectedRows) →
      (Covers host (attemptSpool selectedRows) → NU8AttemptCapacity.RecordOutput live record) →
      (∀ (a : NU8AttemptCapacity.Setup) obs, a.job = effects.round →
        Services live m (a.backend p check session obs) (scope s g raw) (i.fill trees mmr)) →
      (∀ a c, Demanded (scope s g raw) (i.fill trees mmr) c →
        NU8ResourceTransport.Delivered (Transport.capacity host) plan r →
        Nonempty (NU8AttemptCapacity.Delivery live a p check session c plan r)) →
      At (NU8AttemptCapacity.selectedWorker p check session traces record (scope s g raw)) atWorld
        (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,r,canonical,source⟩ := domain.admitted valid
  obtain ⟨rows,shape⟩ := NU8ResourceTransport.projected plan.prepared source.obligations.shielded
  refine ⟨trees,mmr,plan,r,rows,canonical,source.obligations,shape,?_⟩
  intro input report selectedRows parallel host traces record atWorld liveAt coordinates cover output primitives available
  have native := domain.native_of_coordinates source.obligations.schedule coordinates shape
  have base : Covers host (need m s g raw i (Transport.wire input report rows r)) :=
    cover.trans (schedule_member (by simp))
  have spool : Covers host (attemptSpool selectedRows) :=
    cover.trans (schedule_member (by simp))
  have delivered := Transport.delivery (input := input) (report := report) shape native (wire_covered base)
  let supply : ∀ a c, Demanded (scope s g raw) (i.fill trees mmr) c →
      NU8AttemptCapacity.Delivery live a p check session c plan r :=
    fun a c hit => Classical.choice (available a c hit delivered)
  have run := NU8AttemptCapacity.individual_complete (traces := traces) noConflict noCompare profile effects individual
    source domain.faithful domain.initialS domain.initialM valid.time primitives supply (output spool) liveAt
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  exact run.weaken fun _ _ ⟨live,out,seen,post⟩ => ⟨live,out,seen,post,post.symm ▸ validSource⟩

namespace BatchSchedule

/-- Width is read from the owner that will issue the attempts. All possible
batch chunks and the individual fallback are reserved before servicing a
group; the per-group member cap, unlike tickets, is reusable. -/
def reservation (h : NU8BatchOwner.Handle) (groups : List (Parallel.SpendBatch.Group plan)) : Vector
  | .batchTickets => (groups.map h.auditAttempts).sum
  | .batchGroupMembers => groups.foldr (fun g n => max g.members.length n) 0
  | _ => 0

@[no_expose] def available (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h) (s : World) : Vector
  | .batchTickets => h.cap - (lock.state s).owner.issued.size
  | .batchGroupMembers => h.config.quota.val
  | _ => 0

private theorem member_peak {g : Parallel.SpendBatch.Group plan} {groups : List (Parallel.SpendBatch.Group plan)}
    (member : g ∈ groups) : g.members.length ≤ groups.foldr (fun row n => max row.members.length n) 0 := by
  induction groups with
  | nil => simp at member
  | cons first tail ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

/-- Funding used by the real `batch_authorized_complete` continuation, with
no assumed per-group fit. The minted-prefix credit is charged once. -/
theorem funded {plan} {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h} {s}
    {groups : List (Parallel.SpendBatch.Group plan)}
    (issued : (lock.state s).owner.issued.size ≤ h.cap)
    (room : Covers (available h lock s) (reservation h groups)) :
    NU8AttemptCapacity.Funded h lock groups s := by
  constructor
  · have tickets := room .batchTickets
    change (groups.map h.auditAttempts).sum ≤ h.cap - (lock.state s).owner.issued.size at tickets
    omega
  · intro group member
    exact (member_peak member).trans (room .batchGroupMembers)

/-- The selected collector's group output is exactly the source schedule.
The local Action path does not buy another Sapling group or reset credits. -/
theorem source_funded {p : NU8Acceptance.Providers} {check : NU8AttemptCapacity.Action}
    {bp : Parallel.Plan} {limits} {h : NU8BatchOwner.Handle}
    {lock : NU8BatchOwner.LockModel h} {s} {rows : List (NU8BatchWire.Request bp)}
    (built : (match check with
      | none => ordinaryRequests bp limits p.localSapling.isSome
      | some _ => localRequests bp limits p.localSapling.isSome) = .ok rows)
    (issued : (lock.state s).owner.issued.size ≤ h.cap)
    (room : Covers (available h lock s) (reservation h (groups bp check.isSome p.localSapling.isSome))) :
    NU8AttemptCapacity.batchGroups p check bp limits =
        .ok (groups bp check.isSome p.localSapling.isSome) ∧
      NU8AttemptCapacity.Funded h lock (groups bp check.isSome p.localSapling.isSome) s := by
  refine ⟨?_,funded issued room⟩
  cases check with
  | none =>
    have same := ordinary_groups built
    change bp.shielded.zipIdx.mapM (NU8BatchWire.request bp limits p.localSapling.isSome) = .ok rows at built
    simpa [NU8AttemptCapacity.batchGroups,built,bind,Except.bind,pure,Except.pure] using
      congrArg (Except.ok (ε := String)) same
  | some action =>
    have same := local_groups built
    change bp.shielded.zipIdx.mapM (NU8BatchWire.requestLocalAction bp limits p.localSapling.isSome) = .ok rows at built
    simpa [NU8AttemptCapacity.batchGroups,built,bind,Except.bind,pure,Except.pure] using
      congrArg (Except.ok (ε := String)) same

@[no_expose] def nativeRetention (requests : List (NU8BatchWire.Request plan)) : Vector
  | .recordBytes => NU8BatchWire.nativeReplyCapacity requests
  | .recordEntries => requests.length
  | _ => 0

/-- The actual ordered native exchange retains every reached source slot
within its reserve, rather than queueing an unmeasured aggregate response. -/
theorem native_retained {plan limits native trace s t packets host}
    {requests : List (NU8BatchWire.Request plan)}
    (ran : NU8BatchWire.collectNative limits native requests trace s = .ok (.ok packets) t)
    (room : Covers host (nativeRetention requests)) :
    packets.length = requests.length ∧ NU8MixedShieldedWire.retainedExtent packets ≤ host .recordBytes :=
  ⟨(NU8BatchWire.packets_inventory ran).1,(NU8BatchWire.packets_inventory ran).2.trans (room .recordBytes)⟩

end BatchSchedule

namespace Selection

/-- The wrapper the real selector invokes, including the mandatory attempt
spool and deadline confirmation. The callback changes neither the result nor
the selected checker; it owns only that attempt's private diagnostics. -/
theorem reached_modern {old p action attempts memo budget session q s supervisor live}
    {post : Except Failure (Ready q) → Prop}
    (room : q.input.job < budget)
    (ready : p.sapling.supervision = some supervisor)
    (refs : NU8AttemptCapacity.References live)
    (confirm : NU8AttemptCapacity.Live live supervisor.confirm)
    (run : ∀ (rows : IO.Ref (Array Json)) (extra : IO.Ref (List (String × NU8Report.Document))) t, live t →
      NU8AttemptCapacity.RecordOutput live (some (fun row => do
        extra.set row.extra
        rows.modify (·.push row.fields))) →
      At (NU8AttemptCapacity.selectedWorker p action session rows (some (fun row => do
        extra.set row.extra
        rows.modify (·.push row.fields))) q) t (fun out u => live u ∧ post out))
    (spool : ∀ row, Service live (attempts.record row) true)
    (initial : live s) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session q) s
      (fun result t => live t ∧ post result) := by
  simp only [recordedValidators,NU8Selection.observedValidators,Nat.not_le_of_lt room,↓reduceIte]
  apply (refs.alloc (#[] : Array Json) s initial).bind
  intro rows s₁ live₁
  apply (refs.alloc ([] : List (String × NU8Report.Document)) s₁ live₁).bind
  intro extra s₂ live₂
  have emit : NU8AttemptCapacity.RecordOutput live (some (fun row => do
      extra.set row.extra
      rows.modify (·.push row.fields))) := by
    intro row t ht
    exact (refs.write extra row.extra t ht).bind fun _ u hu => refs.modify rows (·.push row.fields) u hu
  apply At.bind (p := fun out t => live t ∧ post out)
  · simp only [NU8Selection.validators,Nat.not_le_of_lt room,↓reduceIte,NU8Selection.withTree,ready]
    exact (run rows extra s₂ live₂ emit).bind fun _ t ⟨hl,hr⟩ =>
      (confirm t hl).bind fun _ _ ht => At.pure ⟨ht,hr⟩
  · intro result s₃ ⟨live₃,selected⟩
    apply (refs.read rows s₃ live₃).bind
    intro seen s₄ live₄
    apply (refs.read extra s₄ live₄).bind
    intro detail s₅ live₅
    apply (spool _ s₅ live₅).bind
    intro wrote s₆ h
    obtain ⟨completed,live₆⟩ := h
    subst wrote
    exact At.pure ⟨live₆,selected⟩

/-- Source sufficiency for the actual recorded modern selector invocation.
The private diagnostics are allocated and recorded once; no reached result
or compatibility rendering is supplied as a premise. -/
theorem reached_source {m s g raw i live p action session old attempts memo budget supervisor atWorld}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (room : g < budget) (ready : p.sapling.supervision = some supervisor)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : NU8AttemptCapacity.Profile p (scope s g raw)) (effects : NU8AttemptCapacity.Effects p live)
    (individual : NU8AttemptCapacity.Individual p live)
    (confirm : NU8AttemptCapacity.Live live supervisor.confirm)
    (initial : live atWorld) :
    ∃ trees mmr plan r rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r ∧
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows ∧
      ∀ input report selectedRows parallel host,
      Transport.OldCoordinates plan raw.raw.size →
      Covers host (workerNeed m s g raw i (Transport.wire input report rows r) plan parallel selectedRows) →
      (Covers host (attemptSpool selectedRows) → ∀ row, Service live (attempts.record row) true) →
      (∀ (a : NU8AttemptCapacity.Setup) obs, a.job = effects.round →
        Services live m (a.backend p action session obs) (scope s g raw) (i.fill trees mmr)) →
      (∀ a c, Demanded (scope s g raw) (i.fill trees mmr) c →
        NU8ResourceTransport.Delivered (Transport.capacity host) plan r →
        Nonempty (NU8AttemptCapacity.Delivery live a p action session c plan r)) →
      At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
        atWorld (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,r,rows,canonical,obligations,projection,run⟩ :=
    individual_worker_complete (session := session) (check := action) domain valid noConflict noCompare
      profile effects individual
  refine ⟨trees,mmr,plan,r,rows,canonical,obligations,projection,?_⟩
  intro input report selectedRows parallel host coordinates cover spool services available
  have spoolRoom : Covers host (attemptSpool selectedRows) :=
    cover.trans (schedule_member (by simp))
  apply reached_modern room ready effects.refs confirm _ (spool spoolRoom) initial
  intro traces _ t ht emit
  exact run input report selectedRows parallel host traces _ t ht coordinates cover (fun _ => emit) services available

/-- An insufficient caller attempt budget is refused before trace allocation,
spool append, or entry into the selected checker. The enclosing retained
controller still consumes the reached generation according to its own
failure rule. -/
theorem modern_attempt_refused {old p action attempts memo budget session q} (s : World)
    (short : q.input.job ≥ budget) :
    (recordedValidators old p action attempts id (fun _ => none) memo budget).modern session q s =
      .ok (.error (.operational "attempt budget")) s := by
  simp only [recordedValidators,NU8Selection.observedValidators,short,↓reduceIte]
  rfl

end Selection
end Zcash.Runtime.NU8Capacity
