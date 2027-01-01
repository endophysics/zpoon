module

public import Zcash.Runtime.NU8CapacityTransport
public import Zcash.Runtime.NU8PublicationWork
public import Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8SourceExchangeExtent
public import Zcash.Runtime.NU8ReportRefinementSelected
public import Zcash.Runtime.NU8ReportRefinementSpool
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8RouteCapacity
import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
import all Zcash.Runtime.Historical.NoteTree

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Lean Zcash.Runtime.Historical

/-- Full local modern execution does not serialize the old primitive
request/response envelopes. Logical transcripts and spool rows still count. -/
def wholeLocal (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action) : Bool :=
  (NU8Acceptance.externalOperations p check).isEmpty

def workerWire (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action)
    (rows : List (Nat × Json)) (r : Answers) : Wire :=
  Transport.edgeWire (if wholeLocal p check then [] else rows) r

def workerExchangeExtent (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action)
    (session : Nat) (plan : MixedShielded.Plan) (r : Answers) : ProviderExtent :=
  if wholeLocal p check then .zero
  else sourceExchangeExtent session plan.prepared r (Economics.recoveryJob plan.prepared)

/-- The selected native rows include the original owner payload where the
mode sends it. Local-only slots still consume typed record storage. -/
def selectedRows (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action)
    (session : Nat) (plan : MixedShielded.Plan) (r : Answers) :=
  Transport.selectedMixedExtent (Transport.mixedMode p check.isSome) session plan r.shielded

/-- The canonical projection and actual selected producer are alternative
wire encodings, not two dispatches. Their records, however, coexist: the
Script/PQ transcripts and each selected typed shielded answer are retained. -/
def producerNeed (base selected : Vector) : Vector := fun axis =>
  match axis with
  | .recordBytes | .recordEntries => base axis + selected axis
  | _ => max (base axis) (selected axis)

theorem producer_reserve (base selected : Vector) : Covers (producerNeed base selected) base ∧
    Covers (producerNeed base selected) selected := by
  constructor <;> intro axis <;> cases axis <;> simp [producerNeed]

/-- The joined wave spool is shared between native and local modes. -/
def waveNeed (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action) (session : Nat)
    (plan : MixedShielded.Plan) (r : Answers) : Vector := fun axis =>
  max (Transport.parallelRetention NU8MixedShieldedWire.productionLimits plan axis)
      (Transport.selectedParallelRetention (selectedRows p check session plan r) axis)

/-- Capacity of the actual selected validation body. It contains the native
header and tree routes, typed verification records, Script/PQ/recovery
traffic and the parallel packet reserve if selected by this worker. Input,
attempt spool and report are independently charged at their endpoint. -/
@[no_expose] def workerNeed (m : Meaning) (s : State) (g : Nat) (raw : Zcash.Chain.Historical.Branch.Input)
    (i : SourceHistory.Input) (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action) (session job : Nat)
    (plan : MixedShielded.Plan) (r : Answers) (rows : List (Nat × Json)) : Vector :=
  let q := scope s g raw
  schedule [producerNeed (need m s g raw i (workerWire p check rows r)) (selectedRows p check session plan r).vector,
    (Transport.headerExtent p.headerMode (Header.request q i.block)).vector,
    (workerExchangeExtent p check session plan r).vector,
    (Transport.sourceTreeExtent p m q plan job).vector,
    p.workers.elim zero (fun _ => waveNeed p check session plan r)]

structure CoveredWorker (host : Vector) (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action) (m : Meaning)
    (q : Scope) (block : Block.Result) (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) : Prop where
  workspace : Workspace.Room host plan.prepared
  selected : Covers host (selectedRows p check session plan r).vector
  mixed : wholeLocal p check = false → NU8ResourceTransport.Delivered (Transport.capacity host) plan r
  header : Covers host (Transport.headerExtent p.headerMode (Header.request q block)).vector
  trees : Covers host (Transport.sourceTreeExtent p m q plan job).vector
  exchanges : wholeLocal p check = false →
    ∀ x ∈ sourceExchanges session plan.prepared r (Economics.recoveryJob plan.prepared),
    x.line.utf8ByteSize ≤ host .peakRequestBytes ∧ x.replyBytes ≤ host .peakReplyBytes ∧
      x.line.utf8ByteSize + x.replyBytes ≤ host .recordBytes
  parallel : ∀ workers, p.workers = some workers →
    Covers host (Transport.parallelRetention NU8MixedShieldedWire.productionLimits plan) ∧
      Covers host (Transport.selectedParallelRetention (selectedRows p check session plan r))

theorem worker_covered {m s g raw i p check session job plan r rows host}
    (domain : SupportedSource m s g raw i) (prepared : plan.prepared = (i.retained s).view (scope s g raw))
    (shape : wholeLocal p check = false →
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows)
    (native : wholeLocal p check = false → NU8ResourceTransport.NativeDomain rows)
    (cover : Covers host (workerNeed m s g raw i p check session job plan r rows)) :
    CoveredWorker host p check m (scope s g raw) i.block session job plan r := by
  have producer : Covers host (producerNeed (need m s g raw i (workerWire p check rows r))
      (selectedRows p check session plan r).vector) := cover.trans (schedule_member (by simp))
  have base := producer.trans (producer_reserve _ _).1
  have traffic : Covers host (workerExchangeExtent p check session plan r).vector :=
    cover.trans (schedule_member (by simp))
  refine ⟨workspace_covered domain base prepared,producer.trans (producer_reserve _ _).2, ?_,
    cover.trans (schedule_member (by simp)),cover.trans (schedule_member (by simp)),?_,?_⟩
  · intro compatibility
    have wire := wire_covered base
    simp only [workerWire, compatibility, Bool.false_eq_true, ↓reduceIte] at wire
    exact Transport.delivery (input := ⟨0,0,0⟩) (report := ⟨0,0,0⟩) (shape compatibility) (native compatibility) wire
  · intro compatibility x member
    simp only [workerExchangeExtent, compatibility, Bool.false_eq_true, ↓reduceIte] at traffic
    have reached := sourceExchange_covered member
    exact ⟨reached.1.trans (traffic .peakRequestBytes),reached.2.1.trans (traffic .peakReplyBytes),
      reached.2.2.trans ((Extent.peak_le_total _).trans (traffic .recordBytes))⟩
  · intro workers selected
    have reserve : Covers host (p.workers.elim zero
        (fun _ => waveNeed p check session plan r)) :=
      cover.trans (schedule_member (by simp))
    rw [selected] at reserve
    change Covers host (waveNeed p check session plan r) at reserve
    exact ⟨fun axis => (Nat.le_max_left ..).trans (reserve axis),
      fun axis => (Nat.le_max_right ..).trans (reserve axis)⟩

/-- Empty shielded inventories do not erase a reached native Equihash
request from the modeled wire demand. -/
theorem native_worker_positive {m s g raw i check session job plan r rows} {p : NU8Acceptance.Providers}
    (mode : p.headerMode ≠ .lean) :
    0 < workerNeed m s g raw i p check session job plan r rows .requestBytes := by
  apply Nat.lt_of_lt_of_le (Transport.header_wire_positive (request := Header.request (scope s g raw) i.block) mode)
  exact schedule_member (by simp) .requestBytes

abbrev WorkerPrimitives (live : World → Prop) (p : NU8Acceptance.Providers)
    (check : NU8AttemptCapacity.Action) (m : Meaning) (q : Scope) (x : Prescription)
    (session job : Nat) (start : World) :=
  ∀ entry, NU8AttemptCapacity.Individual.Entered p start entry →
    ∀ (a : NU8AttemptCapacity.Setup) u, NU8AttemptCapacity.SetupReach p live q entry job a u →
    ∀ observations t, NU8AttemptCapacity.ObservationAt p check u observations t →
    Services live m (a.backend p check session observations) q x ∧
      NU8AttemptCapacity.OrdinarySelectedTrees live m p a (a.backend p check session observations) q x t

abbrev WorkerCollectors (live : World → Prop) (p : NU8Acceptance.Providers)
    (check : NU8AttemptCapacity.Action) (q : Scope) (x : Prescription)
    (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) (start : World) :=
  ∀ entry, NU8AttemptCapacity.Individual.Entered p start entry →
    ∀ (a : NU8AttemptCapacity.Setup) u, NU8AttemptCapacity.SetupReach p live q entry job a u →
    ∀ observations t, NU8AttemptCapacity.ObservationAt p check u observations t →
    ∀ c, Demanded q x c → ∀ v, CollectReached (a.backend p check session observations) q t c x.header v →
    Nonempty (NU8AttemptCapacity.Delivery live a p check session c plan r v)

abbrev WorkerRounds (p : NU8Acceptance.Providers) (live : World → Prop) (s : World) (job : Nat) :=
  ∀ t, NU8AttemptCapacity.Individual.Entered p s t → NU8AttemptCapacity.RoundSetup p live t job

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

open ReportRefinement

/-- The real selector starts the checker only at the return of its two
privately allocated recording cells. The caller cannot choose a future
world in which the current attempt's ownership has already changed. -/
structure ModernCells (initial : World) (rows : IO.Ref (Array Json))
    (extra : IO.Ref (List (String × Report.Document))) (reached : World) : Prop where
  allocated : ∃ u : World,
    (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) initial = .ok rows u ∧
    (IO.mkRef ([] : List (String × Report.Document)) : IO (IO.Ref (List (String × Report.Document))))
      u = .ok extra reached

structure ModernStart (initial reached : World) : Prop where
  allocated : ∃ rows extra, ModernCells initial rows extra reached

def modernRecorder (rows : IO.Ref (Array Json)) (extra : IO.Ref (List (String × Report.Document))) :
    NU8AttemptCapacity.Recorder := fun row => do
  extra.set row.extra
  rows.modify (·.push row.fields)

/-- Read the actual supervision state once after this successful recorded
edge. A later broken flag or an earlier, unentered world is not covered. -/
def ModernConfirmation (live : World → Prop) (p : NU8Acceptance.Providers) (action : NU8AttemptCapacity.Action)
    (session : Nat) (q : Scope) (initial : World) (supervisor : NoteTree.Supervision) : Prop :=
  ∀ rows extra entered, ModernCells initial rows extra entered →
    ∀ result after, NU8AttemptCapacity.selectedWorker p action session rows (some (modernRecorder rows extra))
      q entered = .ok (.ok result) after → live after →
    ∃ readAt, (supervisor.broken.get : IO Bool) after = .ok false readAt ∧ live readAt

theorem confirm_healthy {supervisor : NoteTree.Supervision} {s t : World}
    (read : (supervisor.broken.get : IO Bool) s = .ok false t) :
    supervisor.confirm s = .ok () t := by
  unfold NoteTree.Supervision.confirm
  exact bind_run read (by rfl)

theorem confirm_broken {supervisor : NoteTree.Supervision} {s t : World}
    (read : (supervisor.broken.get : IO Bool) s = .ok true t) :
    supervisor.confirm s = .error (IO.userError "unconfirmed tree provider retirement") t := by
  unfold NoteTree.Supervision.confirm
  exact bind_run read (by rfl)

abbrev ModernRun (p : NU8Acceptance.Providers) (live : World → Prop) (s : World) (job : Nat) :=
  ∀ t, ModernStart s t → live t →
    NU8AttemptCapacity.Individual p live t ∧ Nonempty (WorkerRounds p live t job)

/-- Reserve the mandatory summary actually selected for this row and the
whole remaining optional quota. The summary is produced without writing
an output file. The acknowledged prefix and separator belong to the spool. -/
def spoolRowNeed (cut : AttemptCut) (mandatory : Nat) : Vector
  | .attemptSpoolBytes => cut.acknowledgedBytes + attemptAppendReserve cut mandatory
  | .attemptSpoolEntries => 1
  | _ => 0

/-- The disk obligation belongs to one exact reached row at its own
append boundary, not to all conceivable rows after any live world. -/
structure ModernSpool {α : Type} (live : World → Prop) (attempts : Report.Attempts)
    (prepare : IO (α × Report.AttemptRecord)) (initial : World) (host : Vector) : Prop where
  reserve : ∀ result row u, prepare initial = .ok (result,row) u → live u →
    ∃ cut observed bytes, readAttemptCut attempts u = .ok cut observed ∧
      MeasuredDocumentBytes (mandatoryAttemptDocument row) bytes ∧ Covers host (spoolRowNeed cut bytes)
  append : ∀ result row u, prepare initial = .ok (result,row) u → live u →
    ∀ cut observed bytes, readAttemptCut attempts u = .ok cut observed →
      MeasuredDocumentBytes (mandatoryAttemptDocument row) bytes →
      Covers host (spoolRowNeed cut bytes) →
        AttemptRecordAvailable attempts row u (attemptAppendReserve cut bytes)
  after : ∀ result row u t, prepare initial = .ok (result,row) u → live u →
    attempts.record row u = .ok true t → live t

@[no_expose] def modernPreparation (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (action : NU8AttemptCapacity.Action) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (budget session : Nat) (q : Scope) :=
  NU8Selection.observedModernPrepare old p action id (fun _ => none) memo budget session q

private theorem captured {act : IO α} {s : World} {P : α → World → Prop} (h : At act s P) :
    At act s (fun a t => act s = .ok a t ∧ P a t) :=
  let ⟨a,t,ran,post⟩ := h
  ⟨a,t,ran,ran,post⟩

/-- The deadline supervisor belongs only to the compatible tree worker. -/
def ModernReady (p : NU8Acceptance.Providers) : Prop :=
  p.scripts.pq.mode.localHash = false → ∃ supervisor, p.sapling.supervision = some supervisor

/-- Exact prelude of the recorded modern selector. The local worker has no
deadline confirmation and neither arm touches the spool yet. -/
theorem prepared_modern {old p action memo budget session q s live}
    {post : Except Failure (Ready q) → Prop}
    (room : q.input.job < budget) (ready : ModernReady p)
    (refs : NU8AttemptCapacity.References live)
    (confirm : ∀ supervisor, p.sapling.supervision = some supervisor →
      ModernConfirmation live p action session q s supervisor)
    (accepted : ∀ result, post result → result.isOk = true)
    (run : ∀ (rows : IO.Ref (Array Json)) (extra : IO.Ref (List (String × Report.Document))) t,
      ModernStart s t → live t →
      NU8AttemptCapacity.RecordOutput live rows (some (modernRecorder rows extra)) →
      At (NU8AttemptCapacity.selectedWorker p action session rows (some (modernRecorder rows extra)) q)
        t (fun out u => live u ∧ post out))
    (initial : live s) :
    At (modernPreparation old p action memo budget session q) s (fun paired t => live t ∧ post paired.1) := by
  unfold modernPreparation NU8Selection.observedModernPrepare
  apply (captured (refs.allocOwned (#[] : Array Json) s initial)).bind
  intro rows s₁ ⟨first,ownsRows,live₁⟩
  apply (captured (refs.allocOwned ([] : List (String × Report.Document)) s₁ live₁)).bind
  intro extra s₂ ⟨second,ownsExtra,live₂⟩
  have cells : ModernCells s rows extra s₂ := ⟨s₁,first,second⟩
  have emit : NU8AttemptCapacity.RecordOutput live rows (some (modernRecorder rows extra)) := by
    intro row t ht
    exact (refs.write extra row.extra ownsExtra t ht).bind fun _ u hu =>
      refs.modify rows (·.push row.fields) ownsRows u hu
  apply At.bind (p := fun out t => live t ∧ post out)
  · cases localHash : p.scripts.pq.mode.localHash with
    | true =>
      simp only [NU8Selection.validators,Nat.not_le_of_lt room,↓reduceIte,localHash]
      exact run rows extra s₂ ⟨rows,extra,cells⟩ live₂ emit
    | false =>
      obtain ⟨supervisor, present⟩ := ready localHash
      simp only [NU8Selection.validators,Nat.not_le_of_lt room,↓reduceIte,localHash,Bool.false_eq_true,
        NU8Selection.withTree,present]
      apply (captured (run rows extra s₂ ⟨rows,extra,cells⟩ live₂ emit)).bind
      intro result t ⟨returned,hl,hr⟩
      cases result with
      | error err => have impossible := accepted (.error err) hr; cases impossible
      | ok value =>
        obtain ⟨u,read,hu⟩ := confirm supervisor present rows extra s₂ cells value t returned hl
        exact At.bind (p := fun _ v => v = u) ⟨(),u,confirm_healthy read,rfl⟩
          (fun _ _ h => At.pure ⟨h.symm ▸ hu,hr⟩)
  · intro result s₃ ⟨live₃,selected⟩
    apply (refs.read rows s₃ live₃).bind
    intro seen s₄ live₄
    apply (refs.read extra s₄ live₄).bind
    intro detail s₅ live₅
    exact At.pure ⟨live₅,selected⟩

/-- Binding the actual row append preserves the already prescribed result,
without requiring a second checker call or a repeatable spool success. -/
theorem reached_modern {old p action attempts memo budget session q s host live}
    {post : Except Failure (Ready q) → Prop} (room : q.input.job < budget)
    (prepared : At (modernPreparation old p action memo budget session q) s
      (fun paired t => live t ∧ post paired.1))
    (spool : ModernSpool live attempts (modernPreparation old p action memo budget session q) s host) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session q) s
      (fun result t => live t ∧ post result) := by
  simp only [recordedValidators,NU8Selection.observedValidators,Nat.not_le_of_lt room,↓reduceIte]
  apply (captured prepared).bind
  intro ⟨result,row⟩ u ⟨reached,liveAt,selected⟩
  obtain ⟨cut,observed,bytes,read,measured,reserve⟩ := spool.reserve result row u reached liveAt
  obtain ⟨v,wrote⟩ := attempts_record_available
    (spool.append result row u reached liveAt cut observed bytes read measured reserve)
  refine At.bind (p := fun wrote t => wrote = true ∧ t = v) ⟨true,v,wrote,rfl,rfl⟩ ?_
  intro done t ⟨doneAt,ht⟩
  subst done t
  exact At.pure ⟨spool.after result row u v reached liveAt wrote,selected⟩

/-- Capacity and exactly reached primitive contracts for one modern edge of
a retained replay. The actual incoming state and paired tree job are fixed. -/
structure ModernEdge (live : World → Prop) (atWorld : World) (m : Meaning) (s : State)
    (g : Nat) (raw : Zcash.Chain.Historical.Branch.Input) (i : SourceHistory.Input)
    (x : Prescription) (p : NU8Acceptance.Providers) (old : BranchProbe.Providers)
    (action : NU8AttemptCapacity.Action) (attempts : Report.Attempts)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (budget session job : Nat) (host : Vector)
    (plan : MixedShielded.Plan) (r : Answers) (rows : List (Nat × Json)) : Prop where
  run : ModernRun p live atWorld job
  coordinates : wholeLocal p action = false → Transport.OldCoordinates plan raw.raw.size
  cover : Covers host (workerNeed m s g raw i p action session job plan r rows)
  spool : ModernSpool live attempts (modernPreparation old p action memo budget session (scope s g raw)) atWorld host
  primitives : CoveredWorker host p action m (scope s g raw) i.block session job plan r →
    ∀ u, ModernStart atWorld u → WorkerPrimitives live p action m (scope s g raw) x session job u
  collectors : CoveredWorker host p action m (scope s g raw) i.block session job plan r →
    ∀ u, ModernStart atWorld u → WorkerCollectors live p action (scope s g raw) x session job plan r u
  confirm : ∀ supervisor, p.sapling.supervision = some supervisor →
    ModernConfirmation live p action session (scope s g raw) atWorld supervisor

/-- Compose the actual selector checker with an already derived source
prescription. Replay supplies the aligned coordinates at its newly reached
parent; this theorem does not rerun or choose a replacement edge. -/
theorem reached_source_at {m s g raw i trees mmr plan r rows live p action session old attempts memo budget
    atWorld job host}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (source : Admitted m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r)
    (projected : wholeLocal p action = false →
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows)
    (room : g < budget) (ready : ModernReady p)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : NU8AttemptCapacity.ActionMode p action)
    (profile : NU8AttemptCapacity.Profile p (scope s g raw)) (effects : NU8AttemptCapacity.Effects p live)
    (edge : ModernEdge live atWorld m s g raw i (i.fill trees mmr) p old action attempts memo budget session job
      host plan r rows)
    (initial : live atWorld) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
      atWorld (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after ∧
          out.assurance.entries = []) := by
  have native := fun compat => domain.native_of_coordinates source.obligations.schedule
    (edge.coordinates compat) (projected compat)
  have funded := worker_covered domain source.obligations.schedule.prepared projected native edge.cover
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  apply reached_modern room _ edge.spool
  refine prepared_modern (old := old) (action := action) (memo := memo) (session := session)
    (q := scope s g raw) (post := fun result =>
      ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after ∧
        out.assurance.entries = [])
    room ready effects.refs edge.confirm ?_ ?_ initial
  · intro result h
    obtain ⟨out,returned,_,_⟩ := h
    subst result
    rfl
  · intro traces extra u entered hu emit
    obtain ⟨individual,⟨rounds⟩⟩ := edge.run u entered hu
    have ran := NU8AttemptCapacity.individual_complete (traces := traces) noConflict actionMode profile effects
      individual rounds source domain.faithful domain.initialS domain.initialM valid.time
      (edge.primitives funded u entered)
      (fun entry mode a w reached obs t observed c hit v opened =>
        Classical.choice (edge.collectors funded u entered entry mode a w reached obs t observed c hit v opened)) emit hu
    exact ran.weaken fun _ _ ⟨alive,out,result,after,deterministic⟩ =>
      ⟨alive,out,result,after,after.symm ▸ validSource,deterministic⟩

def reportNeed (plan : SelectedReport) (extent : Report.Extent) : Vector
  | .observationBytes => extent.wireBytes
  | .observationPayloadBytes => extent.bytes
  | .observationFrameBytes => (reportStorage plan.outcome extent).frameBytes
  | .observationFrames => extent.frames
  | _ => 0

open Zcash.Experimental.NU8.Selection in
/-- The selected publication report's terminal frame is charged against the
same real snapshot as its body and cover. A measured result from an earlier
or different book cannot be substituted. -/
theorem publication_report_covered {replay ss rank full result invocation line attempts atWorld extent host}
    (cut : (selectPublicationReport replay ss rank full result invocation (commandExtent [line]).peakBytes
      attempts).DemandAt atWorld extent)
    (cover : Covers host (reportNeed
      (selectPublicationReport replay ss rank full result invocation (commandExtent [line]).peakBytes attempts) extent)) :
    extent.wireBytes ≤ host .observationBytes ∧
      extent.frames ≤ host .observationFrames ∧
      (Report.completeFrame
        (selectPublicationReport replay ss rank full result invocation (commandExtent [line]).peakBytes attempts).outcome
        extent.bytes extent.highWater).utf8ByteSize ≤ host .observationFrameBytes :=
  ⟨cover .observationBytes,cover .observationFrames,
    (measuredReport_last_frame (SelectedReport.demand_is_measured cut)).trans (cover .observationFrameBytes)⟩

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
