module

public import Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacity
public import Zcash.Runtime.NU8SelectedMixedCapacity
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8Acceptance
import all Init.System.IO
import all Init.System.ST
import Init.Internal.Order.While
import all Init.While

@[expose] public section

namespace Zcash.Runtime.NU8BundleSupply

open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open NU8Framing NU8MixedShieldedWire

open NU8AttemptCapacity (Live at_catch at_finally io_pure_bind io_bind_assoc)

abbrev SpoolFile := IO.FS.Handle × System.FilePath

/-- The spool stack is owned by this invocation. Its close law applies only
    to the file which this stack actually owns, not to arbitrary path writes
    and not after this invocation has retired the file. -/
structure Spool (live : World → Prop) where
  state : List SpoolFile → World → Prop
  empty : ∀ s, state [] s ↔ live s
  create : ∀ stack s, state stack s → At IO.FS.createTempFile s (fun f t => state (f :: stack) t)
  remove : ∀ file stack s, state (file :: stack) s →
    At (IO.FS.removeFile file.2) s (fun _ t => state stack t)
  putStr : ∀ (file : SpoolFile) stack, file ∈ stack → ∀ text, Live (state stack) (file.1.putStr text)
  flush : ∀ (file : SpoolFile) stack, file ∈ stack → Live (state stack) file.1.flush

private theorem withSpoolFile {live : World → Prop} (d : Spool live) {stack s} {body : IO.FS.Handle → System.FilePath → IO α}
    {post : α → Prop} (hs : d.state stack s)
    (inside : ∀ (f : SpoolFile) t, d.state (f :: stack) t →
      At (body f.1 f.2) t (fun result next => d.state (f :: stack) next ∧ post result)) :
    At (IO.FS.withTempFile body) s (fun r t => d.state stack t ∧ post r) := by
  unfold IO.FS.withTempFile
  apply (d.create stack s hs).bind
  intro file t ht
  exact at_finally (inside file t ht) (fun _ u h =>
    (d.remove file stack u h.1).weaken (fun _ _ ok => ⟨ok,h.2⟩))

@[no_expose] def childCommand (limits : Limits) (native : String) (out : Nat)
    (input output : System.FilePath) : Array String :=
  NU8MixedShieldedWire.command limits native out input output

/-- One successful supervisor dispatch and exact reread, at precisely the
    worlds reached after the input write and flush. No local wrapper or
    receipt check is assumed to return. -/
structure Child (live : World → Prop) (disk : Spool live) (limits : Limits) (native input output : String) : Prop where
  exchange : ∀ (src dest : SpoolFile) written flushed entered,
    src.1.putStr input written = .ok () flushed → src.1.flush flushed = .ok () entered →
    disk.state [dest,src] entered →
    At (supervise (childCommand limits native (processCapacity limits input) src.2 dest.2)) entered
      (fun result stopped => result = .ok () ∧ disk.state [dest,src] stopped ∧
        At (IO.FS.readFile dest.2) stopped (fun text final => text = output ∧ disk.state [dest,src] final))

private theorem capture {act : IO α} {s : World} {p : α → World → Prop} (ran : At act s p) :
    At act s (fun a t => act s = .ok a t ∧ p a t) := by
  obtain ⟨a,t,ok,good⟩ := ran
  exact ⟨a,t,ok,ok,good⟩

/-- Derive the actual single-packet wrapper from its writes, selected quota,
    successful external child and exact file read. The byte guard is checked
    here rather than included in an assumption about `process`. -/
theorem process_complete {live disk limits native input output}
    (child : Child live disk limits native input output)
    (requests : permits limits.requestBytes input.utf8ByteSize = true)
    (replies : output.utf8ByteSize ≤ processCapacity limits input) :
    Service live (process limits native input) (.ok output) := by
  intro s hs
  unfold process
  have stage : At (processRecord limits native input (processCapacity limits input)) s
      (fun result t => result = .ok output ∧ live t) := by
    unfold processRecord
    simp only [requests,↓reduceIte]
    refine At.bind (p := fun r t => r = .ok (.ok output) ∧ live t) ?_ ?_
    · apply at_catch _ _
      apply At.bind
      · exact withSpoolFile disk ((disk.empty s).mpr hs) (post := fun r => r = .ok output) (fun src _ hsrc =>
          withSpoolFile disk hsrc (fun dest after h => by
            apply (capture (disk.putStr src [dest,src] (by simp) input after h)).bind
            intro ⟨⟩ u ⟨wrote,hu⟩
            apply (capture (disk.flush src [dest,src] (by simp) u hu)).bind
            intro ⟨⟩ v ⟨flushed,hv⟩
            change At (supervise (childCommand limits native (processCapacity limits input) src.2 dest.2) >>= _) v _
            apply (child.exchange src dest after u v wrote flushed hv).bind
            intro result w ⟨ok,_,read⟩
            subst result
            exact read.bind (fun text _ ⟨same,done⟩ => At.pure ⟨done,congrArg Except.ok same⟩)))
      · intro result t ⟨ht,eq⟩
        subst result
        exact At.pure ⟨rfl,(disk.empty t).mp ht⟩
    · intro result t ⟨eq,ht⟩
      subst result
      exact At.pure ⟨rfl,ht⟩
  apply stage.bind
  intro result t ⟨eq,ht⟩
  subst result
  exact At.pure ⟨by simp [Except.bind,replies],ht⟩

private theorem permits_mono {cap lo hi : Nat} (h : permits cap hi = true) (order : lo ≤ hi) :
    permits cap lo = true := by
  by_cases z : cap = 0
  · simp [permits,z]
  · have bound : hi ≤ cap := by simpa [permits,z] using h
    simp [permits,order.trans bound]

/-- The expected typed reply is backed by the canonical wire decoder.  The
raw frame bound is about the provided child text, not the result of the
wrapper that will consume it. -/
structure WirePacket (live : World → Prop) (serial : Prop) (limits : Limits) (native : String)
    (request : Json) (text : String) (row : MixedShielded.Evidence) : Prop where
  child : serial → ∃ disk, Child live disk limits native (line request) text
  width : text.utf8ByteSize ≤ processCapacity productionLimits (line request)
  decoded : evidence (frames [request] (.ok text)).result = .ok [row]

structure Observations (live : World → Prop) (observe : NU8RedJubjub.Observers) where
  sapling : ∀ rows, Live live (observe.sapling rows)
  action : ∀ f, observe.action = some f → ∀ rows, Live live (f rows)

def compareVerdict (observe : NU8RedJubjub.Observers) (i : Nat) (j : MixedShielded.Job)
    (e : MixedShielded.Evidence) : Prop :=
  if j.pool != .sapling && observe.action.isSome then
    (RedPallas.checkJob i j e).result = .ok ()
  else (RedJubjub.checkJob i j e).result = .ok ()

private theorem compareCheck {live observe i j e} (obs : Observations live observe)
    (verdict : compareVerdict observe i j e) : Service live (NU8RedJubjub.check observe i j e) (.ok ()) := by
  intro s hs
  unfold NU8RedJubjub.check compareVerdict at *
  cases chosen : observe.action with
  | none =>
    have ok : (RedJubjub.checkJob i j e).result = .ok () := by simpa [chosen] using verdict
    by_cases pool : (j.pool != .sapling) = true <;>
      simp only [pool,↓reduceIte] <;> exact
        (obs.sapling _ s hs).bind (fun _ _ h => At.pure ⟨by simp [ok,Except.mapError],h⟩)
  | some report =>
    by_cases pool : (j.pool != .sapling) = true
    · have ok : (RedPallas.checkJob i j e).result = .ok () := by simpa [chosen,pool] using verdict
      simp only [pool,↓reduceIte]
      exact (obs.action report chosen _ s hs).bind (fun _ _ h => At.pure ⟨by simp [ok,Except.mapError],h⟩)
    · have ok : (RedJubjub.checkJob i j e).result = .ok () := by simpa [chosen,pool] using verdict
      simp only [pool]
      exact (obs.sapling _ s hs).bind (fun _ _ h => At.pure ⟨by simp [ok,Except.mapError],h⟩)

/-- Bounds for the actual thunk outputs, linked to the selected-mode
pricing by `MixedAdmission.guards`. -/
def PacketGuards (limits : Limits) (qs : List Json) : Prop :=
  (∀ q ∈ qs, permits limits.requestBytes (line q).utf8ByteSize = true ∧
    processCapacity limits (line q) = processCapacity productionLimits (line q)) ∧
  permits limits.outputBytes (qs.map Transport.replyBound).sum = true

private theorem guards_total {limits e slots} (funded : Transport.MixedAdmission limits e slots) :
    PacketGuards limits (slots.filterMap Transport.MixedSlot.packet) := by
  refine ⟨fun q seen => ⟨(funded.guards.2.2 q seen).2.1,(funded.guards.2.2 q seen).2.2.2⟩,?_⟩
  have total : (slots.filterMap Transport.MixedSlot.packet |>.map Transport.replyBound).sum = e.replies.bytes := by
    rw [funded.replies,Transport.replySizes_spec]
    generalize (slots.filterMap Transport.MixedSlot.packet).map Transport.replyBound = sizes
    induction sizes with
    | nil => rfl
    | cons h t ih => simp [Resources.RouteCapacity.Extent.ofSizes,ih]
  rw [total]
  rcases funded.funded.replies with h | h <;> simp [permits,h]

private def appendFrame (keep : Diagnostics) (request : Json) (raw : String) : Diagnostics :=
  (frames [request] (.ok raw)).rows.foldl Diagnostics.append keep

@[no_expose] def compareRows : Diagnostics → List NU8ParallelWire.LazySend → List String → List Json
  | keep,(_,emit) :: jobs, raw :: raws => compareRows (appendFrame keep (emit ()) raw) jobs raws
  | keep,_,_ => keep.result

/-- Slot-aligned canonical replies plus the independent pure local
comparison for each reached source job. Indexing the readback prohibits
consuming a response from another original occurrence. -/
inductive Comparing (live : World → Prop) (serial : Prop) (limits : Limits) (native : String)
    (observe : NU8RedJubjub.Observers) :
    Nat → List NU8ParallelWire.LazySend → List String → List MixedShielded.Evidence → Prop where
  | nil : Comparing live serial limits native observe i [] [] []
  | cons : WirePacket live serial limits native (emit ()) raw e →
      compareVerdict observe i j e →
      Comparing live serial limits native observe (i+1) jobs raws rows →
      Comparing live serial limits native observe i ((j,emit)::jobs) (raw::raws) (e::rows)

/-- Each parallel replay is a single exact owned-file reread. The measured
    size guard belongs to `DiskPacket.load`, not to the storage service. -/
inductive DiskReads (live : World → Prop) : List String → List NU8ParallelWire.DiskPacket → Prop where
  | nil : DiskReads live [] []
  | cons {packet : NU8ParallelWire.StoredPacket} :
      raw.utf8ByteSize = packet.bytes → Service live (IO.FS.readFile packet.path) raw →
      DiskReads live raws packets → DiskReads live (raw::raws) (.ok packet::packets)

inductive Replay (live : World → Prop) (serial : Prop) (raw : List String) :
    Option (List NU8ParallelWire.DiskPacket) → Prop where
  | serial : serial → Replay live serial raw none
  | parallel : DiskReads live raw packets → Replay live serial raw (some packets)

private theorem loadDisk {live : World → Prop} {packet : NU8ParallelWire.StoredPacket} {raw : String}
    (bytes : raw.utf8ByteSize = packet.bytes) (read : Service live (IO.FS.readFile packet.path) raw) :
    Service live (NU8ParallelWire.DiskPacket.load (.ok packet)) (.ok raw) := by
  intro s hs
  unfold NU8ParallelWire.DiskPacket.load
  apply (read s hs).bind
  intro text t ⟨eq,ht⟩
  subst text
  exact At.pure ⟨by simp [bytes],ht⟩

private theorem nextReplay {live : World → Prop} {serial raw raws packets} (replay : Replay live serial (raw::raws) packets)
    (request : IO Packet) (serialRun : serial → Service live request (.ok raw)) :
    ∃ tail, Replay live serial raws tail ∧ Service live
      (match packets with
        | none => do return some (← request,none)
        | some [] => pure none
        | some (p::ps) => do return some (← p.load,some ps)) (some (.ok raw,tail)) := by
  cases replay with
  | serial selected =>
    exact ⟨none,.serial selected,fun s hs => (serialRun selected s hs).bind (fun _ _ h => At.pure ⟨by simp [h.1],h.2⟩)⟩
  | parallel read =>
    cases read with
    | cons size receive tail =>
      exact ⟨some _, .parallel tail,fun s hs => (loadDisk size receive s hs).bind
        (fun _ _ h => At.pure ⟨by simp [h.1],h.2⟩)⟩

private theorem Comparing.extent {live serial limits native observe i jobs raw es}
    (w : Comparing live serial limits native observe i jobs raw es) :
    raw.length = jobs.length ∧ (raw.map String.utf8ByteSize).sum ≤
      ((jobs.map NU8ParallelWire.LazySend.packet).map Transport.replyBound).sum := by
  induction w with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons packet _ _ ih =>
    exact ⟨congrArg (· + 1) ih.1,Nat.add_le_add (packet.width.trans (Nat.le_max_right _ _)) ih.2⟩

private theorem compareJoin {live serial limits native observe trace}
    (obs : Observations live observe) (traceWrite : ∀ rows, Live live (trace.set rows))
    {i jobs raw rows} (witness : Comparing live serial limits native observe i jobs raw rows)
    (req : ∀ q ∈ jobs.map NU8ParallelWire.LazySend.packet,
        permits limits.requestBytes (line q).utf8ByteSize = true ∧
        processCapacity limits (line q) = processCapacity productionLimits (line q))
    (used : Nat) (budget : permits limits.outputBytes
      (used + ((jobs.map NU8ParallelWire.LazySend.packet).map Transport.replyBound).sum) = true)
    (keep : Diagnostics) {packets} (replay : Replay live serial raw packets) :
    Service live (NU8RedJubjub.join limits native observe trace i used keep packets jobs)
      (.ok (rows,compareRows keep jobs raw)) := by
  induction witness generalizing used keep packets with
  | nil =>
    intro s hs
    have empty : (packets.getD []).isEmpty = true := by
      cases replay with
      | serial => rfl
      | parallel p => cases p; rfl
    simp only [NU8RedJubjub.join,empty,↓reduceIte]
    exact (traceWrite _ s hs).bind (fun _ _ h => At.pure ⟨rfl,h⟩)
  | @cons emit raw e i j jobs raws rows packet valid tail ih =>
    let q := emit ()
    have yes := req q (by simp [q,NU8ParallelWire.LazySend.packet])
    have cap : raw.utf8ByteSize ≤ Transport.replyBound q := packet.width.trans (Nat.le_max_right ..)
    have step : permits limits.outputBytes (used + raw.utf8ByteSize) = true := by
      apply permits_mono budget
      simp only [List.map_cons,List.sum_cons,NU8ParallelWire.LazySend.packet]
      change _ ≤ used + (Transport.replyBound q + _)
      omega
    have remaining : permits limits.outputBytes
        (used + raw.utf8ByteSize + ((jobs.map NU8ParallelWire.LazySend.packet).map Transport.replyBound).sum) = true := by
      apply permits_mono budget
      simp only [List.map_cons,List.sum_cons,NU8ParallelWire.LazySend.packet]
      change _ ≤ used + (Transport.replyBound q + _)
      omega
    intro s hs
    simp only [NU8RedJubjub.join,NU8RedJubjub.fetch]
    obtain ⟨pending,rest,receive⟩ := nextReplay replay _ (fun selected => by
      obtain ⟨_,child⟩ := packet.child selected
      exact process_complete child yes.1 (yes.2 ▸ packet.width))
    apply (receive s hs).bind
    intro pair t ⟨eq,ht⟩
    subst pair
    simp only [NU8RedJubjub.debit,step,↓reduceIte,NU8RedJubjub.frame,packet.decoded]
    apply (compareCheck obs valid t ht).bind
    intro result u ⟨same,hu⟩
    subst result
    apply (ih (fun q mem => req q (List.mem_cons_of_mem _ mem)) _ remaining (appendFrame keep q raw) rest u hu).bind
    intro result v ⟨same,hv⟩
    subst result
    exact At.pure ⟨rfl,hv⟩

private theorem sends_admit {limits ext jobs}
    (funded : Transport.MixedAdmission limits ext (jobs.map (some ∘ Prod.snd))) :
    PacketGuards limits (jobs.map NU8ParallelWire.LazySend.packet) ∧
      NU8ParallelWire.admitFrom limits.requestBytes (some ∘ NU8ParallelWire.LazySend.packet) jobs = true := by
  have maps : (jobs.map (some ∘ Prod.snd) : List Transport.MixedSlot).filterMap
      Transport.MixedSlot.packet = jobs.map NU8ParallelWire.LazySend.packet := by
    rw [List.filterMap_map]
    clear funded
    induction jobs with
    | nil => rfl
    | cons h t ih =>
      change (h.2 () :: List.filterMap (Transport.MixedSlot.packet ∘ some ∘ Prod.snd) t) =
        h.2 () :: t.map NU8ParallelWire.LazySend.packet
      rw [ih]
  have guards := guards_total funded
  rw [maps] at guards
  have admit := funded.guards.1
  rw [NU8ParallelWire.admitFrom_eq,maps] at admit
  exact ⟨guards,by simpa only [NU8ParallelWire.admitFrom_eq,List.filterMap_eq_map] using admit⟩

theorem serial_compare {live limits native observe trace session plan jobs raw es ext}
    (obs : Observations live observe) (traceWrite : ∀ rows, Live live (trace.set rows))
    (schedule : (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits) = .ok jobs)
    (funded : Transport.MixedAdmission limits ext (jobs.map (some ∘ Prod.snd)))
    (witness : Comparing live True limits native observe 0 jobs raw es) :
    Service live (NU8RedJubjub.run session none observe limits native plan trace)
      (.ok (es,compareRows {} jobs raw)) := by
  obtain ⟨guards,admit⟩ := sends_admit funded
  simpa only [NU8RedJubjub.run,schedule,admit,↓reduceIte] using
    compareJoin obs traceWrite witness guards.1 0 (by simpa using guards.2) {} (.serial trivial)

def selectedVerdict (observe : NU8RedJubjub.Observers) (compareSapling : Bool) (i : Nat)
    (j : MixedShielded.Job) (e : MixedShielded.Evidence) : Prop :=
  if compareSapling && j.pool == .sapling then
    (RedJubjub.checkJob i j e).result = .ok ()
  else match observe.action with
  | none => MixedShielded.association j e = true ∧ e.receipts.all Authorization.Shielded.Receipt.accepted = true
  | some _ => (RedPallas.checkJob i j e).result = .ok ()

private theorem nativeSelected {live observe compareSapling i j e} (obs : Observations live observe)
    (verdict : selectedVerdict observe compareSapling i j e) :
    Service live (NU8LocalSapling.nativeCheck observe i j e compareSapling) (.ok ()) := by
  intro s hs
  unfold NU8LocalSapling.nativeCheck selectedVerdict at *
  by_cases paired : (compareSapling && j.pool == .sapling) = true
  · simp only [paired,↓reduceIte] at verdict ⊢
    exact (obs.sapling _ s hs).bind (fun _ _ h => At.pure ⟨verdict,h⟩)
  · simp only [paired] at verdict ⊢
    cases selected : observe.action with
    | none =>
      simp only [selected] at verdict ⊢
      rcases verdict with ⟨meaning,approved⟩
      simp only [meaning,approved,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact At.pure ⟨rfl,hs⟩
    | some report =>
      simp only [selected] at verdict ⊢
      exact (obs.action report selected _ s hs).bind (fun _ _ h => At.pure ⟨verdict,h⟩)

/-- A local Sapling row is produced by the actual selected cache/checker,
not by converting a successful native observation to a local constructor. -/
theorem localSapling {live keys session plan trace i j row}
    (effects : ∀ f, Live live (trace.modify f : IO Unit))
    (source : LocalSaplingCheck.run keys (LocalSaplingCheck.owner session plan.prepared i) j = .ok (some row)) :
    Service live (NU8LocalSapling.check keys session plan trace i j) (.ok (.localSapling row)) := by
  intro s hs
  unfold NU8LocalSapling.check
  simp only [source]
  exact (effects _ s hs).bind (fun _ _ h => At.pure ⟨rfl,h⟩)

/-- A local Action row retains the typed source-selected witness, including
the original owner's binding and individual SpendAuth checks. -/
theorem localAction {live verify session plan observe i j row}
    (effects : ∀ report, Live live (observe report))
    (source : LocalActionCheck.run verify (LocalActionCheck.owner session plan.prepared i) j = .ok (some row)) :
    Service live (NU8LocalAction.check verify session plan observe i j) (.ok (.localAction row)) := by
  intro s hs
  unfold NU8LocalAction.check NU8LocalAction.accept
  simp only [source]
  exact (effects _ s hs).bind (fun _ _ h => At.pure ⟨rfl,h⟩)

abbrev ActionGate := Option ((MixedShielded.Job → Bool) × NU8LocalSapling.Gate)

def slotGate (sapling : Option NU8LocalSapling.Gate) (action : ActionGate)
    (job : MixedShielded.Job) : Option NU8LocalSapling.Gate :=
  if job.pool == .sapling then sapling else action.map Prod.snd

inductive SelectedRow (live : World → Prop) (serial : Prop) (limits : Limits) (native : String)
    (obs : NU8RedJubjub.Observers) (sapling : Option NU8LocalSapling.Gate) (action : ActionGate)
    (compareSapling : Bool) : NU8LocalSapling.Slot → Option String → MixedShielded.Evidence → Prop where
  | owned : slotGate sapling action j = some check → Service live (check i j) (.ok e) →
      SelectedRow live serial limits native obs sapling action compareSapling ⟨j,i,none⟩ none e
  | native : WirePacket live serial limits native (emit ()) raw e → selectedVerdict obs compareSapling i j e →
      SelectedRow live serial limits native obs sapling action compareSapling ⟨j,i,some emit⟩ (some raw) e

inductive SelectedRows (live : World → Prop) (serial : Prop) (limits : Limits) (native : String)
    (obs : NU8RedJubjub.Observers) (sapling : Option NU8LocalSapling.Gate) (action : ActionGate)
    (compareSapling : Bool) : List NU8LocalSapling.Slot → List (Option String) → List MixedShielded.Evidence → Prop where
  | nil : SelectedRows live serial limits native obs sapling action compareSapling [] [] []
  | cons : SelectedRow live serial limits native obs sapling action compareSapling slot raw e →
      SelectedRows live serial limits native obs sapling action compareSapling slots raws es →
      SelectedRows live serial limits native obs sapling action compareSapling (slot::slots) (raw::raws) (e::es)

private abbrev LocalOutput := Except Failure (List MixedShielded.Evidence × List Json)
private abbrev LoopState := Option LocalOutput × Option (List NU8ParallelWire.DiskPacket) ×
  Nat × Array MixedShielded.Evidence × Diagnostics

private def selectedKeep : Diagnostics → List NU8LocalSapling.Slot → List (Option String) → Diagnostics
  | keep,s::slots,r::rs =>
    selectedKeep (match s.packet,r with
      | some q,some raw => appendFrame keep q raw
      | _,_ => keep) slots rs
  | keep,_,_ => keep

private def transition (packets : Option (List NU8ParallelWire.DiskPacket))
    (used : Nat) (old : Array MixedShielded.Evidence) (keep : Diagnostics)
    (slot : NU8LocalSapling.Slot) (r : Option String) (e : MixedShielded.Evidence) : LoopState :=
  (none,packets,used + r.elim 0 String.utf8ByteSize,old.push e,
    match slot.packet,r with | some q,some raw => appendFrame keep q raw | _,_ => keep)

private theorem selectedLoop {live serial limits native obs sapling action compareSapling}
    {body : NU8LocalSapling.Slot → LoopState → IO (ForInStep LoopState)}
    (step : ∀ slot r e raw packets, SelectedRow live serial limits native obs sapling action compareSapling slot r e →
      Replay live serial ((r :: raw).filterMap id) packets →
      (∀ q ∈ slot.packet.toList, permits limits.requestBytes (line q).utf8ByteSize = true ∧
        processCapacity limits (line q) = processCapacity productionLimits (line q)) →
      ∀ used old keep, permits limits.outputBytes (used + r.elim 0 String.utf8ByteSize) = true →
      ∃ pending, Replay live serial (raw.filterMap id) pending ∧
        Service live (body slot (none,packets,used,old,keep)) (.yield (transition pending used old keep slot r e)))
    {slots raw es} (witness : SelectedRows live serial limits native obs sapling action compareSapling slots raw es)
    (req : ∀ q ∈ slots.filterMap NU8LocalSapling.Slot.packet,
      permits limits.requestBytes (line q).utf8ByteSize = true ∧
      processCapacity limits (line q) = processCapacity productionLimits (line q))
    (used : Nat) (budget : permits limits.outputBytes
      (used + (slots.filterMap NU8LocalSapling.Slot.packet |>.map Transport.replyBound).sum) = true)
    (old : Array MixedShielded.Evidence) (keep : Diagnostics) {packets}
    (replay : Replay live serial (raw.filterMap id) packets) (s : World) (hs : live s) :
    At (forIn slots (none,packets,used,old,keep) body) s (fun a t =>
      a.1 = none ∧ (a.2.1.getD []).isEmpty = true ∧ a.2.2.2.1.toList = old.toList ++ es ∧
        a.2.2.2.2 = selectedKeep keep slots raw ∧ live t) := by
  induction witness generalizing s used old keep packets with
  | nil =>
    rw [List.forIn_nil]
    have empty : (packets.getD []).isEmpty = true := by
      cases replay with
      | serial => rfl
      | parallel p => cases p; rfl
    exact At.pure ⟨rfl,empty,by simp,rfl,hs⟩
  | @cons slot raw e slots raws es head tail ih =>
    have headReq : ∀ q ∈ slot.packet.toList,
        permits limits.requestBytes (line q).utf8ByteSize = true ∧
        processCapacity limits (line q) = processCapacity productionLimits (line q) := by
      intro q mem
      apply req
      cases h : slot.packet <;> simp [h] at mem ⊢
      exact Or.inl mem
    have tailReq : ∀ q ∈ slots.filterMap NU8LocalSapling.Slot.packet,
        permits limits.requestBytes (line q).utf8ByteSize = true ∧
        processCapacity limits (line q) = processCapacity productionLimits (line q) :=
      fun q mem => req q (List.mem_filterMap.mpr (by
        obtain ⟨x,seen,eq⟩ := List.mem_filterMap.mp mem
        exact ⟨x,List.mem_cons_of_mem _ seen,eq⟩))
    have spend : permits limits.outputBytes (used + raw.elim 0 String.utf8ByteSize +
        (slots.filterMap NU8LocalSapling.Slot.packet |>.map Transport.replyBound).sum) = true := by
      cases head with
      | owned =>
        simp only [List.filterMap_cons,NU8LocalSapling.Slot.packet,Option.map_none] at budget
        exact budget
      | @native emit raw e i j frame verdict =>
        apply permits_mono budget
        have cap : raw.utf8ByteSize ≤ Transport.replyBound (emit ()) :=
          frame.width.trans (Nat.le_max_right _ _)
        simp only [NU8LocalSapling.Slot.packet,Option.map_some,List.filterMap_cons,List.map_cons,List.sum_cons,Option.elim]
        omega
    have headFit := permits_mono spend (Nat.le_add_right _ _)
    rw [List.forIn_cons]
    obtain ⟨pending,rest,advanced⟩ := step slot raw e raws packets head replay headReq used old keep headFit
    apply (advanced s hs).bind
    intro advanced t ⟨eq,ht⟩
    subst advanced
    simp only [transition]
    apply (ih tailReq _ spend (old.push e) _ rest t ht).weaken
    intro a next h
    simpa only [Array.toList_push,List.append_assoc,List.singleton_append,selectedKeep] using h

local syntax "finish_selected_packet " ident ident ident ident ident : tactic

macro_rules
  | `(tactic| finish_selected_packet $width $frame $decision $traceWrite $obs) =>
    `(tactic| (
      intro packet t ⟨eq,ht⟩
      subst packet
      have fit : permits _ (_ + String.utf8ByteSize _) = true := $width
      simp only [Except.toOption,Option.elim,fit,↓reduceIte]
      apply ($traceWrite _ t ht).bind
      intro _ u hu
      simp only [WirePacket.decoded $frame,io_pure_bind]
      apply (nativeSelected $obs $decision u hu).bind
      intro v t ⟨eq,ht⟩
      subst v
      exact At.pure ⟨rfl,ht⟩))

private theorem joinSelected {live serial limits native observe sapling action compareSapling trace slots raw es packets}
    (obs : Observations live observe) (traceWrite : ∀ rows, Live live (trace.set rows))
    (witness : SelectedRows live serial limits native observe sapling action compareSapling slots raw es)
    (guards : PacketGuards limits (slots.filterMap NU8LocalSapling.Slot.packet))
    (replay : Replay live serial (raw.filterMap id) packets) :
    Service live (NU8LocalSapling.joinSelected observe sapling action compareSapling limits native trace slots packets)
      (.ok (es,(selectedKeep {} slots raw).result)) := by
  intro s hs
  unfold NU8LocalSapling.joinSelected
  refine (selectedLoop ?_ witness guards.1 0 (by simpa using guards.2) #[] {} replay s hs).bind ?_
  · intro slot r e rawTail packets source reads permit used old keep width
    cases source with
    | owned chosen check =>
      refine ⟨packets,reads,?_⟩
      intro atWorld available
      dsimp only [NU8LocalSapling.Slot.packet] at *
      rw [← slotGate.eq_def,chosen]
      exact (check atWorld available).bind (fun result _ h => by
        obtain ⟨eq,alive⟩ := h
        subst result
        exact At.pure ⟨rfl,alive⟩)
    | @native emit raw e i j frame decision =>
      have qFit := permit (emit ()) (by simp [NU8LocalSapling.Slot.packet])
      cases reads with
      | serial selected =>
        refine ⟨none,.serial selected,?_⟩
        intro atWorld available
        dsimp only [NU8LocalSapling.Slot.packet]
        obtain ⟨_,child⟩ := frame.child selected
        apply (process_complete child qFit.1 (qFit.2 ▸ frame.width) atWorld available).bind
        finish_selected_packet width frame decision traceWrite obs
      | parallel read =>
        cases read with
        | cons size receive rest =>
          refine ⟨some _,.parallel rest,?_⟩
          intro atWorld available
          dsimp only [NU8LocalSapling.Slot.packet]
          apply (loadDisk size receive atWorld available).bind
          finish_selected_packet width frame decision traceWrite obs
  · intro a t ⟨done,drained,inv,recorded,ht⟩
    simp only [done,drained,↓reduceIte,inv,List.nil_append,recorded]
    exact At.pure ⟨rfl,ht⟩

private theorem selected_packets (slots : List NU8LocalSapling.Slot) :
    (slots.map (·.emit)).filterMap Transport.MixedSlot.packet = slots.filterMap NU8LocalSapling.Slot.packet :=
  List.filterMap_map

@[no_expose] def selectedRows (slots : List NU8LocalSapling.Slot) (raw : List (Option String)) : List Json :=
  (selectedKeep {} slots raw).result

theorem serial_selected {live limits native observe sapling action compareSapling trace session plan slots raw es ext}
    (obs : Observations live observe) (traceWrite : ∀ rows, Live live (trace.set rows))
    (schedule : NU8LocalSapling.schedule session plan limits sapling.isSome
      ((action.map Prod.fst).getD (fun _ => false)) = .ok slots)
    (funded : Transport.MixedAdmission limits ext (slots.map (·.emit)))
    (witness : SelectedRows live True limits native observe sapling action compareSapling slots raw es) :
    Service live (NU8LocalSapling.runSelected session none observe sapling action compareSapling limits native plan trace)
      (.ok (es,selectedRows slots raw)) := by
  have guards := guards_total funded
  rw [selected_packets] at guards
  have admitted := funded.guards.1
  rw [NU8ParallelWire.admitFrom_eq,selected_packets,← NU8ParallelWire.admitFrom_eq] at admitted
  simpa only [NU8LocalSapling.runSelected,schedule,NU8ParallelWire.withAdmittedRequests,
    admitted,↓reduceIte,selectedRows] using
    joinSelected obs traceWrite witness guards (.serial trivial)

/-- Slot-order witness for both the lazy request plan and source-selected
typed ordinary replies. The cursor consumes exactly these replies. -/
inductive OrdinaryRows (project : α → Except String Json) (decode : Json → Except String β) :
    List α → List (Json × Json) → List β → Prop where
  | nil : OrdinaryRows project decode [] [] []
  | cons : project x = .ok q → Json.parse reply.compress = .ok reply →
      reply.getObjVal? "request" = .ok q → (q != q) = false →
      reply.compress.utf8ByteSize + 1 ≤ replyCapacity q →
      decode reply = .ok e →
      OrdinaryRows project decode xs fs es → OrdinaryRows project decode (x::xs) ((q,reply)::fs) (e::es)

private theorem OrdinaryRows.requests {project : α → Except String Json} {decode : Json → Except String β}
    {sources frames es} (w : OrdinaryRows project decode sources frames es) :
    sources.mapM project = .ok (frames.map Prod.fst) := by
  induction w with
  | nil => rfl
  | cons send _ _ _ _ _ _ ih => simp [List.mapM_cons,send,ih,bind,Except.bind,pure,Except.pure]

@[no_expose] def ordinaryRaw (frames : List (Json × Json)) : List String :=
  frames.map fun fr => fr.2.compress ++ "\n"

private theorem OrdinaryRows.extent {sends frames es}
    (w : OrdinaryRows (Except.ok ∘ NU8ParallelWire.LazySend.packet) decodeEvidence sends frames es) :
    (ordinaryRaw frames).length = sends.length ∧
      ((ordinaryRaw frames).map String.utf8ByteSize).sum ≤
        ((sends.map NU8ParallelWire.LazySend.packet).map Transport.replyBound).sum := by
  induction w with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | @cons send q reply e sends frames es projected _ _ _ bounded _ tail ih =>
    change Except.ok send.packet = Except.ok q at projected
    have rq := Except.ok.inj projected
    simp only [ordinaryRaw,List.map_cons,List.length_cons,List.sum_cons,String.utf8ByteSize_append] at ih ⊢
    rw [rq]
    exact ⟨congrArg (· + 1) ih.1,Nat.add_le_add (bounded.trans (Nat.le_max_left _ _)) ih.2⟩

private def ordinaryKeep (keep : Diagnostics) (frames : List (Json × Json)) : Diagnostics :=
  frames.foldl (fun keep (q,r) => keep.push q r (r.compress.utf8ByteSize + 1)) keep

@[no_expose] def ordinaryRows (frames : List (Json × Json)) : List Json := (ordinaryKeep {} frames).result

/-- A cursor position owns exactly the unconsumed canonical response lines.
A short read, extra physical record, or non-EOF suffix cannot establish this
availability. The cursor itself is the production chunked cursor. -/
structure CursorSupply (live : World → Prop) (limits : Limits) (trace : IO.Ref (List Json)) where
  position : Cursor → List (Json × Json) → World → Prop
  ready : Cursor → List Json → World → Prop
  recorded : List Json → World → Prop
  next : ∀ c q r rest s, position c ((q,r)::rest) s →
    At (c.next (bounded limits.outputBytes (replyCapacity q))) s (fun a t =>
      ∃ (f : Line (bounded limits.outputBytes (replyCapacity q))),
        a.1 = .ok (some f) ∧ f.text = r.compress ∧ position a.2 rest t)
  eof : ∀ c rows s, ready c rows s →
    At c.atEnd s (fun yes t => yes = true ∧ recorded rows t)
  write : ∀ c rows s, position c [] s →
    At (trace.set rows) s (fun _ t => ready c rows t)
  emptyTrace : ∀ c s, position c [] s → ready c [] s
  read : ∀ rows s, recorded rows s → At trace.get s (fun r t => r = rows ∧ live t)

private theorem ordinaryRead {live limits trace} (disk : CursorSupply live limits trace)
    {project : α → Except String Json} {decode : Json → Except String β} {sources frames es}
    (w : OrdinaryRows project decode sources frames es)
    (cursor : Cursor) (water : Water) (keep : Diagnostics) (acc : List β)
    {s} (hs : disk.position cursor frames s) :
    At (readLoop (readOne limits project trace (fun _ => pure ())) (finishRead trace) decode
      sources {cursor,water,keep} (.ok acc)) s
      (fun r t => r = .ok (.ok (acc.reverse ++ es)) ∧ disk.recorded (ordinaryKeep keep frames).result t) := by
  induction w generalizing cursor water keep acc s with
  | nil =>
    simp only [readLoop,finishRead,writeDiagnostics,io_bind_assoc]
    have write : At (if keep.result.isEmpty then pure () else trace.set keep.result) s
        (fun _ t => disk.ready cursor keep.result t) := by
      by_cases empty : keep.result.isEmpty = true
      · have eq : keep.result = [] := List.isEmpty_iff.mp empty
        simp only [eq]
        exact At.pure (disk.emptyTrace cursor s hs)
      · simpa only [empty,Bool.false_eq_true,↓reduceIte] using disk.write cursor keep.result s hs
    apply write.bind
    intro _ t ready
    apply (disk.eof cursor keep.result t ready).bind
    intro reply u ⟨eq,read⟩
    subst reply
    exact At.pure ⟨by simp [Except.map],read⟩
  | @cons x q reply e xs frames es send parse echo echoMatch width decodeOne tail ih =>
    simp only [readLoop,readOne,send,io_bind_assoc]
    apply (disk.next cursor q reply frames s hs).bind
    rintro ⟨result,next⟩ t ⟨frame,resultEq,text,pos⟩
    change result = .ok (some frame) at resultEq
    subst result
    have self (j : String) : (j != j) = false := bne_self_eq_false j
    simp only [io_pure_bind,text,parse,Except.toOption,Option.getD_some,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte,echo,self,echoMatch,pushDecoded,decodeOne,Except.bind,Except.map]
    apply (ih next _ _ (e::acc) pos).weaken
    intro r final ⟨result,records⟩
    exact ⟨by simpa [List.reverse_cons,List.append_assoc] using result,records⟩

private abbrev StageState := Option (Except String (Water × Nat)) × Water × Nat

private theorem stageLoop {live} {project : α → Except String Json}
    {quota : Nat} {body : α → StageState → IO (ForInStep StageState)}
    (step : ∀ a q, project a = .ok q → ∀ (water : Water) (need : Nat),
      permits quota (water.requestBytes + (line q).utf8ByteSize) = true →
      Service live (body a (none,water,need)) (.yield (none,
        { water with
          requestBytes := water.requestBytes + (line q).utf8ByteSize
          requestPeak := max water.requestPeak (line q).utf8ByteSize },need + replyCapacity q)))
    {sources frames} {decode : Json → Except String β} {es : List β} (w : OrdinaryRows project decode sources frames es)
    (water : Water) (need : Nat) (budget : permits quota
      (water.requestBytes + (frames.map fun p => (line p.1).utf8ByteSize).sum) = true)
    (s : World) (hs : live s) :
    At (forIn sources (none,water,need) body) s (fun (bad,stats,output) t =>
      bad = none ∧ stats.requestBytes = water.requestBytes + (frames.map fun p => (line p.1).utf8ByteSize).sum ∧
        output = need + (frames.map fun p => replyCapacity p.1).sum ∧ live t) := by
  induction w generalizing water need s with
  | nil =>
    rw [List.forIn_nil]
    exact At.pure ⟨rfl,by simp,by simp,hs⟩
  | @cons x q reply e xs frames es send parse echo echoMatch width decodeOne tail ih =>
    have localFit : permits quota (water.requestBytes + (line q).utf8ByteSize) = true := by
      apply permits_mono budget
      simp only [List.map_cons,List.sum_cons]
      omega
    have remaining : permits quota
        (water.requestBytes + (line q).utf8ByteSize + (frames.map fun p => (line p.1).utf8ByteSize).sum) = true := by
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using budget
    rw [List.forIn_cons]
    apply (step x q send water need localFit s hs).bind
    intro advanced t ⟨eq,ht⟩
    subst advanced
    apply (ih _ _ remaining t ht).weaken
    intro a u h
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using h

private theorem stage_complete {live} {f : IO.FS.Handle} {project : α → Except String Json}
    {quota : Nat} {sources frames} {decode : Json → Except String β} {es : List β}
    (w : OrdinaryRows project decode sources frames es)
    (puts : ∀ text, Live live (f.putStr text)) (flushed : Live live f.flush)
    (budget : permits quota (frames.map fun p => (line p.1).utf8ByteSize).sum = true)
    {s} (hs : live s) :
    At (stage f sources project quota replyCapacity (fun _ => pure ())) s (fun r t =>
      ∃ stats, r = .ok (stats,(frames.map fun p => replyCapacity p.1).sum) ∧ live t) := by
  unfold stage
  refine (stageLoop ?_ w {} 0 (by simpa using budget) s hs).bind ?_
  · intro a q h stats need fit t ht
    simp only [h,io_pure_bind,fit,↓reduceIte]
    exact (puts _ t ht).bind (fun _ _ hp => At.pure ⟨rfl,hp⟩)
  · rintro ⟨bad,stats,need⟩ t ⟨no,bytes,out,ht⟩
    change bad = none at no
    change need = 0 + _ at out
    subst bad
    simp only [io_pure_bind]
    apply (flushed t ht).bind
    intro _ u hu
    exact At.pure ⟨stats,by simpa using out,hu⟩

private theorem sizeTotal (xs : List Nat) : (Resources.RouteCapacity.Extent.ofSizes xs).bytes = xs.sum := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [Resources.RouteCapacity.Extent.ofSizes,ih]

private theorem ordinaryRequestSum {project : α → Except String Json} {decode : Json → Except String β}
    {sources frames es slots ext limits}
    (w : OrdinaryRows project decode sources frames es)
    (slotPackets : slots.filterMap Transport.MixedSlot.packet = frames.map Prod.fst)
    (funded : Transport.MixedAdmission limits ext slots) :
    permits limits.requestBytes (frames.map fun p => (line p.1).utf8ByteSize).sum = true ∧
      bounded limits.outputBytes (frames.map fun p => replyCapacity p.1).sum =
        (frames.map fun p => replyCapacity p.1).sum := by
  have reqEq : (Resources.RouteCapacity.Extent.ofSizes (Transport.requestSizes slots)).bytes =
      (frames.map fun p => (line p.1).utf8ByteSize).sum := by
    rw [Transport.requestSizes_spec,slotPackets,List.map_map]
    exact sizeTotal _
  have replyLe : (frames.map fun p => replyCapacity p.1).sum ≤ ext.replies.bytes := by
    rw [funded.replies,sizeTotal]
    rw [Transport.replySizes_spec,slotPackets,List.map_map]
    clear funded slotPackets reqEq
    induction w with
    | nil => exact Nat.le_refl _
    | cons h j k l m n rest ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.le_max_left _ _) ih
  constructor
  · rcases funded.funded.requests with h | h
    · simp [permits,h]
    · rw [funded.requests,reqEq] at h
      simp [permits,h]
  · rcases funded.funded.replies with h | h
    · simp [bounded,h]
    · by_cases z : limits.outputBytes = 0 <;> simp [bounded,z,Nat.min_eq_right (replyLe.trans h)]

/-- Availability at the bulk worker's physical boundaries. The native
supervisor is launched only after the actual complete input stage returns;
cursor opening is tied to that supervisor's actual output path. File
retirement preserves the produced trace until the outer runtime reads it. -/
structure BulkSupply (live : World → Prop) (limits : Limits) (native : String)
    (plan : MixedShielded.Plan) (trace : IO.Ref (List Json)) (frames : List (Json × Json)) where
  spool : Spool live
  cursor : SpoolFile → SpoolFile → CursorSupply live limits trace
  entered : ∀ (src dest : SpoolFile) s water,
    (∃ start, stage src.1 (MixedShielded.jobs plan) (requestFor limits plan)
      limits.requestBytes replyCapacity (fun _ => pure ()) start =
      .ok (.ok (water,(frames.map fun p => replyCapacity p.1).sum)) s) →
    spool.state [dest,src] s →
    At (supervise (childCommand limits native (frames.map fun p => replyCapacity p.1).sum src.2 dest.2)) s
      (fun result t => result = .ok () ∧ spool.state [dest,src] t ∧
        At (Cursor.openFile dest.2) t (fun opened u => (cursor src dest).position opened frames u))
  closeReply : ∀ src dest rows s, (cursor src dest).recorded rows s →
    At (IO.FS.removeFile dest.2) s (fun _ t => (cursor src dest).recorded rows t)
  closeRequest : ∀ src dest rows s, (cursor src dest).recorded rows s →
    At (IO.FS.removeFile src.2) s (fun _ t => (cursor src dest).recorded rows t)

/-- The actual serial native bundle path: cumulative lazy staging, physical
producer dispatch, cursor replay and owned retirement, then trace sampling. -/
theorem serial_ordinary {live limits native trace plan frames es slots ext s}
    (io : BulkSupply live limits native plan trace frames)
    (w : OrdinaryRows (requestFor limits plan) decodeEvidence (MixedShielded.jobs plan) frames es)
    (slotPackets : slots.filterMap Transport.MixedSlot.packet = frames.map Prod.fst)
    (funded : Transport.MixedAdmission limits ext slots)
    (hs : live s)
    (initialTrace : (MixedShielded.jobs plan).isEmpty = true → At trace.get s (fun rows t => rows = [] ∧ live t)) :
    At (runWithTrace limits native plan trace) s (fun r t => r = .ok (es,ordinaryRows frames) ∧ live t) := by
  obtain ⟨requests,replies⟩ := ordinaryRequestSum w slotPackets funded
  unfold runWithTrace
  by_cases empty : (MixedShielded.jobs plan).isEmpty = true
  · have readEmpty := initialTrace empty
    have hnil := List.isEmpty_iff.mp empty
    generalize MixedShielded.jobs plan = sources at w hnil
    have forms : es = [] ∧ frames = [] := by cases w <;> simp_all
    obtain ⟨rfl,rfl⟩ := forms
    simp only [collectChecked,hnil,List.isEmpty_nil,↓reduceIte,io_pure_bind]
    apply readEmpty.bind
    intro rows t ⟨eq,ht⟩
    subst rows
    exact At.pure ⟨rfl,ht⟩
  · simp only [collectChecked,empty]
    refine At.bind (p := fun r t => r = .ok (.ok es) ∧ ∃ src dest, (io.cursor src dest).recorded (ordinaryRows frames) t) ?_ ?_
    · apply at_catch _ _
      unfold IO.FS.withTempFile
      apply (io.spool.create [] s ((io.spool.empty s).mpr hs)).bind
      intro src u hsrc
      refine at_finally (p := fun r t => r = .ok (.ok es) ∧
        ∃ dest, (io.cursor src dest).recorded (ordinaryRows frames) t) ?_ ?_
      · apply (io.spool.create [src] u hsrc).bind
        intro dest v hdest
        refine at_finally (p := fun r t => r = .ok (.ok es) ∧
          (io.cursor src dest).recorded (ordinaryRows frames) t) ?_ ?_
        · apply (capture (stage_complete w
            (io.spool.putStr src [dest,src] (by simp)) (io.spool.flush src [dest,src] (by simp))
            requests hdest)).bind
          rintro staged t ⟨actual,stats,eq,ready⟩
          subst staged
          simp only [replies]
          change At (supervise (childCommand limits native _ src.2 dest.2) >>= _) t _
          apply (io.entered src dest t stats ⟨v,actual⟩ ready).bind
          intro out u ⟨eq,finished,opened⟩
          subst out
          apply opened.bind
          intro cursor u pos
          exact (ordinaryRead (io.cursor src dest) w cursor stats {} [] pos).weaken (fun _ _ h => by
            simpa only [List.reverse_nil,List.nil_append,ordinaryRows] using h)
        · intro result t h
          exact (io.closeReply src dest _ t h.2).weaken (fun _ _ read => ⟨h.1,⟨dest,read⟩⟩)
      · intro result t h
        obtain ⟨dest,recorded⟩ := h.2
        exact (io.closeRequest src dest _ t recorded).weaken (fun _ _ read => ⟨h.1,⟨src,dest,read⟩⟩)
    · intro result t ⟨eq,src,dest,recorded⟩
      subst result
      exact ((io.cursor src dest).read _ t recorded).bind (fun rows u h =>
        At.pure ⟨congrArg (fun r => Except.ok (es,r)) h.1,h.2⟩)

namespace ParallelSupply

open NU8ParallelWire NU8ParallelPool

@[no_expose] def written (dir : System.FilePath) (slot : Nat) (text : String) : DiskPacket :=
  .ok ⟨dir / toString slot,text.utf8ByteSize⟩

@[no_expose] def fileEntry (dir : System.FilePath) (x : LazySend × Nat) (raw : String) : Entry DiskPacket :=
  { NU8ParallelWire.entry x.1.packet (.ok raw) with
    value := written dir x.2 raw
    observation := Json.mkObj [("diagnosticsOmitted",Json.str "spooled-record")] }

/-- One launched worker has its own spool and file-write availability. The
    ownership transferred to the pool is one sealed ordered response file. -/
theorem store_complete {live disk limits native dir x raw}
    (worker : Child live disk limits native (line x.1.packet) raw)
    (request : permits limits.requestBytes (line x.1.packet).utf8ByteSize = true)
    (reply : raw.utf8ByteSize ≤ processCapacity limits (line x.1.packet))
    (write : Live live (IO.FS.writeFile (dir / toString x.2) raw)) :
    Service live (store dir limits native x) (fileEntry dir x raw) := by
  intro s hs
  unfold store fetch
  simp only [io_bind_assoc,io_pure_bind]
  change At (process limits native (line x.1.packet) >>= _) s _
  apply (process_complete worker request reply s hs).bind
  intro result t ⟨eq,ht⟩
  subst result
  simp only [NU8ParallelWire.entry]
  exact (write t ht).bind (fun _ _ h => At.pure ⟨rfl,h⟩)

private theorem fullCut {cap} {entries : List (Entry β)} (old : Cut β)
    (clear : old.closed = false) (success : old.raised = false)
    (continues : ∀ row ∈ entries, row.stop = false)
    (within : permits cap (old.bytes + (entries.map (·.retainedBytes)).sum) = true) :
    (entries.map Except.ok |>.foldl (push cap) old) =
      { values := (entries.map (·.value)).reverse ++ old.values,
        bytes := old.bytes + (entries.map (·.retainedBytes)).sum, closed := false, raised := false } := by
  induction entries generalizing old with
  | nil => cases old; simp_all
  | cons e es ih =>
    have step := permits_mono within (show old.bytes + e.retainedBytes ≤
        old.bytes + (List.map Entry.retainedBytes (e::es)).sum by simp only [List.map_cons,List.sum_cons]; omega)
    have guard : ¬ (cap ≠ 0 ∧ old.bytes + e.retainedBytes > cap) := by
      intro over
      have fits : old.bytes + e.retainedBytes ≤ cap := by simpa [permits,over.1] using step
      omega
    have next : push cap old (.ok e) = { old with
        values := e.value :: old.values
        bytes := old.bytes + e.retainedBytes
        closed := false } := by
      simp only [push,clear,Bool.false_eq_true,↓reduceIte,continues e (by simp),guard,decide_false,Bool.false_or]
    simp only [List.map_cons,List.foldl_cons,next]
    rw [ih ({ old with values := e.value :: old.values, bytes := old.bytes + e.retainedBytes, closed := false } : Cut β)
      rfl success (fun x seen => continues x (by simp [seen]))]
    · simp [Nat.add_assoc,List.reverse_cons,List.append_assoc]
    · simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using within

/-- Controller correctness from the actual dedicated-worker launch/wait
    provenance. Every returned occurrence is supplied by its own expected
    worker IO row, not by an asserted successful dispatch or spool join. -/
theorem ordered_dispatch {dir pool limits native} {sends : List LazySend} {raw : List String} {out s t}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (take : dispatch dir pool limits native sends s = .ok out t)
    (length : raw.length = sends.length)
    (workerRows : ∀ (i : Nat) j text r, sends.zipIdx[i]? = some j → raw[i]? = some text →
      Emitted (store dir limits native) j r → r = .ok (fileEntry dir j text))
    (funded : permits limits.outputBytes (raw.map String.utf8ByteSize).sum = true) :
    out = .ok ((raw.zipIdx).map fun (text,i) => written dir i text) := by
  unfold dispatch at take
  obtain ⟨received,ledger⟩ := run_produces handles positive take
  let entries := (sends.zipIdx.zip raw).map (fun (j,text) => fileEntry dir j text)
  have size : entries.length = sends.length := by simp [entries,length]
  have atEntry : ∀ i, ∀ h : i < entries.length, entries[i] =
      fileEntry dir (sends.zipIdx[i]'(by simpa [size] using h)) (raw[i]'(by simpa [size,length] using h)) := by
    intro i hi
    simp [entries]
  have values : received = (entries.take received.length).map Except.ok := by
    apply List.ext_getElem
    · simp [size,show received.length ≤ sends.length from by simpa using ledger.size]
    · intro i hl hr
      have hEntries : i < entries.length := by simpa only [size] using hl.trans_le (by simpa using ledger.size)
      have found := List.getElem?_eq_getElem hl
      obtain ⟨j,job,source⟩ := ledger.slot i received[i] found
      have hin : i < raw.length := by simpa [length,size] using hEntries
      have ran := workerRows i j raw[i] received[i] job (List.getElem?_eq_getElem hin) source
      have hj := (List.getElem?_eq_getElem (show i < sends.zipIdx.length by simpa [size] using hEntries)).symm.trans job
      simp only [Option.some.injEq] at hj
      simpa only [List.getElem_map,List.getElem_take,atEntry i hEntries,hj] using ran
  have widths : entries.map (·.retainedBytes) = raw.map String.utf8ByteSize := by
    apply List.ext_getElem
    · simp [size,length]
    · intro i hl hr
      simp only [List.getElem_map]
      rw [atEntry]
      rfl
  have fits (k : Nat) : permits limits.outputBytes
      (0 + ((entries.take k).map (·.retainedBytes)).sum) = true := by
    apply permits_mono funded
    rw [← widths,List.map_take]
    simp only [Nat.zero_add]
    have split := congrArg List.sum (List.take_append_drop k (entries.map (·.retainedBytes)))
    simp only [List.sum_append] at split
    omega
  have noStop : ∀ row ∈ entries, row.stop = false := by
    intro row seen
    simp only [entries,List.mem_map] at seen
    obtain ⟨⟨j,text⟩,_,rfl⟩ := seen
    rfl
  have folded := fullCut (cap := limits.outputBytes) (entries := entries.take received.length)
    {} rfl rfl (fun row seen => noStop row (List.mem_of_mem_take seen)) (fits _)
  have all : received.length = sends.length := by
    rcases ledger.drained with full | closed
    · simpa using full
    · rw [values,folded] at closed
      cases closed
  have stored : entries.map (·.value) = raw.zipIdx.map fun (text,i) => written dir i text := by
    apply List.ext_getElem
    · simp [size,length]
    · intro i l r
      simp only [List.getElem_map]
      rw [atEntry]
      simp [fileEntry,List.getElem_zipIdx]
  rw [ledger.result,values,folded,all,← size,List.take_length]
  simp [stored]

/-- Reachability of a single worker, not a simultaneous promise about
    unrelated workers. The launched invocation owns its private spool and
    the controller-assigned destination. -/
structure WorkerAt (limits : Limits) (native : String) (dir : System.FilePath)
    (job : LazySend × Nat) (text : String) (world : World) where
  live : World → Prop
  spool : Spool live
  entered : live world
  child : Child live spool limits native (line job.1.packet) text
  store : Live live (IO.FS.writeFile (dir / toString job.2) text)
  reply : text.utf8ByteSize ≤ processCapacity limits (line job.1.packet)

/-- Primitive availability for one actual bounded wave family. Its returned
     world is preserved by the liveness law; ordered census, absence of an
     early cut, and exact files are all proved by the real reducer. -/
structure WaveFiles (live : World → Prop) (pool : Pool) (limits : Limits) (native : String)
    (sends : List LazySend) (raw : List String) where
  owns : System.FilePath → World → Prop
  created : ∀ s, live s → At IO.FS.createTempDir s (fun dir t => owns dir t)
  retire : ∀ dir s, owns dir s → At (IO.FS.removeDirAll dir) s (fun _ t => live t)
  markBefore : ∀ site ∈ (["transparent-checked","shielded-encoded"] : List String), Live live (pool.mark site)
  markIn : ∀ dir site, site ∈ (["transparent-checked","shielded-encoded","shielded-joined"] : List String) →
    Live (owns dir) (pool.mark site)
  controller : ∀ dir out s t, dispatch dir pool limits native sends s = .ok out t →
    owns dir s → owns dir t
  handles : Handles
  positive : 0 < pool.plan.owner.limits.workers
  entry : ∀ dir s out t,
    dispatch dir pool limits native sends s = .ok out t → owns dir s →
    ∀ (i : Nat) job text row,
      sends.zipIdx[i]? = some job → raw[i]? = some text →
      Emitted (store dir limits native) job row →
      ∃ worker finish,
        store dir limits native job worker = (match row with
          | .ok e => .ok e finish
          | .error e => .error e finish) ∧ Nonempty (WorkerAt limits native dir job text worker)

private theorem controllerReturns (dir : System.FilePath) (pool : Pool) (limits : Limits)
    (native : String) (sends : List LazySend) (s : World) :
    ∃ out t, dispatch dir pool limits native sends s = .ok out t := by
  unfold dispatch NU8ParallelPool.run
  cases workers : pool.plan.owner.limits.workers with
  | zero => exact ⟨_,_,rfl⟩
  | succ extra =>
    let d := driver pool "shielded" (fun x : LazySend × Nat => x.1.site) (store dir limits native) limits.outputBytes
    cases actual : NU8ParallelDispatch.run d extra 0 sends.zipIdx {} s with
    | mk cut t =>
      refine ⟨finish cut,t,?_⟩
      change (match NU8ParallelDispatch.run d extra 0 sends.zipIdx {} s with
        | ⟨value,world⟩ => EST.Out.ok (finish value) world) = _
      rw [actual]

private theorem dispatch_complete {live pool limits native sends raw}
    (io : WaveFiles live pool limits native sends raw) (length : raw.length = sends.length)
    (request : ∀ q ∈ sends.map LazySend.packet, permits limits.requestBytes (line q).utf8ByteSize = true)
    (funded : permits limits.outputBytes (raw.map String.utf8ByteSize).sum = true) (dir : System.FilePath) :
    Service (io.owns dir) (dispatch dir pool limits native sends)
      (.ok ((raw.zipIdx).map fun (text,i) => written dir i text)) := by
  intro s hs
  obtain ⟨out,t,ran⟩ := controllerReturns dir pool limits native sends s
  refine ⟨out,t,ran,ordered_dispatch io.handles io.positive ran length ?_ funded,io.controller dir out s t ran hs⟩
  intro i job text row jobAt textAt emitted
  obtain ⟨worker,finish,actual,⟨boundary⟩⟩ := io.entry dir s out t ran hs i job text row jobAt textAt emitted
  have source : sends[i]? = some job.1 := by
    simpa only [← List.getElem?_map,List.zipIdx_map_fst,Option.map_some] using congrArg (Option.map Prod.fst) jobAt
  have sent := request job.1.packet (List.mem_map_of_mem (List.mem_of_getElem? source))
  obtain ⟨out,v,produced,h,alive⟩ :=
    store_complete boundary.child sent boundary.reply boundary.store worker boundary.entered
  subst out
  cases row <;> simp_all

private theorem withDirectory {live pool limits native sends raw}
    (io : WaveFiles live pool limits native sends raw) (reject : α)
    (body : System.FilePath → IO α) (expected : α)
    (inside : ∀ dir, Service (io.owns dir) (body dir) expected) :
    Service live (withSpool reject body) expected := by
  intro s hs
  unfold withSpool IO.FS.withTempDir
  apply at_catch _ _
  apply (io.created s hs).bind
  intro dir t hx
  exact at_finally (inside dir t hx) (fun _ u h =>
    (io.retire dir u h.2).weaken (fun _ _ hl => ⟨h.1,hl⟩))

private abbrev CopyState := Option (Except Refusal Unit) × Nat

/-- Each opened packet is owned; every intermediate read returns a real
    nonempty slice bounded by the current remaining count on that file. -/
structure CopyFiles (live : World → Prop) (out : IO.FS.Handle) (packets : List DiskPacket) where
  reading : IO.FS.Handle → Nat → World → Prop
  opened : ∀ file, .ok file ∈ packets → ∀ s, live s →
    At (IO.FS.Handle.mk file.path .read) s (fun h t => reading h file.bytes t)
  chunk : ∀ h n s, 0 < n → reading h n s →
    At (h.read (min n NU8Framing.chunkBytes.toNat).toUSize) s (fun bytes t =>
      0 < bytes.size ∧ bytes.size ≤ n ∧
        At (out.write bytes) t (fun _ u => reading h (n-bytes.size) u))
  eof : ∀ h s, reading h 0 s → At (h.read 1) s (fun bytes t => bytes.isEmpty = true ∧ live t)
  flush : Live live out.flush

private theorem copyLoop {live out packets} (io : CopyFiles live out packets) (file : StoredPacket)
    (h seen) (opened : io.reading h file.bytes seen) :
    At (forIn ({} : Lean.Loop) ((none,file.bytes) : CopyState) (fun _ old => do
      let remaining := old.2
      if remaining != 0 then
        let bytes ← h.read (min remaining NU8Framing.chunkBytes.toNat).toUSize
        if bytes.isEmpty then return .done (some (.error .limit),remaining)
        out.write bytes
        return .yield (none,remaining-bytes.size)
      else return .done (none,remaining))) seen (fun r t => r = (none,0) ∧ io.reading h 0 t) := by
  let body : Unit → CopyState → IO (ForInStep CopyState) := fun _ old => do
    let remaining := old.2
    if remaining != 0 then
      let bytes ← h.read (min remaining NU8Framing.chunkBytes.toNat).toUSize
      if bytes.isEmpty then return .done (some (.error .limit),remaining)
      out.write bytes
      return .yield (none,remaining-bytes.size)
    else return .done (none,remaining)
  let result := fun (r : CopyState) t => r = (none,0) ∧ io.reading h 0 t
  change At (Lean.Loop.forIn {} (none,file.bytes) body) seen result
  generalize file.bytes = n at opened ⊢
  induction n using Nat.strongRecOn generalizing seen with
  | ind n ih =>
    rw [Lean.Loop.forIn,repeatM.Internal.eq_of_monadTail,repeatM.body]
    cases n with
    | zero => exact At.pure ⟨rfl,opened⟩
    | succ k =>
      have nonzero : (k + 1 != 0) = true := by simp
      simp only [body,nonzero,↓reduceIte,io_bind_assoc]
      apply (io.chunk h (k+1) seen (Nat.zero_lt_succ k) opened).bind
      intro bytes t ⟨nonempty,enough,write⟩
      have present : bytes.isEmpty = false := by
        cases bytes with
        | mk data =>
          change 0 < data.size at nonempty
          simpa [ByteArray.isEmpty] using (show data ≠ #[] from fun h => by simp [h] at nonempty)
      simp only [present,Bool.false_eq_true,↓reduceIte,io_bind_assoc]
      apply write.bind
      intro _ u hu
      exact ih (k+1-bytes.size) (by omega) u hu

private theorem copyAll {live} {limits : Limits} {packets : List DiskPacket}
    {body : DiskPacket → CopyState → IO (ForInStep CopyState)}
    (step : ∀ f, .ok f ∈ packets → ∀ used, permits limits.outputBytes (used + f.bytes) = true →
      Service live (body (.ok f) (none,used)) (.yield (none,used+f.bytes)))
    (files : List StoredPacket) (mapped : ∀ f ∈ files, .ok f ∈ packets)
    (used : Nat) (fit : permits limits.outputBytes (used + (files.map (·.bytes)).sum) = true) :
    Service live (forIn (files.map Except.ok) (none,used) body) (none,used + (files.map (·.bytes)).sum) := by
  induction files generalizing used with
  | nil =>
    intro s hs
    rw [List.map_nil,List.forIn_nil]
    exact At.pure ⟨by simp,hs⟩
  | cons file files ih =>
    intro s hs
    have head : permits limits.outputBytes (used + file.bytes) = true := by
      apply permits_mono fit
      simp only [List.map_cons,List.sum_cons]
      omega
    rw [List.map_cons,List.forIn_cons]
    apply (step file (mapped file (by simp)) used head s hs).bind
    intro advanced t ⟨eq,ht⟩
    subst advanced
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using
      ih (fun f mem => mapped f (List.mem_cons_of_mem _ mem)) (used+file.bytes)
        (by simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using fit) t ht

private theorem copy_complete {live} {limits : Limits} {out} {files : List StoredPacket}
    (io : CopyFiles live out (files.map Except.ok))
    (fit : permits limits.outputBytes (files.map (·.bytes)).sum = true) :
    Service live (copyPackets limits (files.map Except.ok) out) (.ok ()) := by
  intro s hs
  unfold copyPackets
  refine (copyAll (limits := limits) (packets := files.map Except.ok) ?_ files (fun f h => List.mem_map_of_mem h)
    0 (by simpa using fit) s hs).bind ?_
  · intro f member used enough t ht
    simp only [io_pure_bind,enough,↓reduceIte]
    apply (io.opened f member t ht).bind
    intro h u opened
    apply (copyLoop io f h u opened).bind
    intro r v ⟨eq,read⟩
    subst r
    apply (io.eof h v read).bind
    intro bytes w ⟨empty,keep⟩
    simp only [empty,↓reduceIte]
    exact At.pure ⟨rfl,keep⟩
  · intro advanced t ⟨eq,ht⟩
    subst advanced
    exact (io.flush t ht).bind (fun _ _ h => At.pure ⟨rfl,h⟩)

@[no_expose] def storedPaths (dir : System.FilePath) (raw : List String) : List StoredPacket :=
  raw.zipIdx.map fun (text,i) => ⟨dir / toString i,text.utf8ByteSize⟩

private theorem written_paths (dir : System.FilePath) (raw : List String) :
    (raw.zipIdx.map fun (text,i) => written dir i text) = (storedPaths dir raw).map Except.ok := by
  simp only [storedPaths,List.map_map]
  apply List.map_congr_left
  rintro ⟨text,i⟩ _
  rfl

private theorem path_bytes (dir : System.FilePath) (raw : List String) :
    ((storedPaths dir raw).map (·.bytes)) = raw.map String.utf8ByteSize := by
  simp only [storedPaths,List.map_map]
  apply List.ext_getElem
  · simp
  · intro i l r
    simp [List.getElem_zipIdx]

/-- Ordinary parallel merge owns only its extra temporary stream and the
    sealed source files active in the actual wave scope. -/
structure MergedCursor (live : World → Prop) (limits : Limits) (dir : System.FilePath)
    (trace : IO.Ref (List Json)) (raw : List String) (frames : List (Json × Json)) where
  spool : Spool live
  io : ∀ file : SpoolFile, CopyFiles (spool.state [file]) file.1 (storedPaths dir raw |>.map Except.ok)
  cursor : SpoolFile → CursorSupply live limits trace
  openMerged : ∀ (file : SpoolFile) s, spool.state [file] s →
    (∃ start, copyPackets limits ((storedPaths dir raw).map Except.ok) file.1 start = .ok (.ok ()) s) →
    At (Cursor.openFile file.2) s (fun c t => (cursor file).position c frames t)
  retire : ∀ (file : SpoolFile) rows s, (cursor file).recorded rows s →
    At (IO.FS.removeFile file.2) s (fun _ t => (cursor file).recorded rows t)

private theorem ordinaryJoin {live limits dir trace raw frames es sends}
    (io : MergedCursor live limits dir trace raw frames)
    (w : OrdinaryRows (Except.ok ∘ LazySend.packet) decodeEvidence sends frames es)
    (fit : permits limits.outputBytes (raw.map String.utf8ByteSize).sum = true) :
    Service live (show IO (Except String (List MixedShielded.Evidence × List Json)) from do
      match ← readSpool limits sends (raw.zipIdx.map fun (text,i) => written dir i text) trace decodeEvidence with
      | .error reason => return .error (frameStatus reason.detail)
      | .ok (.error e) => return .error (decodeStatus e)
      | .ok (.ok rows) => return .ok (rows,← trace.get)) (.ok (es,ordinaryRows frames)) := by
  intro s hs
  rw [written_paths]
  unfold readSpool readFileWith IO.FS.withTempFile
  refine At.bind (p := fun r t => r = .ok (.ok es) ∧ ∃ f, (io.cursor f).recorded (ordinaryRows frames) t) ?_ ?_
  · apply (io.spool.create [] s ((io.spool.empty s).mpr hs)).bind
    intro file u created
    refine at_finally (p := fun r t => r = .ok (.ok es) ∧ (io.cursor file).recorded (ordinaryRows frames) t) ?_ ?_
    · have available : permits limits.outputBytes ((storedPaths dir raw).map (·.bytes)).sum = true := by
        simpa only [path_bytes] using fit
      apply (capture (copy_complete (io.io file) available u created)).bind
      intro copied v ⟨actual,eq,ready⟩
      subst copied
      apply (io.openMerged file v ready ⟨u,actual⟩).bind
      intro opened t pos
      exact (ordinaryRead (io.cursor file) w opened {} {} [] pos).weaken (fun _ _ h => by
        simpa only [List.reverse_nil,List.nil_append,ordinaryRows] using h)
    · intro result t h
      exact (io.retire file _ t h.2).weaken (fun _ _ read => ⟨h.1,⟨file,read⟩⟩)
  · intro r t ⟨eq,file,recorded⟩
    subst r
    exact ((io.cursor file).read _ t recorded).bind (fun _ _ h =>
      At.pure ⟨congrArg (fun r => Except.ok (es,r)) h.1,h.2⟩)

end ParallelSupply

structure LocalGates (live : World → Prop) (session : Nat) (plan : MixedShielded.Plan) where
  sapling : Option (Zcash.Validation.Historical.SaplingGroth16.Keys × NU8LocalSapling.Trace)
  action : Option (NU8Acceptance.ActionCheck × NU8LocalAction.Observer)
  saplingWrite : ∀ keys trace, sapling = some (keys,trace) → ∀ f, Live live (trace.modify f : IO Unit)
  actionWrite : ∀ verify observer, action = some (verify,observer) → ∀ report, Live live (observer report)

def LocalGates.saplingGate (gates : LocalGates live session plan) : Option NU8LocalSapling.Gate :=
  gates.sapling.map fun (keys,trace) => NU8LocalSapling.check keys session plan trace

def LocalGates.actionGate (gates : LocalGates live session plan) : ActionGate :=
  gates.action.map fun (verify,report) =>
    (LocalActionCheck.covers,NU8LocalAction.check verify session plan report)

/-- Indexed supply for each slot produced by the selected schedule. Local
    rows are bound to their actual selected typed checkers and cannot be
    replaced by a native receipt carrying a successful flag. -/
inductive SelectedSources (live : World → Prop) (serial : Prop) (limits : Limits) (native : String)
    (observe : NU8RedJubjub.Observers) (gates : LocalGates live session plan) (compareSapling : Bool) :
    List NU8LocalSapling.Slot → List (Option String) → List MixedShielded.Evidence → Prop where
  | nil : SelectedSources live serial limits native observe gates compareSapling [] [] []
  | sapling {trace : NU8LocalSapling.Trace} : gates.sapling = some (keys,trace) → j.pool = .sapling →
      LocalSaplingCheck.run keys (LocalSaplingCheck.owner session plan.prepared i) j = .ok (some row) →
      SelectedSources live serial limits native observe gates compareSapling slots raw es →
      SelectedSources live serial limits native observe gates compareSapling
        (⟨j,i,none⟩ :: slots) (none :: raw) (.localSapling row :: es)
  | action : gates.action = some (verify,report) → j.pool ≠ .sapling →
      LocalActionCheck.run verify (LocalActionCheck.owner session plan.prepared i) j = .ok (some row) →
      SelectedSources live serial limits native observe gates compareSapling slots raw es →
      SelectedSources live serial limits native observe gates compareSapling
        (⟨j,i,none⟩ :: slots) (none :: raw) (.localAction row :: es)
  | native : WirePacket live serial limits native (emit ()) text row → selectedVerdict observe compareSapling i j row →
      SelectedSources live serial limits native observe gates compareSapling slots raw es →
      SelectedSources live serial limits native observe gates compareSapling
        (⟨j,i,some emit⟩ :: slots) (some text :: raw) (row :: es)

private theorem SelectedSources.assemble
    {gates : LocalGates live session plan} {serial limits native observe compareSapling slots raw es}
    (sources : SelectedSources live serial limits native observe gates compareSapling slots raw es) :
    SelectedRows live serial limits native observe gates.saplingGate gates.actionGate compareSapling slots raw es := by
  induction sources with
  | nil => exact .nil
  | sapling chosen pool verified _ ih =>
    refine .cons (.owned ?_ (localSapling (gates.saplingWrite _ _ chosen) verified)) ih
    simp [slotGate,LocalGates.saplingGate,pool,chosen]
  | @action verify report i j row slots raw es chosen pool verified _ ih =>
    refine .cons (.owned ?_ (localAction (gates.actionWrite _ _ chosen) verified)) ih
    have nonSapling : (j.pool == .sapling) = false := beq_eq_false_iff_ne.mpr pool
    simp [slotGate,LocalGates.actionGate,nonSapling,chosen]
  | native packet verified _ ih => exact .cons (.native packet verified) ih

private theorem SelectedSources.extent
    {gates : LocalGates live session plan} {serial limits native observe compareSapling slots raw es}
    (sources : SelectedSources live serial limits native observe gates compareSapling slots raw es) :
    (raw.filterMap id).length = (slots.filterMap (fun x => x.emit.map fun emit => (x.job,emit))).length ∧
      ((raw.filterMap id).map String.utf8ByteSize).sum ≤
        ((slots.filterMap NU8LocalSapling.Slot.packet).map Transport.replyBound).sum := by
  induction sources with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | sapling _ _ _ _ ih | action _ _ _ _ ih => exact ih
  | native packet _ _ ih =>
    exact ⟨congrArg (· + 1) ih.1,Nat.add_le_add (packet.width.trans (Nat.le_max_right _ _)) ih.2⟩

/-- The selected serial source/physical witnesses, with final rows fixed
    before any IO by the occurrence-ordered canonical reply inventories. -/
inductive SerialInputs (live : World → Prop) (limits : Limits) (native : String)
    (observe : NU8RedJubjub.Observers) (trace : IO.Ref (List Json)) (session : Nat)
    (plan : MixedShielded.Plan) (es : List MixedShielded.Evidence) (rows : List Json) (s : World) :
    Option (Zcash.Validation.Historical.SaplingGroth16.Keys × NU8LocalSapling.Trace) →
    Option (NU8Acceptance.ActionCheck × NU8LocalAction.Observer) → Bool → Type where
  | ordinary {frames : List (Json × Json)} : BulkSupply live limits native plan trace frames →
      ((MixedShielded.jobs plan).isEmpty = true → At trace.get s (fun rows t => rows = [] ∧ live t)) →
      OrdinaryRows (requestFor limits plan) decodeEvidence (MixedShielded.jobs plan) frames es →
      Transport.selectedSlots .ordinary session plan limits = .ok slots →
      Transport.MixedAdmission limits (Transport.selectedMixedExtent .ordinary session plan es) slots →
      rows = ordinaryRows frames →
      SerialInputs live limits native observe trace session plan es rows s none none false
  | compare : Observations live observe → (∀ ds, Live live (trace.set ds)) →
      (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits) = .ok jobs →
      Transport.MixedAdmission limits (Transport.selectedMixedExtent .compare session plan es)
        (jobs.map (some ∘ Prod.snd)) →
      Comparing live True limits native observe 0 jobs raw es → rows = compareRows {} jobs raw →
      SerialInputs live limits native observe trace session plan es rows s none none true
  | selected : (gates : LocalGates live session plan) →
      (gates.sapling.isSome || gates.action.isSome) = true →
      (gates.action = none → compareSapling = false) →
      Observations live observe → (∀ ds, Live live (trace.set ds)) →
      NU8LocalSapling.schedule session plan limits gates.saplingGate.isSome
        ((gates.actionGate.map Prod.fst).getD (fun _ => false)) = .ok slots →
      Transport.MixedAdmission limits
        (Transport.selectedMixedExtent (.selectedLocal gates.sapling.isSome gates.action.isSome) session plan es)
        (slots.map (·.emit)) →
      SelectedSources live True limits native observe gates compareSapling slots raw es →
      rows = selectedRows slots raw →
      SerialInputs live limits native observe trace session plan es rows s gates.sapling gates.action compareSapling

@[no_expose] def bundle (session : Nat) (pool : Option NU8ParallelPool.Pool) (observe : NU8RedJubjub.Observers)
    (sapling : Option (Zcash.Validation.Historical.SaplingGroth16.Keys × NU8LocalSapling.Trace))
    (action : Option (NU8Acceptance.ActionCheck × NU8LocalAction.Observer))
    (compares : Bool) (limits : Limits) (native : String) (plan : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : IO (Except Failure (List MixedShielded.Evidence × List Json)) :=
  match action with
  | some (verify,report) => NU8LocalSapling.runSelected session pool observe
      (sapling.map fun (keys,localTrace) => NU8LocalSapling.check keys session plan localTrace)
      (some (LocalActionCheck.covers,NU8LocalAction.check verify session plan report)) compares limits native plan trace
  | none => match sapling with
    | some (keys,localTrace) => NU8LocalSapling.run session pool observe keys localTrace limits native plan trace
    | none => NU8Acceptance.nativeBundles (if compares then NU8RedJubjub.run session pool observe
        else match pool with
          | none => runWithTrace
          | some shared => NU8ParallelWire.shielded shared) limits native plan trace

theorem serialBundle_complete {live limits native observe trace session plan es rows s sapling action compare}
    (inputs : SerialInputs live limits native observe trace session plan es rows s sapling action compare) (hs : live s) :
    At (bundle session none observe sapling action compare limits native plan trace) s
      (fun r t => r = .ok (es,rows) ∧ live t) := by
  cases inputs with
  | ordinary io fresh w selected funded eq =>
    subst rows
    have link := Except.ok.inj ((Transport.serialSelected_projection selected).symm.trans w.requests)
    simp only [bundle,NU8Acceptance.nativeBundles]
    apply (serial_ordinary io w link funded hs fresh).bind
    intro result t ⟨eq,ht⟩
    subst result
    exact At.pure ⟨rfl,ht⟩
  | compare observe write planned funded w eq =>
    subst rows
    simp only [bundle,NU8Acceptance.nativeBundles,↓reduceIte]
    apply (serial_compare observe write planned funded w s hs).bind
    intro result t ⟨eq,ht⟩
    subst result
    exact At.pure ⟨rfl,ht⟩
  | selected gates enabled compareMode observe write planned funded w eq =>
    subst rows
    have delivered := serial_selected observe write planned funded w.assemble s hs
    cases ha : gates.action with
    | some action =>
      rcases action with ⟨verify,report⟩
      simpa only [bundle,LocalGates.saplingGate,LocalGates.actionGate,ha,Option.map_some] using delivered
    | none =>
      cases hk : gates.sapling with
      | none => simp [ha,hk] at enabled
      | some key =>
        rcases key with ⟨keys,localTrace⟩
        have noCompare := compareMode ha
        subst compare
        simpa only [bundle,LocalGates.saplingGate,LocalGates.actionGate,ha,hk,Option.map_none,Option.map_some,
          NU8LocalSapling.run] using delivered


open ParallelSupply

private theorem parallelJoin {live pool limits native sends raw}
    (files : WaveFiles live pool limits native sends raw)
    (requests : ∀ q ∈ sends.map NU8ParallelWire.LazySend.packet,
      permits limits.requestBytes (line q).utf8ByteSize = true)
    (extent : ∀ _dir : System.FilePath, raw.length = sends.length ∧
      permits limits.outputBytes (raw.map String.utf8ByteSize).sum = true)
    (failure : α) (refusal : α) (combine : System.FilePath → List NU8ParallelWire.DiskPacket → IO α)
    (answer : α)
    (merge : ∀ dir, Service (files.owns dir)
      (combine dir (raw.zipIdx.map fun (text,i) => written dir i text)) answer) :
    Service live (NU8ParallelWire.withSpool failure fun dir => do
      pool.mark "transparent-checked"
      pool.mark "shielded-encoded"
      let out ← NU8ParallelWire.dispatch dir pool limits native sends
      pool.mark "shielded-joined"
      match out with
      | .error _ => return refusal
      | .ok r => combine dir r) answer := by
  apply withDirectory files
  intro dir s hs
  apply (files.markIn dir "transparent-checked" (by simp) s hs).bind
  intro _ t ht
  apply (files.markIn dir "shielded-encoded" (by simp) t ht).bind
  intro _ t ht
  obtain ⟨length,bytes⟩ := extent dir
  apply (dispatch_complete files length requests bytes dir t ht).bind
  intro result u ⟨eq,hu⟩
  subst result
  apply (files.markIn dir "shielded-joined" (by simp) u hu).bind
  intro _ v hv
  exact merge dir v hv

/-- All pooled routes use the independent source-order wave and the same
    comparison/local decoder as serial operation; ordinary native buffering
    has a bounded physical merge, followed by its typed streaming cursor. -/
inductive PooledInputs (live : World → Prop) (pool : NU8ParallelPool.Pool) (limits : Limits) (native : String)
    (observe : NU8RedJubjub.Observers) (trace : IO.Ref (List Json)) (session : Nat)
    (plan : MixedShielded.Plan) (es : List MixedShielded.Evidence) (rows : List Json) :
    Option (Zcash.Validation.Historical.SaplingGroth16.Keys × NU8LocalSapling.Trace) →
    Option (NU8Acceptance.ActionCheck × NU8LocalAction.Observer) → Bool → Type where
  | ordinary {frames : List (Json × Json)} :
      (wave : WaveFiles live pool limits native sends (ordinaryRaw frames)) →
      NU8ParallelWire.shieldedSends limits plan = .ok sends →
      Transport.MixedAdmission limits (Transport.selectedMixedExtent .ordinary session plan es)
        (sends.map (some ∘ Prod.snd)) →
      OrdinaryRows (Except.ok ∘ NU8ParallelWire.LazySend.packet) decodeEvidence sends frames es →
      (∀ dir, MergedCursor (wave.owns dir) limits dir trace (ordinaryRaw frames) frames) →
      rows = ordinaryRows frames →
      PooledInputs live pool limits native observe trace session plan es rows none none false
  | compare :
      (wave : WaveFiles live pool limits native sends raw) →
      (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits) = .ok sends →
      Transport.MixedAdmission limits (Transport.selectedMixedExtent .compare session plan es)
        (sends.map (some ∘ Prod.snd)) →
      (∀ dir, Observations (wave.owns dir) observe) →
      (∀ dir ds, Live (wave.owns dir) (trace.set ds)) →
      (∀ dir, Comparing (wave.owns dir) False limits native observe 0 sends raw es) →
      (∀ dir, DiskReads (wave.owns dir) raw (raw.zipIdx.map fun (text,i) => written dir i text)) →
      rows = compareRows {} sends raw →
      PooledInputs live pool limits native observe trace session plan es rows none none true
  | selected {sapling : Option (Zcash.Validation.Historical.SaplingGroth16.Keys × NU8LocalSapling.Trace)}
      {action : Option (NU8Acceptance.ActionCheck × NU8LocalAction.Observer)} :
      (wave : WaveFiles live pool limits native sends (raw.filterMap id)) →
      (gates : ∀ dir, LocalGates (wave.owns dir) session plan) →
      (∀ dir, (gates dir).sapling = sapling ∧ (gates dir).action = action) →
      (sapling.isSome || action.isSome) = true →
      (action = none → compareSapling = false) →
      (∀ dir, Observations (wave.owns dir) observe) →
      (∀ dir ds, Live (wave.owns dir) (trace.set ds)) →
      NU8LocalSapling.schedule session plan limits sapling.isSome (Transport.localCovers action.isSome) = .ok slots →
      sends = slots.filterMap (fun x => x.emit.map fun emit => (x.job,emit)) →
      Transport.MixedAdmission limits
        (Transport.selectedMixedExtent (.selectedLocal sapling.isSome action.isSome) session plan es)
        (slots.map (·.emit)) →
      (∀ dir, SelectedSources (wave.owns dir) False limits native observe (gates dir) compareSapling slots raw es) →
      (∀ dir, DiskReads (wave.owns dir) (raw.filterMap id)
        ((raw.filterMap id).zipIdx.map fun (text,i) => written dir i text)) →
      rows = selectedRows slots raw →
      PooledInputs live pool limits native observe trace session plan es rows sapling action compareSapling

theorem pooledBundle_complete {live pool limits native observe trace session plan es rows sapling action compare}
    (inputs : PooledInputs live pool limits native observe trace session plan es rows sapling action compare) :
    Service live (bundle session (some pool) observe sapling action compare limits native plan trace) (.ok (es,rows)) := by
  cases inputs with
  | @ordinary sends frames wave schedule funded source merged eq =>
    subst rows
    obtain ⟨guard,ready⟩ := sends_admit funded
    obtain ⟨count,bytes⟩ := source.extent
    have fit := permits_mono guard.2 bytes
    have exactRun : Service live (NU8ParallelWire.shielded pool limits native plan trace) (.ok (es,ordinaryRows frames)) := by
      intro s hs
      unfold NU8ParallelWire.shielded
      apply (wave.markBefore "transparent-checked" (by simp) s hs).bind
      intro _ t ht
      simp only [schedule,ready,↓reduceIte]
      apply (wave.markBefore "shielded-encoded" (by simp) t ht).bind
      intro _ u hu
      refine withDirectory wave _ _ _ (fun dir entered hentered => ?_) u hu
      unfold NU8ParallelWire.shieldedIn
      apply (dispatch_complete wave count (fun q mem => (guard.1 q mem).1) fit dir entered hentered).bind
      intro result v ⟨eq,hv⟩
      subst result
      apply (wave.markIn dir "shielded-joined" (by simp) v hv).bind
      intro _ w hw
      exact ordinaryJoin (merged dir) source fit w hw
    intro s hs
    simp only [bundle,NU8Acceptance.nativeBundles]
    apply (exactRun s hs).bind
    intro r t ⟨eq,ht⟩
    subst r
    exact At.pure ⟨rfl,ht⟩
  | compare wave schedule funded observers write compareRows reads eq =>
    subst rows
    obtain ⟨guards,admit⟩ := sends_admit funded
    have run := parallelJoin wave (fun q mem => (guards.1 q mem).1) (fun dir =>
      let h := (compareRows dir).extent
      ⟨h.1,permits_mono guards.2 h.2⟩) (.error "limit") (.error "operational")
      (fun _ packets => NU8RedJubjub.join limits native observe trace 0 0 {} (some packets) _) _
      (fun dir => by
        exact compareJoin (observers dir) (write dir) (compareRows dir) guards.1 0 (by simpa using guards.2) {} (.parallel (reads dir)))
    intro s hs
    simp only [bundle,NU8Acceptance.nativeBundles,↓reduceIte,NU8RedJubjub.run,schedule,admit]
    apply (run s hs).bind
    intro r t ⟨eq,ht⟩
    subst r
    exact At.pure ⟨rfl,ht⟩
  | @selected sends compare slots raw sapling action wave gates gatesEq enabled cmp observers write schedule
      sendsEq funded selected reads eq =>
    subst rows sends
    let localSapling := sapling.map fun (keys,localTrace) => NU8LocalSapling.check keys session plan localTrace
    let localAction := action.map fun (verify,observer) =>
      (LocalActionCheck.covers,NU8LocalAction.check verify session plan observer)
    have witnessGates (dir : System.FilePath) :
        (gates dir).saplingGate = localSapling ∧ (gates dir).actionGate = localAction := by
      simp only [localSapling,localAction,LocalGates.saplingGate,LocalGates.actionGate,(gatesEq dir).1,(gatesEq dir).2, and_self]
    have schedule' : NU8LocalSapling.schedule session plan limits localSapling.isSome
        ((localAction.map Prod.fst).getD (fun _ => false)) = .ok slots := by
      have saplingPresence : localSapling.isSome = sapling.isSome := by cases sapling <;> rfl
      have actionCoverage :
          (localAction.map Prod.fst).getD (fun _ => false) = Transport.localCovers action.isSome := by
        funext job
        cases action <;> rfl
      rw [saplingPresence,actionCoverage]
      exact schedule
    have guards := guards_total funded
    rw [selected_packets] at guards
    have admitted := funded.guards.1
    rw [NU8ParallelWire.admitFrom_eq,selected_packets,← NU8ParallelWire.admitFrom_eq] at admitted
    have samePackets :
        ((slots.filterMap (fun x => x.emit.map fun emit => (x.job,emit))).map NU8ParallelWire.LazySend.packet) =
          slots.filterMap NU8LocalSapling.Slot.packet := by
      rw [List.map_filterMap]
      refine List.filterMap_congr rfl ?_
      intro slot _
      rcases slot with ⟨_,_,emit⟩
      cases emit <;> rfl
    have requests : ∀ q ∈ ((slots.filterMap (fun x => x.emit.map fun emit => (x.job,emit))).map
        NU8ParallelWire.LazySend.packet), permits limits.requestBytes (line q).utf8ByteSize = true := by
      rw [samePackets]
      exact fun q mem => (guards.1 q mem).1
    have run := parallelJoin wave requests (fun dir =>
      let h := (selected dir).extent
      ⟨h.1,permits_mono guards.2 h.2⟩) (.error NU8ParallelWire.spoolFailure)
      (.error NU8ParallelWire.spoolFailure)
      (fun _ packets => NU8LocalSapling.joinSelected observe localSapling localAction compare limits native trace slots (some packets)) _
      (fun dir => by
        have deliver := joinSelected (observers dir) (write dir) (selected dir).assemble guards (.parallel (reads dir))
        simpa only [(witnessGates dir).1,(witnessGates dir).2,selectedRows] using deliver)
    have selectedMode : Service live (NU8LocalSapling.runSelected session (some pool) observe
        localSapling localAction compare limits native plan trace) (.ok (es,selectedRows slots raw)) := by
      simp only [NU8LocalSapling.runSelected,schedule',NU8ParallelWire.withAdmittedRequests,admitted,
        ↓reduceIte,NU8ParallelWire.withShieldedSpool]
      exact run
    cases ha : action with
    | some action =>
      rcases action with ⟨verify,report⟩
      simpa only [bundle,localSapling,localAction,ha,Option.map_some] using selectedMode
    | none =>
      cases hk : sapling with
      | none => simp [ha,hk] at enabled
      | some pair =>
        obtain ⟨keys,trace⟩ := pair
        have noCompare := cmp ha
        subst compare
        simpa only [bundle,NU8LocalSapling.run,localSapling,localAction,ha,hk,Option.map_none,Option.map_some] using selectedMode

@[no_expose] def selectsSapling (a : NU8AttemptCapacity.Setup) (p : NU8Acceptance.Providers) :=
  p.localSapling.map fun keys => (keys,a.localSapling)

@[no_expose] def selectsAction (a : NU8AttemptCapacity.Setup) (check : NU8AttemptCapacity.Action) :=
  check.map fun verify => (verify,NU8Acceptance.actionObserver a.log)

@[no_expose] def comparesAt (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action) :=
  if check.isNone && p.localSapling.isSome then false else p.localRedJubjub

/-- Inputs at the exact reached collection boundary. In particular neither
    mode is priced using a future reference read or using the production
    defaults in place of `BundleAt`'s already-captured mutable limits. -/
structure Inputs (live : World → Prop) (a : NU8AttemptCapacity.Setup) (p : NU8Acceptance.Providers)
    (check : NU8AttemptCapacity.Action) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (r : Answers) (entry : World) (coins : Report.Document) (scripts : NU8Transparent.Collected)
    (rows : List Json) where
  serial : ∀ limits trace s, NU8AttemptCapacity.BundleAt a p check session c plan entry none coins scripts limits trace s →
    live s → SerialInputs live limits p.shielded (a.observers p check) trace session plan r.shielded rows
      s (selectsSapling a p) (selectsAction a check) (comparesAt p check)
  pooled : ∀ pool limits trace s, NU8AttemptCapacity.BundleAt a p check session c plan entry (some pool) coins scripts limits trace s →
    live s → PooledInputs live pool limits p.shielded (a.observers p check) trace session plan r.shielded rows
      (selectsSapling a p) (selectsAction a check) (comparesAt p check)

private theorem bundles_eq (a : NU8AttemptCapacity.Setup) (p : NU8Acceptance.Providers) (check : NU8AttemptCapacity.Action)
    session pool limits plan trace :
    a.bundles p check session pool limits plan trace =
      bundle session pool (a.observers p check) (selectsSapling a p) (selectsAction a check)
        (comparesAt p check) limits p.shielded plan trace := by
  cases check <;> cases hs : p.localSapling <;> cases pool <;>
    simp only [NU8AttemptCapacity.Setup.bundles,NU8AttemptCapacity.Setup.engines,bundle,selectsSapling,selectsAction,comparesAt,
      hs,Option.map_none,Option.map_some,Option.isNone,Option.isSome,Bool.and_true,Bool.and_false,↓reduceIte,
      Bool.false_eq_true]

theorem delivery {live a p check session c plan r entry coins scripts rows}
    (inputs : Inputs live a p check session c plan r entry coins scripts rows) :
    ∀ pool limits trace s, NU8AttemptCapacity.BundleAt a p check session c plan entry pool coins scripts limits trace s →
    live s → At (a.bundles p check session pool limits plan trace) s
      (fun out t => out = .ok (r.shielded,rows) ∧ live t) := by
  intro pool limits trace s reached hs
  rw [bundles_eq]
  cases pool with
  | none => exact serialBundle_complete (inputs.serial limits trace s reached hs) hs
  | some p => exact pooledBundle_complete (inputs.pooled p limits trace s reached hs) s hs

end Zcash.Runtime.NU8BundleSupply
