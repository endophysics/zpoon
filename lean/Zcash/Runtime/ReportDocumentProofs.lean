module

public import Zcash.Runtime.ReportRefinementMeasured
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.ReportRefinementMeasured
import all Zcash.Runtime.ReportRefinementTrace
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.ReportRefinement
open Lean Report

/-- The suffix is untouched by this producer. The same leaf can therefore
serve in an object, the measured emitter, or the byte-counting spool. -/
def FragmentLaw (cursor : World → List ByteArray → Prop)
    (body : Document) (fragments : List ByteArray) : Prop :=
  ∀ s suffix, LockedFragmentsAt body fragments (fun t rest => cursor t (rest ++ suffix)) s

namespace FragmentLaw

theorem text (cursor) (str : String) : FragmentLaw cursor (Report.text str) [str.toUTF8] :=
  fun s suffix => LockedFragmentsAt.text str (fun w rest => cursor w (rest ++ suffix)) s

theorem nil (cursor) : FragmentLaw cursor (fun _ => pure ()) [] := by
  intro s suffix write reached _
  exact ⟨s,rfl,reached⟩

theorem append {cursor left right a b} (l : FragmentLaw cursor left a)
    (r : FragmentLaw cursor right b) :
    FragmentLaw cursor (fun write => left write >>= fun _ => right write) (a ++ b) := by
  intro s suffix
  apply LockedFragmentsAt.append
  · simpa only [List.append_assoc] using l s (b ++ suffix)
  · intro t _
    exact r t suffix

theorem acquire {cursor : World → List ByteArray → Prop} {act : IO α} {a : α} {rest : α → Document}
    {fragments}
    (get : ∀ s suffix, cursor s (fragments ++ suffix) →
      ∃ t, act s = .ok a t ∧ cursor t (fragments ++ suffix))
    (next : FragmentLaw cursor (rest a) fragments) :
    FragmentLaw cursor (fun write => act >>= fun x => rest x write) fragments := by
  intro s suffix write reached step
  obtain ⟨u,ran,ready⟩ := get s suffix reached
  obtain ⟨t,more,done⟩ := next u suffix write ready step
  exact ⟨t,by simp only [bindIO_apply,ran,more],done⟩

theorem locked {cursor body fragments} (law : FragmentLaw cursor body fragments) (s : World) :
    LockedFragmentsAt body fragments cursor s := by
  simpa only [List.append_nil] using law s []

end FragmentLaw

/-- Byte extent of the actual callback trace. Neither the proof nor the
count-only runtime needs a reconstructed JSON string. -/
def fragmentBytes : List ByteArray → Nat
  | [] => 0
  | f :: fs => f.size + fragmentBytes fs

/-- The byte-counting world for the spool and the fragment-position world
for serialization are the same world, with different ghost indices. -/
def appendCursor (cursor : World → Nat → Prop) (prefixBytes : Nat)
    (fragments : List ByteArray) : World → List ByteArray → Prop :=
  fun s rest => fragmentBytes rest ≤ fragmentBytes fragments ∧
    cursor s (prefixBytes + (fragmentBytes fragments - fragmentBytes rest))

theorem FragmentLaw.documentAppend {cursor prior body fragments}
    (law : FragmentLaw (appendCursor cursor prior fragments) body fragments) (s : World) :
    DocumentAppend body cursor s prior (fragmentBytes fragments) := by
  intro write reached primitive
  have start : appendCursor cursor prior fragments s fragments :=
    ⟨Nat.le_refl _,by simpa only [Nat.sub_self,Nat.add_zero] using reached⟩
  obtain ⟨t,ran,done⟩ := law.locked s write start (fun w f tail seen => by
    obtain ⟨fit,ready⟩ := seen
    simp only [fragmentBytes] at fit ready
    obtain ⟨u,wrote,next⟩ := primitive w _ f ready (by omega)
    exact ⟨u,wrote,⟨by omega,by
      have index : prior + (fragmentBytes fragments - fragmentBytes tail) =
          prior + (fragmentBytes fragments - (f.size + fragmentBytes tail)) + f.size := by omega
      exact index ▸ next⟩⟩)
  exact ⟨t,ran,by simpa only [appendCursor,fragmentBytes,Nat.sub_zero] using done.2⟩

/-- Names and documents are indexed by the exact production field list.
Only the value serializers are leaves; every delimiter, field name, and
their relative position are derived from `Report.object` itself. -/
inductive ObjectTrace : List (String × Document) → Type
  | nil : ObjectTrace []
  | cons {name : String} {doc : Document} {fields : List (String × Document)}
      (shortName : name.utf8ByteSize ≤ 256) (value : List ByteArray) (tail : ObjectTrace fields) :
      ObjectTrace ((name, doc) :: fields)

namespace ObjectTrace

def entries : {fields : List (String × Document)} → ObjectTrace fields → Bool → List ByteArray
  | _, .nil, _ => []
  | _, @cons name _ _ _ frags rest, first =>
    (if first then [] else [",".toUTF8]) ++ (Json.str name).compress.toUTF8 :: ":".toUTF8 ::
      (frags ++ rest.entries false)

def fragments (trace : ObjectTrace fields) : List ByteArray :=
  "{".toUTF8 :: (trace.entries true ++ ["}".toUTF8])

def LeavesWith (fieldLaw : String → Document → List ByteArray → Prop) :
    {fields : List (String × Document)} → ObjectTrace fields → Prop
  | _, .nil => True
  | _, @cons name doc _ _ frags rest => fieldLaw name doc frags ∧ LeavesWith fieldLaw rest

def Leaves (cursor : World → List ByteArray → Prop) (trace : ObjectTrace fields) : Prop :=
  trace.LeavesWith (fun _ => FragmentLaw cursor)

theorem LeavesWith.serialize {cursor : World → List ByteArray → Prop}
    {fieldLaw : String → Document → List ByteArray → Prop} {trace : ObjectTrace fields}
    (laws : trace.LeavesWith fieldLaw)
    (serialize : ∀ name doc fragments, fieldLaw name doc fragments → FragmentLaw cursor doc fragments) :
    trace.Leaves cursor := by
  induction trace with
  | nil => trivial
  | cons _ _ _ ih => exact ⟨serialize _ _ _ laws.1, ih laws.2⟩

private def objectStep (write : ByteArray → IO Unit) (entry : String × Document) (first : Bool) :
    IO (ForInStep Bool) :=
  if first then do
    field entry.1 entry.2 write
    return .yield false
  else do
    Report.text "," write
    field entry.1 entry.2 write
    return .yield false

private theorem field_law {cursor : World → List ByteArray → Prop} {name : String} {doc : Document} {frags}
    (short : name.utf8ByteSize ≤ 256) (value : FragmentLaw cursor doc frags) :
    FragmentLaw cursor (Report.field name doc) ((Json.str name).compress.toUTF8 :: ":".toUTF8 :: frags) := by
  unfold Report.field
  have header : Report.quoted name = Report.text (Json.str name).compress := by
    funext write
    simp only [Report.quoted,short,ite_true]
  rw [header]
  exact (FragmentLaw.text cursor (Json.str name).compress).append
    ((FragmentLaw.text cursor ":").append value)

private theorem entries_law {cursor : World → List ByteArray → Prop} (trace : ObjectTrace fields)
    (leaves : trace.Leaves cursor) (first : Bool) :
    FragmentLaw cursor (fun write => forIn fields first (objectStep write) >>= fun _ => pure ())
      (trace.entries first) := by
  induction trace generalizing first with
  | nil =>
    have eq (write : ByteArray → IO Unit) :
        (forIn [] first (objectStep write) >>= fun _ => (pure () : IO Unit)) = pure () := by
      funext s
      simp only [List.forIn_nil,bindIO_apply,pureIO_apply]
    simpa only [eq,entries] using FragmentLaw.nil cursor
  | @cons name doc fields short frags tail ih =>
    obtain ⟨leaf,laws⟩ := leaves
    have sep : FragmentLaw cursor (fun write => if first then pure () else Report.text "," write)
        (if first then [] else [",".toUTF8]) := by
      cases first
      · exact FragmentLaw.text cursor ","
      · exact FragmentLaw.nil cursor
    have law := sep.append ((field_law short leaf).append (ih laws false))
    have eq : (fun write => forIn ((name, doc) :: fields) first (objectStep write) >>= fun _ => (pure () : IO Unit)) =
        (fun write => (if first then pure () else Report.text "," write) >>= fun _ =>
          field name doc write >>= fun _ => forIn fields false (objectStep write) >>= fun _ => pure ()) := by
      funext write s
      rw [List.forIn_cons]
      cases first
      · simp only [objectStep,Bool.false_eq_true,ite_false,bindIO_apply,pureIO_apply]
        cases Report.text "," write s with
        | error => rfl
        | ok _ t =>
          simp only
          cases field name doc write t <;> rfl
      · simp only [objectStep,ite_true,bindIO_apply,pureIO_apply]
        cases field name doc write s <;> rfl
    rw [eq]
    simpa only [entries,List.cons_append] using law

/-- The actual ordered field loop preserves the same cursor as its leaf
serializers; no successful object run or collection is assumed. -/
theorem object {cursor : World → List ByteArray → Prop} {trace : ObjectTrace fields}
    (leaves : trace.Leaves cursor) : FragmentLaw cursor (Report.object fields) trace.fragments := by
  have law := (FragmentLaw.text cursor "{").append
    ((entries_law trace leaves true).append (FragmentLaw.text cursor "}"))
  have eq : Report.object fields = fun write => Report.text "{" write >>= fun _ =>
      (forIn fields true (objectStep write) >>= fun _ => (pure () : IO Unit)) >>= fun _ =>
        Report.text "}" write := by
    funext write s
    simp only [Report.object,bindIO_apply,pureIO_apply]
    cases Report.text "{" write s with
    | error => rfl
    | ok _ t =>
      have stepEq : (fun (x : String × Document) (first : Bool) =>
          if first then do
            field x.1 x.2 write
            pure (ForInStep.yield false)
          else do
            Report.text "," write
            field x.1 x.2 write
            pure (ForInStep.yield false)) = objectStep write := rfl
      simp only [stepEq]
      cases forIn fields true (objectStep write) t <;> rfl
  rw [eq]
  simpa only [fragments,List.singleton_append] using law

end ObjectTrace

/-- Open the spool through its stored handle or one reached temporary
file allocation and handle-cache update. -/
def SpoolOpenAt (a : Attempts) (s : World) (file : IO.FS.Handle) (path : System.FilePath)
    (t : World) : Prop :=
  (a.file.get : IO _) s = .ok (some (.ok (file,path))) t ∨
    ∃ readAt createdAt, (a.file.get : IO _) s = .ok none readAt ∧
      (IO.FS.createTempFile.toBaseIO : IO _) readAt = .ok (.ok (file,path)) createdAt ∧
      (a.file.set (some (.ok (file,path))) : IO Unit) createdAt = .ok () t

private theorem spoolOpenAt_opened {a s file path t} (openAt : SpoolOpenAt a s file path t) :
    a.openFile s = .ok (.ok (file,path)) t := by
  rcases openAt with cached | ⟨readAt,createdAt,read,created,saved⟩
  · simp only [Attempts.openFile,bindIO_apply,cached,pureIO_apply]
  · simp only [Attempts.openFile,bindIO_apply,read,created,saved,pureIO_apply]

/-- Reached operations of a mandatory append, with an explicit initial
acknowledged prefix and a separate per-row workspace. No document law or
successful append is included. -/
def MandatoryAppendPrimitives (attempts : Attempts) (start : World)
    (ackBytes workspaceBytes : Nat) (cursor : World → Nat → Prop) : Prop :=
  ∃ before readAt file path opened counter ready afterWrite,
    (attempts.stats.get : IO AttemptStats) start = .ok before readAt ∧
    before.bytes = ackBytes ∧ before.lastFailed = none ∧
    SpoolOpenAt attempts readAt file path opened ∧
    IO.mkRef (0 : Nat) opened = .mk counter ready ∧
    cursor ready 0 ∧ SpoolSink file counter workspaceBytes cursor afterWrite ∧
    (∀ afterBody, cursor afterBody workspaceBytes → ∃ flushed, file.flush afterBody = .ok () flushed ∧
      ∃ readCount, (counter.get : IO Nat) flushed = .ok workspaceBytes readCount ∧
        ∃ acknowledged, (attempts.stats.set (recorded before (some workspaceBytes) workspaceBytes) : IO Unit)
          readCount = .ok () acknowledged)

theorem mandatoryAppendAvailable_of_primitives {attempts start ackBytes workspace cursor body bytes}
    (ops : MandatoryAppendPrimitives attempts start ackBytes workspace cursor)
    (extent : workspace = (if ackBytes = 0 then 0 else 1) + bytes)
    (serialize : ∀ s, cursor s (if ackBytes = 0 then 0 else 1) →
      DocumentAppend body cursor s (if ackBytes = 0 then 0 else 1) bytes) :
    MandatoryAppendAvailable attempts body start bytes := by
  obtain ⟨before, readAt, file, path, opened, counter, ready, afterWrite, read, acknowledgedPrefix,
    clean, openFile, allocated, initial, host, commit⟩ := ops
  subst workspace
  refine ⟨before, readAt, file, path, opened, counter, ready, cursor, afterWrite, read, clean,
    spoolOpenAt_opened openFile, allocated, initial, ?_, ?_, ?_⟩
  · simpa only [acknowledgedPrefix] using host
  · simpa only [acknowledgedPrefix] using serialize
  · simpa only [acknowledgedPrefix] using commit

/-- Public name for the actual pending-reference/extent cursor used by both emitter passes. -/
def ReportReplayCursor (plan : SelectedReport) (fragments : List ByteArray)
    (view : ReportRefView) (s : World) (remaining : List ByteArray) : Prop :=
  bodyCursor plan fragments view s remaining

/-- Reached emitter operations other than document traversal. `view` and
`afterBodyAlloc` are shared with the separately derived document proof. -/
structure ReportReplayPrimitives (plan : SelectedReport) (start : World) (fragments : List ByteArray)
    (sink : String → IO Unit) (ready : FrameReady) (afterBodyAlloc : World) (view : ReportRefView) : Prop where
  operations : ∃ extentRef afterAlloc beforeBody pendingRef,
    IO.mkRef ({highWater := {inputFrameBytes := plan.inputFrameBytes}} : Extent) start = .mk extentRef afterAlloc ∧
    ready afterAlloc 0 (outcomeFrame plan.outcome) ∧
    (∀ wroteAt, sink (outcomeFrame plan.outcome) afterAlloc = .ok () wroteAt →
      (extentRef.modify (frameExtent · (outcomeFrame plan.outcome).utf8ByteSize) : IO Unit) wroteAt = .ok () beforeBody) ∧
    IO.mkRef firstPending beforeBody = .mk pendingRef afterBodyAlloc ∧
    view afterBodyAlloc firstPending (outcomeExtent plan) ∧
    ReportReplayRefs plan fragments sink ready pendingRef extentRef view ∧
    (∀ s pending, view s pending (tracePrefixExtent plan fragments) →
      ∃ t, (extentRef.get : IO Extent) s = .ok (tracePrefixExtent plan fragments) t ∧
        let e := tracePrefixExtent plan fragments
        ready t e.wireBytes (completeFrame plan.outcome e.bytes e.highWater))

theorem ReportReplayPrimitives.available {plan start fragments sink ready afterBodyAlloc view}
    (ops : ReportReplayPrimitives plan start fragments sink ready afterBodyAlloc view)
    (lock : LockedFragmentsAt plan.document fragments (ReportReplayCursor plan fragments view) afterBodyAlloc) :
    ReportReplayAvailable plan start fragments sink ready := by
  obtain ⟨extentRef, afterAlloc, beforeBody, pendingRef, allocated, readyOutcome, accountOutcome,
    pendingAllocated, initial, refs, terminal⟩ := ops.operations
  exact ⟨extentRef, afterAlloc, beforeBody, pendingRef, afterBodyAlloc, view, allocated, readyOutcome,
    accountOutcome, pendingAllocated, initial, lock, refs, terminal⟩

end Zcash.Runtime.ReportRefinement
