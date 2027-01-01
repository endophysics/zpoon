module

public import Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportProducer
import all Zcash.Runtime.ReportRefinement
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.ReportRefinement
open Lean Report

/-- One successful bounded physical read at a reached page position. The
elapsed prefix is an index, not a byte buffer in the worker. A read may be
short, but may neither cross the acknowledged extent nor be empty. -/
def PrefixPages (read : Nat → IO ByteArray) (cap : Nat)
    (cursor : World → List ByteArray → Prop) (pages : List ByteArray) (opened : World) : Prop :=
  ∀ prior page rest suffix s, pages = prior ++ page :: rest →
    (prior = [] → s = opened) → cursor s ((page :: rest) ++ suffix) →
    let n := min (fragmentBytes (page :: rest)) cap
    0 < page.size ∧ page.size ≤ n ∧
      ∃ t, read n s = .ok page t ∧ cursor t ((page :: rest) ++ suffix)

/-- Replays the actual `readPrefix` loop; only individual reads and the
next callback may affect the world. The recursion decreases the exact
remaining acknowledged extent, never an assumed successful traversal. -/
theorem PrefixPages.locked {read cap cursor pages opened} (service : PrefixPages read cap cursor pages opened)
    (eof : IO Unit) (suffix : List ByteArray) :
    LockedFragmentsAt (fun write => ReportProducer.readPrefix read eof write cap (fragmentBytes pages)) pages
      (fun s rest => cursor s (rest ++ suffix)) opened := by
  have loop (rest prior : List ByteArray) (split : pages = prior ++ rest) (s : World)
      (atStart : prior = [] → s = opened) :
      LockedFragmentsAt (fun write => ReportProducer.readPrefix read eof write cap (fragmentBytes rest)) rest
        (fun s rest => cursor s (rest ++ suffix)) s := by
    induction rest generalizing prior s with
    | nil =>
      intro write reached _
      refine ⟨s,?_,reached⟩
      change ReportProducer.readPrefix read eof write cap 0 s = _
      rw [ReportProducer.readPrefix]
      rfl
    | cons page rest ih =>
      intro write reached send
      obtain ⟨pos,_,u,got,readable⟩ := service prior page rest suffix s split atStart reached
      obtain ⟨v,wrote,continued⟩ := send u page rest readable
      have splitNext : pages = (prior ++ [page]) ++ rest := by
        simpa only [List.append_assoc,List.singleton_append] using split
      obtain ⟨t,remaining,done⟩ := ih (prior ++ [page]) splitNext v (by simp) write continued send
      refine ⟨t,?_,done⟩
      change ReportProducer.readPrefix read eof write cap (fragmentBytes (page :: rest)) s = _
      rw [ReportProducer.readPrefix]
      have nonempty : fragmentBytes (page :: rest) ≠ 0 := by
        simp only [fragmentBytes]; omega
      have left : fragmentBytes (page :: rest) - page.size = fragmentBytes rest := by
        simp only [fragmentBytes,Nat.add_sub_cancel_left]
      simp only [nonempty,ite_false,bindIO_apply,got,Nat.ne_of_gt pos,wrote,left,remaining]
  exact loop pages [] rfl opened (fun _ => rfl)

private def snapshotPrefix (a : Attempts) (bytes : Nat) : Document := fun write => do
  if bytes != 0 then
    let some (.ok (_,path)) ← a.file.get | throw (IO.userError "attempt spool missing")
    let file ← IO.FS.Handle.mk path .read
    ReportProducer.readPrefix (fun n => file.read n.toUSize)
      (throw (IO.userError "truncated attempt spool")) write payloadBytes bytes

private def snapshotTail (bytes : Nat) (failed : Option Json) : Document := fun write => do
  if let some row := failed then
    unless bytes == 0 do text "," write
    json row write

private def snapshotBody (a : Attempts) (bytes : Nat) (failed : Option Json) : Document := fun write => do
  text "[" write
  snapshotPrefix a bytes write
  snapshotTail bytes failed write
  text "]" write

private theorem snapshotBody_eq (a : Attempts) (bytes : Nat) (failed : Option Json) :
    snapshotBody a bytes failed = (fun write => do
      text "[" write
      if bytes != 0 then
        let some (.ok (_,path)) ← a.file.get | throw (IO.userError "attempt spool missing")
        let file ← IO.FS.Handle.mk path .read
        ReportProducer.readPrefix (fun n => file.read n.toUSize)
          (throw (IO.userError "truncated attempt spool")) write payloadBytes bytes
      if let some row := failed then
        unless bytes == 0 do text "," write
        json row write
      text "]" write) := by
  funext write s
  simp only [snapshotBody, snapshotPrefix, snapshotTail, bindIO_apply]
  cases text "[" write s with
  | error => rfl
  | ok _ s =>
    by_cases zero : bytes = 0
    · simp [zero]
      cases failed <;> simp [bindIO_apply,pureIO_apply]
    · simp only [bne_iff_ne,ne_eq,zero,not_false_eq_true,ite_true,beq_iff_eq,ite_false,bindIO_apply]
      cases (a.file.get : IO _) s with
      | error => rfl
      | ok file s =>
        cases file with
        | none => rfl
        | some file =>
          cases file with
          | error => rfl
          | ok pair =>
            obtain ⟨file,path⟩ := pair
            simp only [bindIO_apply]
            cases IO.FS.Handle.mk path .read s with
            | error => rfl
            | ok h s =>
              simp only
              cases ReportProducer.readPrefix (fun n => h.read n.toUSize)
                  (throw (IO.userError "truncated attempt spool")) write payloadBytes bytes s with
              | error => rfl
              | ok _ s =>
                simp only
                cases failed with
                | none => rfl
                | some failed =>
                  simp only [bindIO_apply]
                  cases text "," write s <;> rfl

/-- Snapshot acquisition means just the reached stats cell read. The two
returned producers are locked to that stats value, before running either
one or opening a read handle. -/
def SnapshotAt (a : Attempts) (start : World) (body diagnostics : Document) (next : World) : Prop :=
  ∃ stats, (a.stats.get : IO AttemptStats) start = .ok stats next ∧
    body = snapshotBody a stats.bytes stats.lastFailed ∧ diagnostics = diagnosticFields stats

theorem snapshot_at {a start body diagnostics next} (cut : SnapshotAt a start body diagnostics next) :
    a.snapshot start = .ok (body,diagnostics) next := by
  obtain ⟨stats,read,rfl,rfl⟩ := cut
  rw [snapshotBody_eq]
  simp only [Attempts.snapshot,bindIO_apply,read,pureIO_apply]
  rfl

/-- Ref read and opening a fresh read handle, at a nonempty acknowledged
cut. Each bounded read starts from the actual read cursor left by this
open and all previous callbacks. -/
def SpoolReadPrimitives (a : Attempts) (pages : List ByteArray) (cursor : World → List ByteArray → Prop) : Prop :=
  ∀ s suffix, cursor s (pages ++ suffix) →
    ∃ writer path readAt file opened,
      (a.file.get : IO _) s = .ok (some (.ok (writer,path))) readAt ∧
      IO.FS.Handle.mk path .read readAt = .ok file opened ∧
      cursor opened (pages ++ suffix) ∧
      PrefixPages (fun n => file.read n.toUSize) payloadBytes cursor pages opened

private theorem snapshotPrefix_law {a bytes pages cursor} (extent : fragmentBytes pages = bytes)
    (empty : bytes = 0 → pages = [])
    (read : bytes ≠ 0 → SpoolReadPrimitives a pages cursor) :
    FragmentLaw cursor (snapshotPrefix a bytes) pages := by
  by_cases zero : bytes = 0
  · rw [empty zero,zero]
    exact FragmentLaw.nil cursor
  · intro s suffix write reached step
    obtain ⟨writer,path,readAt,file,opened,readFile,openFile,ready,service⟩ := read zero s suffix reached
    obtain ⟨t,ran,done⟩ := service.locked (throw (IO.userError "truncated attempt spool"))
      suffix write ready step
    refine ⟨t,?_,done⟩
    simp only [snapshotPrefix,bne_iff_ne,ne_eq,zero,not_false_eq_true,ite_true,bindIO_apply,readFile,openFile]
    simpa only [extent] using ran

def snapshotFragments (pages failed : List ByteArray) : List ByteArray :=
  "[".toUTF8 :: (pages ++ failed ++ ["]".toUTF8])

/-- Read service for exactly the snapshot's acknowledged prefix. Only the
small failure serializer is a leaf; all file reads and delimiters are
separate. Diagnostics are a separate report field. -/
def SnapshotReadSupply (a : Attempts) (start : World) (body diagnostics : Document) (next : World)
    (cursor : World → List ByteArray → Prop) (pages failed : List ByteArray) : Prop :=
  ∃ stats, (a.stats.get : IO AttemptStats) start = .ok stats next ∧
    body = snapshotBody a stats.bytes stats.lastFailed ∧ diagnostics = diagnosticFields stats ∧
    fragmentBytes pages = stats.bytes ∧ (stats.bytes = 0 → pages = []) ∧
    (stats.bytes ≠ 0 → SpoolReadPrimitives a pages cursor) ∧
    match stats.lastFailed with
    | none => failed = []
    | some row => ∃ leaf, FragmentLaw cursor (json row) leaf ∧
        failed = (if stats.bytes = 0 then [] else [",".toUTF8]) ++ leaf

theorem SnapshotReadSupply.cut {a start body diagnostics next cursor pages failed}
    (supply : SnapshotReadSupply a start body diagnostics next cursor pages failed) :
    SnapshotAt a start body diagnostics next := by
  obtain ⟨stats,read,bodyEq,diagEq,_⟩ := supply
  exact ⟨stats,read,bodyEq,diagEq⟩

theorem SnapshotReadSupply.fragments {a start body diagnostics next cursor pages failed}
    (supply : SnapshotReadSupply a start body diagnostics next cursor pages failed) :
    FragmentLaw cursor body (snapshotFragments pages failed) := by
  obtain ⟨stats,_,rfl,_,extent,empty,read,failure⟩ := supply
  have tail : FragmentLaw cursor (snapshotTail stats.bytes stats.lastFailed) failed := by
    cases h : stats.lastFailed with
    | none =>
      rw [h] at failure
      subst failed
      exact FragmentLaw.nil cursor
    | some row =>
      rw [h] at failure
      obtain ⟨leaf,encode,rfl⟩ := failure
      by_cases zero : stats.bytes = 0
      · have eq : snapshotTail stats.bytes (some row) = json row := by
          funext write s
          simp [snapshotTail,zero]
        rw [eq]
        simpa only [zero,ite_true,List.nil_append] using encode
      · have eq : snapshotTail stats.bytes (some row) = fun write => text "," write >>= fun _ => json row write := by
          funext write s
          simp [snapshotTail,zero]
        rw [eq]
        simpa only [zero,ite_false] using (FragmentLaw.text cursor ",").append encode
  unfold snapshotBody
  simpa only [snapshotFragments,List.append_assoc,List.singleton_append] using
    (FragmentLaw.text cursor "[").append
      ((snapshotPrefix_law extent empty read).append (tail.append (FragmentLaw.text cursor "]")))

/-- Physical read pages may split any token. Their concatenation, including
row separators, must be the exact ordered file bytes acknowledged on write.
This is the host file-fidelity contract, not equality of two byte counts. -/
def SameBytes (pages acknowledged : List ByteArray) : Prop :=
  pages.flatMap (fun b => b.data.toList) = acknowledged.flatMap (fun b => b.data.toList)

theorem sameBytes_preserves_order :
    ¬ SameBytes [⟨#[98,44,97]⟩] [⟨#[97]⟩, ⟨#[44]⟩, ⟨#[98]⟩] ∧
      SameBytes [⟨#[97,44]⟩, ⟨#[98]⟩] [⟨#[97]⟩, ⟨#[44]⟩, ⟨#[98]⟩] := by
  unfold SameBytes
  decide

def NoTornRow (a : Attempts) (start next : World) : Prop :=
  ∀ stats, (a.stats.get : IO AttemptStats) start = .ok stats next → stats.lastFailed = none

/-- Exactly the reached successful spool. A failed tail cannot be supplied
as a successful decision by substituting a page of the same length. -/
structure FrozenRead (a : Attempts) (start : World) (body diagnostics : Document) (next : World)
    (cursor : World → List ByteArray → Prop) (acknowledged pages : List ByteArray) : Prop where
  supply : SnapshotReadSupply a start body diagnostics next cursor pages []
  faithful : SameBytes pages acknowledged
  clean : NoTornRow a start next

private def diagnosticTrace (s : AttemptStats) : ObjectTrace
    [("retained",text (toJson s.retained).compress),("dropped",text (toJson s.dropped).compress),
     ("retainedBytes",text (toJson s.retainedBytes).compress),("spoolBytes",text (toJson s.bytes).compress)] :=
  .cons (by decide) [(toJson s.retained).compress.toUTF8] <|
  .cons (by decide) [(toJson s.dropped).compress.toUTF8] <|
  .cons (by decide) [(toJson s.retainedBytes).compress.toUTF8] <|
  .cons (by decide) [(toJson s.bytes).compress.toUTF8] .nil

/-- The immutable observation names the stats read, not serializer laws. -/
def SnapshotDiagnosticSupply (a : Attempts) (start : World) (body diagnostics : Document) (next : World)
    (fragments : List ByteArray) : Prop :=
  ∃ stats, (a.stats.get : IO AttemptStats) start = .ok stats next ∧
    body = snapshotBody a stats.bytes stats.lastFailed ∧ diagnostics = diagnosticFields stats ∧
    fragments = (diagnosticTrace stats).fragments

theorem SnapshotDiagnosticSupply.fragments {a start body diagnostics next fragments}
    (supply : SnapshotDiagnosticSupply a start body diagnostics next fragments) (cursor) :
    FragmentLaw cursor diagnostics fragments := by
  obtain ⟨stats,_,_,rfl,rfl⟩ := supply
  exact (diagnosticTrace stats).object ⟨FragmentLaw.text _ _, FragmentLaw.text _ _,
    FragmentLaw.text _ _, FragmentLaw.text _ _, trivial⟩

end Zcash.Runtime.ReportRefinement
