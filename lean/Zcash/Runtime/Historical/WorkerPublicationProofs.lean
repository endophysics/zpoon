module

public import Zcash.Runtime.Historical.WorkerPublication
public import Zcash.Runtime.Historical.WorkerReplayProofs
public import Zcash.Runtime.Historical.SelectionProbe
public import Zcash.Chain.Historical.RegistryProofs
public import Zcash.Runtime.ReportRefinementMeasured
public import Zcash.Runtime.ReportRefinementSpool
import all Zcash.Runtime.Historical.WorkerPublication
import all Zcash.Runtime.Historical.SelectionProbe
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPublication

open WorkerReplay Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection

private theorem io_bind_apply (act : IO α) (next : α → IO β) (s : WorkerReplay.World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem io_pure_apply (a : α) (s : WorkerReplay.World) :
    (pure a : IO α) s = .ok a s := rfl

/-- Charge the row's concrete fragment extent and the comma (when present)
at the acknowledged prefix. A successful spool append is a conclusion,
not a storage-provision premise. -/
theorem persistPublication_from_storage {spool failed body s u bytes}
    (healthy : (failed.get : IO Bool) s = .ok false u)
    (storage : MandatoryAppendAvailable spool body u bytes) :
    ∃ t, persistPublication spool failed body s = .ok true t := by
  obtain ⟨t,appended⟩ := mandatory_record_available storage
  refine ⟨t,?_⟩
  simp only [persistPublication, io_bind_apply, EST.bind, healthy, Bool.false_eq_true, ↓reduceIte,
    appended, io_pure_apply]

/-- The spool wrapper cannot fabricate or replace a positive checker result.
This only projects the *one actual nested invocation*; it does not rerun an
unwrapped replay in a different IO world. -/
theorem persistAttempt_readback {context spool failed check c input} {ok : Checked c input}
    (ran : Returned (persistAttempt context spool failed check c input) (.ok ok)) :
    Returned (check c input) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold persistAttempt at ran
  obtain ⟨answer,u,checked,tail⟩ := returned_bind ran
  obtain ⟨saved,_,_,done⟩ := returned_bind tail
  cases saved
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨_,_,_,stop⟩ := returned_bind done
    cases stop
  · simp only [↓reduceIte, io_pure_apply] at done
    cases (EST.Out.ok.inj done).1
    exact ⟨s,u,checked⟩

/-- A mandatory payload stores the answer from this invocation before the
replay can enter another attempt. The premise is a *single* append/flush,
not a successful replay, collector or report. -/
theorem persistAttempt_at {context spool failed check c input s u v} {out : Except Failure (Checked c input)}
    (checked : check c input s = .ok out u)
    (recorded : persistPublication spool failed (attemptDocument context c input out) u = .ok true v) :
    persistAttempt context spool failed check c input s = .ok out v := by
  simp only [persistAttempt, io_bind_apply, EST.bind, checked, recorded, ↓reduceIte, io_pure_apply]

/-- Instantiate the ordered driver with a prepublication spool. On each
entered edge the physical writer must acknowledge that edge's exact row;
the next edge starts in the acknowledged, not provisional, world. -/
theorem EdgeDelivery.persisted {live source observed checker context spool failed}
    (step : EdgeDelivery live source observed checker)
    (ack : ∀ c input s (ok : Checked c input), live s →
      ∃ t, persistPublication spool failed (attemptDocument context c input (.ok ok)) s = .ok true t ∧ live t) :
    EdgeDelivery live source observed (fun limit => persistAttempt context spool failed (checker limit)) := by
  intro c input after s limit source valid room
  obtain ⟨ok,u,ran,alive,after,seen⟩ := step c input after s limit source valid room
  obtain ⟨v,saved,ready⟩ := ack c input u ok alive
  exact ⟨ok,v,persistAttempt_at ran saved,ready,after,seen⟩

/-- The final mandatory record cannot replace the book chosen by the replay.
Conversely a false acknowledgment does not authorize installation. -/
theorem sealSelected_readback {spool failed} {choose : IO α} {evidence : α → Option Document} {chosen : α} {saved}
    (ran : Returned (sealSelected spool failed choose evidence) (chosen,saved)) :
    Returned choose chosen ∧
      match evidence chosen with
      | none => Returned failed.get (!saved)
      | some row => Returned (persistPublication spool failed row) saved := by
  obtain ⟨s,t,ran⟩ := ran
  unfold sealSelected at ran
  obtain ⟨result,u,entry,tail⟩ := returned_bind ran
  cases row : evidence result with
  | none =>
    simp only [row, pure_bind] at tail
    obtain ⟨bad,v,read,done⟩ := returned_bind tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
    exact ⟨⟨s,u,entry⟩,by simpa only [row, Bool.not_not] using show Returned failed.get bad from ⟨u,v,read⟩⟩
  | some doc =>
    simp only [row] at tail
    obtain ⟨ok,v,wrote,done⟩ := returned_bind tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
    exact ⟨⟨s,u,entry⟩,by simpa only [row] using show Returned (persistPublication spool failed doc) ok from ⟨u,v,wrote⟩⟩

theorem sealSelected_at {spool failed} {choose : IO α} {evidence : α → Option Document} {chosen : α} {row s u v}
    (selected : choose s = .ok chosen u) (document : evidence chosen = some row)
    (sealed : persistPublication spool failed row u = .ok true v) :
    sealSelected spool failed choose evidence s = .ok (chosen,true) v := by
  simp only [sealSelected, io_bind_apply, EST.bind, selected, document, sealed, io_pure_apply]

/-- Once the selected result has been stored, the report sees the very same
object. A later sink exception is not evidence that the store did not run. -/
theorem installAndReport_after_install {state : IO.Ref α} {chosen : α} {deliver : α → IO β} {s u}
    (stored : (state.set chosen : IO Unit) s = .ok () u) :
    installAndReport state chosen deliver s = deliver chosen u := by
  simp only [installAndReport, io_bind_apply, EST.bind, stored]

/-- The post-install report extent is derived from its fragmented document,
and the sink receives only reached bounded frames. The state commit is not
conditional on delivery of a chunk or of the terminal marker. -/
theorem installedReport_from_storage {state : IO.Ref α} {chosen : α} {s u plan fragments sink ready budget}
    (stored : (state.set chosen : IO Unit) s = .ok () u)
    (writer : ReportReplayAvailable plan u fragments sink ready)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments))) :
    ∃ t, installAndReport state chosen (fun _ => emit sink plan.outcome plan.inputFrameBytes plan.document) s =
      .ok (traceExtent plan fragments) t := by
  rw [installAndReport_after_install stored]
  exact selectedReport_emit_derived writer host covered

/-- A final spool refusal never installs any prefix of the private suffix.
The generation still retires all issued observations. -/
theorem rollback_keeps (before proposed : Controller) :
    (rollback before proposed).active = before.active ∧ before.generation < (rollback before proposed).generation ∧
      proposed.generation ≤ (rollback before proposed).generation :=
  ⟨rfl, (Nat.lt_succ_self _).trans_le (Nat.le_max_left ..), Nat.le_max_right ..⟩

private theorem findTip_of_unique {book : Book} {tip : Tip}
    (known : tip ∈ book.tips)
    (unique : ∀ t ∈ book.tips, t.rank = tip.rank → t = tip) : findTip book tip.rank = some tip := by
  unfold findTip
  generalize hs : book.tips = tips at known unique ⊢
  clear hs
  induction tips with
  | nil => cases known
  | cons head tail ih =>
    simp only [List.find?_cons]
    by_cases rank : head.rank = tip.rank
    · have eq := unique head (by simp) rank
      simp [rank, eq]
    · rw [show (head.rank == tip.rank) = false from beq_eq_false_iff_ne.mpr rank]
      apply ih
      · rcases List.mem_cons.mp known with equal | rest
        · exact False.elim (rank (congrArg Tip.rank equal).symm)
        · exact rest
      · exact fun t mem eq => unique t (List.mem_cons_of_mem _ mem) eq

/-- The actual command default consumes one allowance per replay occurrence.
The stored ticket identifies the nominated registry rank and retained cut. -/
theorem publishAllowance_default {p root book tip}
    (registry : Registry p root book) (selected : nominate book = .ok tip) :
    SelectionProbe.publishAllowance book (ticket book tip) none = (replacement book tip).length := by
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination selected).1
  have known := (eligible_iff.mp best.1).1
  have found := findTip_of_unique known fun t here rank => registry.unique t here tip known rank
  simp [SelectionProbe.publishAllowance, ticket, found, replacement]

/-- The selected command frame reads the owner and budget of the current
session. Physical line reading and JSON parsing precede this typed frame. -/
structure PublishCommand (run : SelectionProbe.Session) (frame : Lean.Json)
    (key : Ticket) (budget : Option Nat) : Prop where
  saved : run.saved = some key
  operation : frame.getObjValAs? String "op" = .ok "workPublish"
  generation : frame.getObjValAs? Nat "generation" = .ok run.book.current.generation
  revision : frame.getObjValAs? Nat "revision" = .ok run.book.revision
  observation : (frame.getObjValAs? Bool "observe").isOk = true
  allowance : (frame.getObjValAs? Nat "budget").toOption = budget
  owner : frame.getObjValAs? (List Nat) "owner" = .ok [key.generation,key.revision]
  shape : ∃ fields, frame.getObj? = .ok fields ∧ fields.size = 5 + (if budget.isSome then 1 else 0)

def publishTransition (key : Ticket) (result : Result) : SelectionProbe.Transition :=
  ⟨some ⟨result.book, none⟩, result.status, some key.rank, result.progress,
    result.status == .published, none⟩

/-- This is the actual worker parser/dispatcher branch, not a reconstruction
of a reported winning rank. It calls the supplied publisher once. -/
theorem operate_publish {run frame key budget decode checker publish}
    (command : PublishCommand run frame key budget) :
    SelectionProbe.operate decode checker publish run.book.current (some run) frame =
      (do let chosen ← publish (run.book.current.generation + SelectionProbe.publishAllowance run.book key budget) run.book key
          pure (publishTransition key chosen)) := by
  obtain ⟨fields,object,count⟩ := command.shape
  have allowance := command.allowance
  simp only [Except.toOption] at allowance
  simp [SelectionProbe.operate, publishTransition, command.saved, command.operation, command.generation,
    command.revision, command.observation, allowance, command.owner, object, count, Except.toOption]

/-- Projection from the actual sealed command, through its parser arm, to
the private selection result that the actor is allowed to install. -/
theorem sealed_publish_readback {run frame key budget decode checker publish spool failed evidence step}
    (command : PublishCommand run frame key budget)
    (sealed : Returned (sealSelected spool failed
      (SelectionProbe.operate decode checker publish run.book.current (some run) frame) evidence) (step,true))
    (published : step.status = .published) :
    ∃ result, Returned (publish (run.book.current.generation + SelectionProbe.publishAllowance run.book key budget)
      run.book key) result ∧ step = publishTransition key result ∧ result.status = .published := by
  obtain ⟨returned,_⟩ := sealSelected_readback sealed
  rw [operate_publish command] at returned
  obtain ⟨s,t,ran⟩ := returned
  obtain ⟨result,u,read,done⟩ := returned_bind ran
  have same := (EST.Out.ok.inj done).1
  cases same
  exact ⟨result,⟨s,u,read⟩,rfl,published⟩

set_option maxHeartbeats 600000 in
/-- At the selected default the operator need not supply a separate capacity
inequality. `publish_from_source` executes the spool-wrapped checker on the
runtime-selected original suffix and keeps the existing comparison book. -/
theorem chooseRetained_from_source {source live observed p providers realize context spool failed book tip final s}
    (selected : nominate book = .ok tip) (history : Certified p book.current.active)
    (route : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      Itinerary source base.state (replacement book tip) final)
    (agrees : Zcash.Chain.Historical.Branch.ConsensusEq final tip.path.state)
    (deliver : EdgeDelivery live source observed (fun limit => attemptWith providers limit (replayBackend providers realize)))
    (ack : ∀ c input s (ok : Checked c input), live s →
      ∃ t, persistPublication spool failed (attemptDocument context c input (.ok ok)) s = .ok true t ∧ live t)
    (initial : live s) :
    At (chooseRetained providers realize (persistAttempt context spool failed)
      (book.current.generation + (replacement book tip).length) book (ticket book tip)) s
      (fun result t => live t ∧ result.status = .published ∧ Matches result.book.current.active tip.path ∧
        result.progress = (replacement book tip).length ∧
        result.book.current.generation = book.current.generation + max (replacement book tip).length 1 ∧
        result.book.tips = book.tips ∧
        result.book.notices = book.notices ∧ result.book.revision = book.revision ∧
        ∃ base fresh, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
          Suffix base fresh result.book.current.active ∧
          fresh.map Edge.source = (replacement book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) :=
  by
    simpa only [chooseRetained] using
      publish_from_source selected history route agrees (EdgeDelivery.persisted deliver ack) initial

/-- Storage provision is local to the exact mandatory attempt document at
its reached world. Its extent follows from the document callbacks in
`MandatoryAppendAvailable`, not a successful attempt-spool append. -/
def AttemptStorage (live : WorkerReplay.World → Prop) (context : AttemptContext)
    (spool : Attempts) (failed : IO.Ref Bool) : Prop :=
  ∀ c input s (ok : Checked c input), live s →
    ∃ u bytes, (failed.get : IO Bool) s = .ok false u ∧
      MandatoryAppendAvailable spool (attemptDocument context c input (.ok ok)) u bytes ∧
      ∀ t, persistPublication spool failed (attemptDocument context c input (.ok ok)) s = .ok true t → live t

theorem AttemptStorage.acknowledges {live context spool failed}
    (storage : AttemptStorage live context spool failed) :
    ∀ c input s (ok : Checked c input), live s →
      ∃ t, persistPublication spool failed (attemptDocument context c input (.ok ok)) s = .ok true t ∧ live t := by
  intro c input s ok ready
  obtain ⟨u,bytes,flag,physical,next⟩ := storage c input s ok ready
  obtain ⟨t,appended⟩ := persistPublication_from_storage flag physical
  exact ⟨t,appended,next t appended⟩

set_option maxHeartbeats 600000 in
/-- The CLI arm replays the runtime-nominated original suffix at its
derived default and acknowledges the private result before actor
installation. Every dynamic occupancy and sink obligation is scoped to
either a reached attempt or this final publication record. -/
theorem sealed_default_from_source {source live observed p root providers realize context spool failed run tip final s frame
    evidence decode}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (registry : Registry p root run.book) (selected : nominate run.book = .ok tip)
    (history : Certified p run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary source base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (deliver : EdgeDelivery live source observed (fun limit => attemptWith providers limit (replayBackend providers realize)))
    (storage : AttemptStorage live context spool failed)
    (finalRecord : ∀ result t, live t → result.status = .published →
      run.book.current.generation < result.book.current.generation →
      ∃ row u bytes, evidence (publishTransition (ticket run.book tip) result) = some row ∧
        (failed.get : IO Bool) t = .ok false u ∧ MandatoryAppendAvailable spool row u bytes)
    (initial : live s) :
    let wrap := persistAttempt context spool failed
    let choose := chooseRetained providers realize wrap
    let limit := run.book.current.generation + (replacement run.book tip).length
    At (sealSelected spool failed
      (SelectionProbe.operate decode (fun n => wrap (attemptWith providers n realize)) choose
        run.book.current (some run) frame) evidence) s (fun sealed _ =>
        ∃ result, sealed = (publishTransition (ticket run.book tip) result,true) ∧
          Returned (choose limit run.book (ticket run.book tip)) result ∧
          result.status = .published ∧ Matches result.book.current.active tip.path ∧
          result.progress = (replacement run.book tip).length ∧
          result.book.tips = run.book.tips ∧
          ∃ base fresh, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base ∧
            Suffix base fresh result.book.current.active ∧
            fresh.map Edge.source = (replacement run.book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) := by
  dsimp only
  obtain ⟨result,t,chosen,alive,published,matched,progress,retired,tips,_,_,fresh⟩ :=
    chooseRetained_from_source selected history route agrees deliver storage.acknowledges initial
  have generation : run.book.current.generation < result.book.current.generation := by
    rw [retired]
    have := Nat.le_max_right (replacement run.book tip).length 1
    omega
  obtain ⟨row,u,bytes,record,healthy,physical⟩ := finalRecord result t alive published generation
  obtain ⟨v,persisted⟩ := persistPublication_from_storage healthy physical
  refine ⟨_,v,?_,result,rfl,⟨s,t,chosen⟩,published,matched,progress,tips,fresh⟩
  apply sealSelected_at _ record persisted
  rw [operate_publish command, publishAllowance_default registry selected]
  simp only [io_bind_apply, EST.bind, chosen, io_pure_apply]

end Zcash.Runtime.Historical.BranchProbe.WorkerPublication
