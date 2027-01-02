module

public import Zcash.Validation.Historical.LocalRecoveryFailure
import all Zcash.Pools.Orchard.Recovery.V2Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.V2

private theorem executeStop {program : Plan α} {stop : LocalExec.Stop} {before : List Call}
    (failed : execute program before = .error stop) :
    ∃ tail, stop = {tail with calls := before.reverse ++ tail.calls} ∧ Stops program tail := by
  induction program generalizing stop before with
  | done a => cases failed
  | failed e => cases failed; exact ⟨_,by simp,.failed e⟩
  | request req next ih =>
    by_cases valid : req.Valid
    · have eq := answer_eval req valid
      cases out : req.answer with
      | none =>
        simp [execute,valid,out] at failed
        subst stop
        exact ⟨_,by simp,.refused valid (eq.symm.trans out)⟩
      | some b =>
        by_cases width : b.size = req.width
        · obtain ⟨tail,trace,bad⟩ := ih b (before := ⟨req.role,req.input,b⟩ :: before)
              (by simpa [execute, valid, out, width] using failed)
          exact ⟨_,by simpa [List.reverse_cons,List.append_assoc] using trace,.request valid (eq.symm.trans out) width bad⟩
        · simp [execute, valid, out, width] at failed
          subst stop
          exact ⟨_,by simp,.width valid (eq.symm.trans out) width⟩
    · simp [execute, valid] at failed
      subst stop
      exact ⟨_,by simp,.domain valid⟩

theorem stops_of_recover {input stop} (failed : recover input = .error stop) : Stops (plan input) stop := by
  obtain ⟨tail,same,bad⟩ := executeStop (before := []) failed
  cases tail
  simpa using same ▸ bad

end Zcash.Pools.Orchard.Recovery.V2

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical

namespace LocalSaplingRecovery
open Zcash.Pools.Sapling

private theorem rowsFailure {source rows start i stop} (failed : runRows source start rows = .error (.note i stop)) :
    ∃ before out after, rows = before ++ out :: after ∧ i = start + before.length ∧
      (∀ earlier ∈ before, InTransaction source earlier ∧
        ∃ note calls, (Recovery.Local.program source.version (earlier.input source.transaction.original.cursor.bytes)).ExactTrace
          Recovery.localPrimitives note calls) ∧
      InTransaction source out ∧ Recovery.Local.Stops
        (Recovery.Local.program source.version (out.input source.transaction.original.cursor.bytes)) stop.stage stop.operation stop.calls := by
  induction rows generalizing start with
  | nil => cases failed
  | cons row rest ih =>
    by_cases inside : InTransaction source row
    · let input := row.input source.transaction.original.cursor.bytes
      cases recovered : Recovery.Local.recover source.version input with
      | error bad =>
        have ⟨atI,rfl⟩ : start = i ∧ bad = stop := by simpa [runRows, inside, input, recovered] using failed
        obtain ⟨calls,refusal,eq⟩ := Recovery.Local.execute_stop (rev := []) recovered
        exact ⟨[],row,rest,rfl,by simpa using atI.symm,by simp,inside,(by simpa using eq : bad.calls = calls).symm ▸ refusal⟩
      | ok pair =>
        obtain ⟨note,calls⟩ := pair
        cases later : runRows source (start+1) rest with
        | ok rows => simp [runRows, inside, input, recovered, later, Except.map] at failed
        | error reason =>
          have same : reason = .note i stop := by simpa [runRows, inside, input, recovered, later, Except.map] using failed
          obtain ⟨before,out,after,ordered,atI,prior,within,refused⟩ := ih (same ▸ later)
          have ⟨_,trace,_⟩ := Recovery.Local.execute_trace.mp recovered
          refine ⟨row::before,out,after,by simp [ordered],by simp only [List.length_cons]; omega,?_,within,refused⟩
          intro earlier mem
          rcases List.mem_cons.mp mem with rfl | inTail
          · exact ⟨inside,note,_,trace⟩
          · exact prior earlier inTail
    · simp [runRows, inside] at failed

theorem FailsAt.of_produce {scope job i stop}
    (failed : LocalSaplingRecovery.produce scope.commitments.projection scope.prepared job = .error (.note i stop)) :
    FailsAt scope job i stop := by
  unfold LocalSaplingRecovery.produce at failed
  cases source : select scope.commitments.projection scope.prepared job with
  | error bad =>
    have same : bad = .note i stop := by simpa [source,bind,Except.bind] using failed
    simp only [same] at source
    unfold select at source
    repeat' first | cases source | dsimp only at source | split at source
  | ok sourceData =>
    cases whole : runRows sourceData.val 0 sourceData.val.transaction.outputs with
    | ok rows => simp [source,whole,bind,Except.bind,pure,Except.pure] at failed
    | error bad =>
      have same : bad = .note i stop := by simpa [source,whole,bind,Except.bind] using failed
      obtain ⟨before,out,after,ordered,atI,prior,inside,refused⟩ := rowsFailure (same ▸ whole)
      exact ⟨sourceData.val,before,out,after,sourceData.property,ordered,by simpa using atI,prior,inside,refused⟩

end LocalSaplingRecovery

namespace LocalOrchardRecovery
open Zcash.Pools.Orchard

private theorem rowsFailure {v rows start i stop} (failed : runRows v start rows = .error (.note i stop)) :
    ∃ before action after, rows = before ++ action :: after ∧ i = start + before.length ∧
      (∀ earlier ∈ before, InCoinbase v earlier ∧
        ∃ note, Recovery.V2.Related Recovery.V2.primitives (earlier.materialize v.bytes) note) ∧
      InCoinbase v action ∧ Recovery.V2.Stops (Recovery.V2.plan (action.materialize v.bytes)) stop := by
  induction rows generalizing start with
  | nil => cases failed
  | cons row rest ih =>
    by_cases inside : InCoinbase v row
    · cases recovered : Recovery.V2.recover (row.materialize v.bytes) with
      | error bad =>
        obtain ⟨atI,rfl⟩ : start = i ∧ bad = stop := by simpa [runRows, inside, recovered] using failed
        exact ⟨[],row,rest,rfl,by simpa using atI.symm,by simp,inside,Recovery.V2.stops_of_recover recovered⟩
      | ok pair =>
        obtain ⟨note,calls⟩ := pair
        cases later : runRows v (start+1) rest with
        | ok rows => simp [runRows, inside, recovered, later, Except.map] at failed
        | error reason =>
          have same : reason = .note i stop := by simpa [runRows, inside, recovered, later, Except.map] using failed
          obtain ⟨before,out,after,ordered,atI,prior,within,refused⟩ := ih (same ▸ later)
          refine ⟨row::before,out,after,by simp [ordered],by simp only [List.length_cons]; omega,?_,within,refused⟩
          intro earlier mem
          rcases List.mem_cons.mp mem with rfl | inTail
          · exact ⟨inside,note,(Recovery.V2.recover_iff _ _).mp ⟨calls,recovered⟩⟩
          · exact prior earlier inTail
    · simp [runRows, inside] at failed

theorem FailsAt.of_produce {scope job i stop}
    (failed : LocalOrchardRecovery.produce scope job = .error (.note i stop)) : FailsAt scope job i stop := by
  unfold LocalOrchardRecovery.produce at failed
  cases viewAt : selected scope.commitments.projection with
  | none => simp [viewAt] at failed
  | some view =>
    by_cases bound : Bound scope job view
    · cases rows : runRows view 0 view.orchard.actions with
      | ok rows => simp [viewAt,bound,rows,Except.map] at failed
      | error cause =>
        have same : cause = .note i stop := by simpa [viewAt,bound,rows,Except.map] using failed
        obtain ⟨before,out,after,ordered,atI,prior,inside,refused⟩ := rowsFailure (same ▸ rows)
        exact ⟨view,before,out,after,viewAt,bound,ordered,by simpa using atI,prior,inside,refused⟩
    · simp [viewAt,bound] at failed

end LocalOrchardRecovery

namespace LocalIronwoodRecovery
open Zcash.Pools.Orchard

private theorem rowsFailure {v rows start i stop} (failed : runRows v start rows = .error (.note i stop)) :
    ∃ before action after, rows = before ++ action :: after ∧ i = start + before.length ∧
      (∀ earlier ∈ before, InCoinbase v earlier ∧
        ∃ note, Recovery.Related Recovery.LocalExec.primitives (earlier.materialize v.bytes) note) ∧
      InCoinbase v action ∧ Recovery.LocalExec.Stops Recovery.LocalExec.primitives
        (Recovery.plan (action.materialize v.bytes)) stop := by
  induction rows generalizing start with
  | nil => cases failed
  | cons row rest ih =>
    by_cases inside : InCoinbase v row
    · cases recovered : Recovery.LocalExec.recover (row.materialize v.bytes) with
      | error bad =>
        obtain ⟨atI,rfl⟩ : start = i ∧ bad = stop := by simpa [runRows, inside, recovered] using failed
        obtain ⟨tail,eq,refused⟩ := Recovery.LocalExec.execute_prefix Recovery.LocalExec.outsideProfile (before := []) recovered
        have same : bad = tail := by cases tail; simpa using eq
        exact ⟨[],row,rest,rfl,by simpa using atI.symm,by simp,inside,same.symm ▸ refused⟩
      | ok pair =>
        obtain ⟨note,calls⟩ := pair
        cases later : runRows v (start+1) rest with
        | ok rows => simp [runRows, inside, recovered, later, Except.map] at failed
        | error reason =>
          have same : reason = .note i stop := by simpa [runRows, inside, recovered, later, Except.map] using failed
          obtain ⟨before,out,after,ordered,atI,prior,within,refused⟩ := ih (same ▸ later)
          refine ⟨row::before,out,after,by simp [ordered],by simp only [List.length_cons]; omega,?_,within,refused⟩
          intro earlier mem
          rcases List.mem_cons.mp mem with rfl | inTail
          · exact ⟨inside,note,(Recovery.LocalExec.recover_iff Recovery.LocalExec.outsideProfile _ _).mp ⟨calls,recovered⟩⟩
          · exact prior earlier inTail
    · simp [runRows, inside] at failed

theorem FailsAt.of_produce {scope job i stop}
    (failed : LocalIronwoodRecovery.produce scope job = .error (.note i stop)) : FailsAt scope job i stop := by
  unfold LocalIronwoodRecovery.produce at failed
  cases viewAt : IronwoodRecovery.selected scope.commitments.projection with
  | none => simp [viewAt] at failed
  | some view =>
    by_cases bound : Bound scope job view
    · cases rows : runRows view 0 view.ironwood.actions with
      | ok rows => simp [viewAt,bound,rows,Except.map] at failed
      | error cause =>
        have same : cause = .note i stop := by simpa [viewAt,bound,rows,Except.map] using failed
        obtain ⟨before,out,after,ordered,atI,prior,inside,refused⟩ := rowsFailure (same ▸ rows)
        exact ⟨view,before,out,after,viewAt,bound,ordered,by simpa using atI,prior,inside,refused⟩
    · simp [viewAt,bound] at failed

end LocalIronwoodRecovery
end Zcash.Validation.Historical
