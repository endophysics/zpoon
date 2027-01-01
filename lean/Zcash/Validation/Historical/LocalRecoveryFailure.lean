module

public import Zcash.Validation.Historical.LocalSaplingRecoveryProofs
public import Zcash.Validation.Historical.LocalOrchardRecoveryProofs
public import Zcash.Validation.Historical.LocalIronwoodRecoveryProofs
import all Zcash.Pools.Orchard.Recovery.V2Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery.Local

private theorem Stops.execute_eq {p : Plan α} {stage role calls}
    (stop : Stops p stage role calls) (before : List Call) :
    execute p before = .error ⟨stage, role, before.reverse ++ calls⟩ := by
  induction stop generalizing before with
  | failed => simp [execute]
  | domain valid => simp [execute, valid]
  | failure valid empty => simp [execute, valid, answer_model, empty]
  | width valid answer size => simp [execute, valid, answer_model, answer, size]
  | request valid answer size _ more =>
    simp [execute, valid, answer_model, answer, size, more, List.reverse_cons, List.append_assoc]

theorem Stops.recover_eq {v i stop} (source : Stops (program v i) stop.stage stop.operation stop.calls) :
    recover v i = .error stop := by
  cases stop
  simpa [recover] using source.execute_eq []

end Zcash.Pools.Sapling.Recovery.Local

namespace Zcash.Pools.Orchard.Recovery.LocalExec

private theorem Stops.execute_eq {p : Primitives} {program : Recovery.Plan α} {stop : Stop}
    (source : Stops (localPrimitives p) program stop) (before : List Call) :
    execute program before = .error {stop with calls := before.reverse ++ stop.calls} := by
  induction source generalizing before with
  | failed => simp [execute]
  | domain op _ bad => simp [execute, bad]
  | refused op _ valid empty => simp [execute, valid, answer_eval p op valid, empty]
  | width op _ valid b answer size => simp [execute, valid, answer_eval p op valid, answer, size]
  | request op _ valid b answer size _ more =>
    simp [execute, valid, answer_eval p op valid, answer, size, more, List.reverse_cons, List.append_assoc]

theorem Stops.recover_eq {i stop} (source : Stops primitives (Recovery.plan i) stop) :
    recover i = .error stop := by
  cases stop
  simpa [recover] using source.execute_eq []

end Zcash.Pools.Orchard.Recovery.LocalExec

namespace Zcash.Pools.Orchard.Recovery.V2

/-- The selected V2 program, not the Ironwood V3 program, determines the
exact stop and its completed primitive calls. -/
inductive Stops : Plan α → LocalExec.Stop → Prop where
  | failed (e) : Stops (.failed e) ⟨e, none, []⟩
  | domain {req next} : ¬ req.Valid → Stops (.request req next) ⟨.transcript, some req.role, []⟩
  | refused {req next} : req.Valid → req.eval primitives = none →
      Stops (.request req next) ⟨req.failure, some req.role, []⟩
  | width {req next b} : req.Valid → req.eval primitives = some b → b.size ≠ req.width →
      Stops (.request req next) ⟨.transcript, some req.role, []⟩
  | request {req next b stop} : req.Valid → req.eval primitives = some b → b.size = req.width →
      Stops (next b) stop → Stops (.request req next) {stop with calls := ⟨req.role, req.input, b⟩ :: stop.calls}

private theorem Stops.execute_eq {program : Plan α} {stop : LocalExec.Stop}
    (source : Stops program stop) (before : List Call) :
    execute program before = .error {stop with calls := before.reverse ++ stop.calls} := by
  induction source generalizing before with
  | failed => simp [execute]
  | domain bad => simp [execute, bad]
  | refused valid empty => simp [execute, valid, answer_eval _ valid, empty]
  | width valid answer size => simp [execute, valid, answer_eval _ valid, answer, size]
  | request valid answer size _ more =>
    simp [execute, valid, answer_eval _ valid, answer, size, more, List.reverse_cons, List.append_assoc]

theorem Stops.recover_eq {i stop} (source : Stops (plan i) stop) : recover i = .error stop := by
  cases stop
  simpa [recover] using source.execute_eq []

end Zcash.Pools.Orchard.Recovery.V2

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical

/-- Original in-interval Sapling output, the selected plaintext version,
and the independently checked primitive prefix through its semantic stop. -/
def LocalSaplingRecovery.FailsAt (scope : MixedBlockValidation.Prepared) (job : Job)
    (index : Nat) (stop : Zcash.Pools.Sapling.Recovery.Local.Stop) : Prop :=
  ∃ (source : LocalSaplingRecovery.Occurrence), ∃ before out after,
    LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job source ∧
    source.transaction.outputs = before ++ out :: after ∧ index = before.length ∧
    (∀ earlier ∈ before, LocalSaplingRecovery.InTransaction source earlier ∧
      ∃ note calls, (Zcash.Pools.Sapling.Recovery.Local.program source.version
        (earlier.input source.transaction.original.cursor.bytes)).ExactTrace
          Zcash.Pools.Sapling.Recovery.localPrimitives note calls) ∧
    LocalSaplingRecovery.InTransaction source out ∧
    Zcash.Pools.Sapling.Recovery.Local.Stops (Zcash.Pools.Sapling.Recovery.Local.program source.version
      (out.input source.transaction.original.cursor.bytes)) stop.stage stop.operation stop.calls

/-- The exact Orchard V2 coinbase Action and its reached recovery stop. -/
def LocalOrchardRecovery.FailsAt (scope : MixedBlockValidation.Prepared) (job : Job) (index : Nat)
    (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop) : Prop :=
  ∃ (view : Zcash.Transaction.V5.View), ∃ before action after,
    LocalOrchardRecovery.selected scope.commitments.projection = some view ∧ LocalOrchardRecovery.Bound scope job view ∧
    view.orchard.actions = before ++ action :: after ∧ index = before.length ∧
    (∀ earlier ∈ before, LocalOrchardRecovery.InCoinbase view earlier ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.V2.Related Zcash.Pools.Orchard.Recovery.V2.primitives
        (earlier.materialize view.bytes) note) ∧ LocalOrchardRecovery.InCoinbase view action ∧
    Zcash.Pools.Orchard.Recovery.V2.Stops (Zcash.Pools.Orchard.Recovery.V2.plan (action.materialize view.bytes)) stop

/-- The exact Ironwood V3 coinbase Action and its reached recovery stop. -/
def LocalIronwoodRecovery.FailsAt (scope : MixedBlockValidation.Prepared) (job : Job) (index : Nat)
    (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop) : Prop :=
  ∃ (view : Zcash.Transaction.V6.View), ∃ before action after,
    IronwoodRecovery.selected scope.commitments.projection = some view ∧ LocalIronwoodRecovery.Bound scope job view ∧
    view.ironwood.actions = before ++ action :: after ∧ index = before.length ∧
    (∀ earlier ∈ before, LocalIronwoodRecovery.InCoinbase view earlier ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.Related Zcash.Pools.Orchard.Recovery.LocalExec.primitives
        (earlier.materialize view.bytes) note) ∧ LocalIronwoodRecovery.InCoinbase view action ∧
    Zcash.Pools.Orchard.Recovery.LocalExec.Stops Zcash.Pools.Orchard.Recovery.LocalExec.primitives
      (Zcash.Pools.Orchard.Recovery.plan (action.materialize view.bytes)) stop

open Zcash.Pools.Sapling in
private theorem LocalSaplingRecovery.selected_of_source {projection prepared job source}
    (sourceAt : SelectedSource projection prepared job source) :
    select projection prepared job = .ok ⟨source, sourceAt⟩ := by
  obtain ⟨view, version, branch⟩ := source
  obtain ⟨original, tx, projected, bound⟩ := sourceAt
  have versionAt : (if prepared.effective.sapling.plaintextVersion = 2 then Recovery.Local.Version.v2
      else .v1) = version := by
    have same := bound.2.2.2.2.2.2.2.2.1
    cases version <;> simp [same, Recovery.Local.Version.tag]
  have branchAt : branch = Zcash.Upgrades.Historical.branchId prepared.era := bound.2.2.2.2.2.2.2.2.2.1
  have parsed : TransactionView.select view.original = some view := by
    cases view with
    | v4 => rfl
    | modern view => cases view <;> rfl
  subst branch
  change projection.view.transactions.head? = some view.original at original
  unfold select
  split
  · rename_i selected tx' head boundAt
    cases Option.some.inj (head.symm.trans original)
    cases Option.some.inj (boundAt.symm.trans projected)
    split
    · rename_i absent; rw [parsed] at absent; cases absent
    · rename_i picked hit
      cases Option.some.inj (hit.symm.trans parsed)
      simp only [versionAt, dite_eq_left bound]
  · rename_i exclude
    exact (exclude _ _ original projected).elim

open Zcash.Pools.Sapling in
theorem LocalSaplingRecovery.FailsAt.produce {scope job index stop} (failure : FailsAt scope job index stop) :
    produce scope.commitments.projection scope.prepared job = .error (.note index stop) := by
  obtain ⟨source, before, out, after, selected, ordered, rfl, earlier, domain, bad⟩ := failure
  have run (start : Nat) : runRows source start (before ++ out :: after) = .error (.note (start + before.length) stop) := by
    clear ordered
    induction before generalizing start with
    | nil => simp [runRows, domain, Recovery.Local.Stops.recover_eq bad]
    | cons hd rest ih =>
      obtain ⟨within, note, calls, trace⟩ := earlier hd List.mem_cons_self
      have recovered : Recovery.Local.recover source.version (hd.input source.transaction.original.cursor.bytes) =
          .ok (note,calls) := Recovery.Local.execute_trace.mpr ⟨calls, trace, rfl⟩
      have later := ih (fun row mem => earlier row (List.mem_cons_of_mem _ mem)) (start + 1)
      simp [runRows, within, recovered, later, Except.map]
      omega
  simp [LocalSaplingRecovery.produce, selected_of_source selected, ordered, run, bind, Except.bind]

open Zcash.Pools.Orchard in
theorem LocalOrchardRecovery.FailsAt.produce {scope job index stop} (failure : FailsAt scope job index stop) :
    produce scope job = .error (.note index stop) := by
  obtain ⟨view, before, action, after, chosen, bound, ordered, rfl, earlier, domain, bad⟩ := failure
  have run (start : Nat) : runRows view start (before ++ action :: after) = .error (.note (start + before.length) stop) := by
    clear ordered
    induction before generalizing start with
    | nil => simp [runRows, domain, Recovery.V2.Stops.recover_eq bad]
    | cons hd rest ih =>
      obtain ⟨within, note, related⟩ := earlier hd List.mem_cons_self
      obtain ⟨calls, recovered⟩ := (Recovery.V2.recover_iff _ _).mpr related
      have later := ih (fun a mem => earlier a (List.mem_cons_of_mem _ mem)) (start + 1)
      simp [runRows, within, recovered, later, Except.map]
      omega
  simp [LocalOrchardRecovery.produce, chosen, bound, ordered, run, Except.map]

open Zcash.Pools.Orchard in
theorem LocalIronwoodRecovery.FailsAt.produce {scope job index stop} (failure : FailsAt scope job index stop) :
    produce scope job = .error (.note index stop) := by
  obtain ⟨view, before, action, after, chosen, bound, ordered, rfl, earlier, domain, bad⟩ := failure
  have run (start : Nat) : runRows view start (before ++ action :: after) = .error (.note (start + before.length) stop) := by
    clear ordered
    induction before generalizing start with
    | nil => simp [runRows, domain, Recovery.LocalExec.Stops.recover_eq bad]
    | cons hd rest ih =>
      obtain ⟨within, note, related⟩ := earlier hd List.mem_cons_self
      obtain ⟨calls, recovered⟩ := (Recovery.LocalExec.recover_iff Recovery.LocalExec.outsideProfile _ _).mpr related
      have later := ih (fun a mem => earlier a (List.mem_cons_of_mem _ mem)) (start + 1)
      simp [runRows, within, recovered, later, Except.map]
      omega
  simp [LocalIronwoodRecovery.produce, chosen, bound, ordered, run, Except.map]

end Zcash.Validation.Historical
