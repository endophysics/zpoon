module

public import Zcash.Chain.Historical.Witness.Exec
public import Zcash.Chain.Historical.Witness.IntervalProofs
public import Zcash.Pools.Orchard.NoteTree.Witness.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Types Zcash.Validation.Historical ShieldedHistory
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.NoteTree (Node Sinsemilla capacity depth uncommitted referenceMerge)
open Zcash.Pools.Orchard.Statement (encodeBase decodeBase)
open CheckedHistory (AcceptedOccurrence)
open ActionAuthorization (Pool)

variable {s : Sinsemilla} {pool : Pool} {xs ys : List AcceptedOccurrence}
  {scope : Scope s} {i : Nat} {tree : Snapshot} {w : Located} {t : Tracked s}

theorem decode_iff (raw : List Hash32) (nodes : List Node) :
    raw.mapM decodeBase = some nodes ↔ nodes.map encodeBase = raw := by
  induction raw generalizing nodes with
  | nil => cases nodes <;> simp
  | cons x xs ih =>
    cases val : decodeBase x with
    | none =>
      cases nodes with
      | nil => simp [val]
      | cons n ns =>
        have ne : encodeBase n ≠ x := fun same => by rw [← same] at val; simp at val
        simp [val, ne]
    | some n =>
      have eq : encodeBase n = x := BitVec.eq_of_toNat_eq (by
        change (encodeBase n).value = x.value
        rw [Statement.encodeBase_value, (Statement.decodeBase_eq_some_iff _ _).mp val])
      cases nodes with
      | nil => cases h : xs.mapM decodeBase <;> simp [val, h]
      | cons m ms =>
        have same : encodeBase m = x ↔ n = m := by
          rw [← eq]
          exact ⟨fun h => Option.some.inj (by simpa using congrArg decodeBase h.symm),
            fun h => congrArg encodeBase h.symm⟩
        rw [List.map_cons, List.cons.injEq, same, ← ih]
        cases h : xs.mapM decodeBase <;> simp [val, h]

theorem rebuild_iff : rebuild s pool xs = some tree ↔
    ∃ leaves : List Node, leaves.map encodeBase = commitments pool xs ∧
      NoteTree.Witness.build (referenceMerge s) uncommitted depth leaves = some tree := by
  simp only [rebuild, bind, Option.bind_eq_some_iff, decode_iff]

theorem rebuild_count (exact : rebuild s pool xs = some tree) : tree.count = (events pool xs).length := by
  obtain ⟨leaves, encoded, made⟩ := rebuild_iff.mp exact
  exact (NoteTree.Witness.build_represents made).count.trans (by
    simpa [commitments] using congrArg List.length encoded)

/-- Independent of correctness of the supplied history, either both computations
fail, or the *whole* resulting persistent store is the same. -/
theorem rebuild_append (s : Sinsemilla) (pool : Pool) (xs ys : List AcceptedOccurrence) :
    (rebuild s pool xs).bind (fun old => extend s pool old ys) = rebuild s pool (xs ++ ys) := by
  have split : commitments pool (xs ++ ys) = commitments pool xs ++ commitments pool ys := by
    simp [commitments, events, List.flatMap_append]
  unfold rebuild extend
  rw [split, List.mapM_append]
  cases left : (commitments pool xs).mapM decodeBase with
  | none => rfl
  | some a =>
    cases right : (commitments pool ys).mapM decodeBase with
    | none => simp
    | some b => exact NoteTree.Witness.append_build _ _ _ a b

theorem extend_split (s : Sinsemilla) (pool : Pool) (old : Snapshot) (xs ys : List AcceptedOccurrence) :
    extend s pool old (xs ++ ys) = (extend s pool old xs).bind fun mid => extend s pool mid ys := by
  have split : commitments pool (xs ++ ys) = commitments pool xs ++ commitments pool ys := by
    simp [commitments, events, List.flatMap_append]
  unfold extend
  rw [split, List.mapM_append]
  cases left : (commitments pool xs).mapM decodeBase with
  | none => rfl
  | some a =>
    cases right : (commitments pool ys).mapM decodeBase with
    | none => simp
    | some b => exact NoteTree.Witness.append_split _ _ a b

theorem extend_empty (noneAdded : events pool ys = []) (s : Sinsemilla) (old : Snapshot) :
    extend s pool old ys = some old := by simp [extend, commitments, noneAdded]

private theorem locate_eq : locate scope tree i = some w ↔
    NoteTree.Witness.lookup tree i = some w.path ∧ (events scope.pool scope.blocks)[i]? = some w.event := by
  cases w
  unfold locate
  cases NoteTree.Witness.lookup tree i <;> cases (events scope.pool scope.blocks)[i]? <;> simp [and_comm]

/-- The selected source, not a root-equation check, justifies every sibling.
The cache premise is explicit even for a supplied tree at the correct height. -/
theorem locate_iff (exact : rebuild s scope.pool scope.blocks = some tree) :
    locate scope tree i = some w ↔ Canonical scope i w := by
  obtain ⟨leaves, encoded, made⟩ := rebuild_iff.mp exact
  have rep := NoteTree.Witness.build_represents made
  rw [locate_eq, NoteTree.Witness.lookup_iff rep]
  constructor
  · rintro ⟨incl, atEvent⟩
    refine ⟨atEvent, ?_, leaves, encoded, incl⟩
    have cmx := congrArg (fun values : List Hash32 => values[i]?) encoded
    simpa only [commitments, List.getElem?_map, atEvent, incl.leaf, Option.map_some, Option.some.injEq] using cmx
  · rintro ⟨atEvent, _, original, source, incl⟩
    have same := Option.some.inj (((decode_iff _ _).mpr source).symm.trans ((decode_iff _ _).mpr encoded))
    exact ⟨same ▸ incl, atEvent⟩

theorem track_iff : track scope i = some t ↔ t.scope = scope ∧
    rebuild s scope.pool scope.blocks = some t.tree ∧ Canonical scope i t.witness := by
  cases t with
  | mk selected store w =>
    simp only [track, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Tracked.mk.injEq]
    constructor
    · rintro ⟨cache, exact, found, result, rfl, rfl, rfl⟩
      exact ⟨rfl, exact, (locate_iff exact).mp result⟩
    · rintro ⟨rfl, exact, ok⟩
      exact ⟨_, exact, _, (locate_iff exact).mpr ok, rfl, rfl, rfl⟩

theorem track_complete {leaves : List Node} (encoded : leaves.map encodeBase = commitments scope.pool scope.blocks)
    (valid : Supported scope i) : ∃ t, track scope i = some t := by
  have size : leaves.length = (events scope.pool scope.blocks).length := by
    simpa [commitments] using congrArg List.length encoded
  obtain ⟨store, made⟩ := (NoteTree.Witness.build_exists_iff (referenceMerge s) uncommitted depth leaves).2
    (size.symm ▸ valid.2)
  obtain ⟨path, result⟩ := (NoteTree.Witness.lookup_exists_iff (NoteTree.Witness.build_represents made) i).2
    (by rw [size]; exact valid.1)
  have exact := rebuild_iff.mpr ⟨leaves, encoded, made⟩
  let event := (events scope.pool scope.blocks)[i]'valid.1
  refine ⟨⟨scope, store, ⟨event, path⟩⟩, track_iff.mpr ⟨rfl, exact, (locate_iff exact).mp ?_⟩⟩
  exact locate_eq.mpr ⟨result, List.getElem?_eq_getElem valid.1⟩

theorem recheck_iff : recheck scope i w = true ↔ Canonical scope i w := by
  constructor
  · intro yes
    cases made : track scope i with
    | none => simp [recheck, made] at yes
    | some tracked =>
      have eq : tracked.witness = w := by simpa [recheck, made] using yes
      rw [← eq]
      exact (track_iff.mp made).2.2
  · intro ok
    obtain ⟨nodes, encoded, incl⟩ := ok.2.2
    have count : nodes.length = (events scope.pool scope.blocks).length := by
      simpa [commitments] using congrArg List.length encoded
    obtain ⟨tracked, made⟩ := track_complete (i := i) encoded ⟨by rw [← count]; exact incl.strict,
      by rw [← count]; exact incl.withinCapacity⟩
    have exact := (track_iff.mp made).2.1
    have same := Option.some.inj (((locate_iff exact).mpr (track_iff.mp made).2.2).symm.trans
      ((locate_iff exact).mpr ok))
    simp [recheck, made, same]

/-- Preserve the event itself through any number of appends, including empty
blocks, repeated commitment bytes, and exact-capacity trees. -/
theorem update_eq_track (made : track scope i = some t) (extra : List AcceptedOccurrence) :
    t.update extra = track { scope with blocks := scope.blocks ++ extra } i := by
  obtain ⟨rfl, exact, atEvent, _, _, _, incl⟩ := track_iff.mp made
  have prior := (List.getElem?_eq_some_iff.mp atEvent).1
  have stream : events t.scope.pool (t.scope.blocks ++ extra) =
      events t.scope.pool t.scope.blocks ++ events t.scope.pool extra := by simp [events, List.flatMap_append]
  simp only [Tracked.update, track, locate, ← rebuild_append, exact, Option.bind_some, incl.index,
    stream, List.getElem?_append_left prior, atEvent]
  cases extend s t.scope.pool t.tree extra with
  | none => rfl
  | some next =>
    simp only [bind, Option.bind_some]
    cases NoteTree.Witness.lookup next i <;> rfl

/-- Even when extra positive-height occurrences have no commitments for this
pool, retain the new cut, not just its root. -/
theorem update_no_events (made : track scope i = some t) (extra : List AcceptedOccurrence)
    (quiet : events scope.pool extra = []) :
    t.update extra = some { t with scope := { scope with blocks := scope.blocks ++ extra } } := by
  obtain ⟨rfl, exact, ok⟩ := track_iff.mp made
  have found := (locate_iff exact).mpr ok
  have lookup : NoteTree.Witness.lookup t.tree i = some t.witness.path := by
    simp only [locate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨_, read, _, _, eq⟩ := found
    rw [← eq]; exact read
  obtain ⟨_, _, incl⟩ := ok.2.2
  simp [Tracked.update, extend, commitments, quiet, NoteTree.Witness.append, t.tree.bound,
    NoteTree.Witness.appendSteps, incl.index, lookup]

theorem added_eq_track (made : track scope i = some t) (extra : List AcceptedOccurrence) (offset : Nat) :
    t.added extra offset = track { scope with blocks := scope.blocks ++ extra }
      ((events scope.pool scope.blocks).length + offset) := by
  obtain ⟨rfl, exact, _⟩ := track_iff.mp made
  simp only [Tracked.added, track, ← rebuild_append, exact, Option.bind_some, rebuild_count exact]

theorem update_split (made : track scope i = some t) (xs ys : List AcceptedOccurrence) :
    ((t.update xs).bind fun mid => mid.update ys) = t.update (xs ++ ys) := by
  rw [update_eq_track made (xs ++ ys)]
  cases first : t.update xs with
  | some mid =>
    rw [update_eq_track made] at first
    rw [Option.bind_some, update_eq_track first, List.append_assoc]
  | none =>
    rw [update_eq_track made] at first
    have present := (track_iff.mp made).2.2.1
    have strict := (List.getElem?_eq_some_iff.mp present).1
    have kept : i < (events scope.pool (scope.blocks ++ xs)).length := by
      simp only [events, List.flatMap_append, List.length_append] at *; omega
    have failed : rebuild s scope.pool (scope.blocks ++ xs) = none := by
      cases step : rebuild s scope.pool (scope.blocks ++ xs) with
      | none => rfl
      | some mid =>
        obtain ⟨_, encoded, _⟩ := rebuild_iff.mp step
        obtain ⟨_, success⟩ := track_complete (scope := { scope with blocks := scope.blocks ++ xs }) (i := i)
          encoded ⟨kept, by rw [← rebuild_count step]; exact mid.bound⟩
        rw [first] at success
        contradiction
    rw [← List.append_assoc]
    simp only [track, ← rebuild_append s scope.pool (scope.blocks ++ xs), failed]
    rfl

/-- A successful position identifies a complete original event with actual
coordinates. `Counterexample.sourceReadback` additionally reaches the raw
Action row under accepted-source provenance. -/
theorem Canonical.origin (ok : Canonical scope i w) :
    ∃ hit : Counterexample scope.pool scope.blocks 0 scope.cut w.event.action.nullifier,
      hit.event = w.event := by
  obtain ⟨block, member, event⟩ := List.mem_flatMap.mp (List.mem_of_getElem? ok.1)
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  exact ⟨⟨index, block, w.event, Nat.zero_le _, (List.getElem?_eq_some_iff.mp found).1, found, event, rfl⟩, rfl⟩

end Zcash.Chain.Historical.Witness
