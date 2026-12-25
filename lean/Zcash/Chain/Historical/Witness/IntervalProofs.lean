module

public import Zcash.Chain.Historical.Witness.IntervalExec
public import Zcash.Chain.Historical.ShieldedHistoryProofs
public import Zcash.Validation.Historical.MixedBlockProjectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)
open ShieldedEvents ShieldedHistory ShieldedInventory
open Zcash.Pools.Orchard.Historical (Action Bundle)

/-- The selected occurrence alone refutes absence; the final whole-history
nullifier map is neither inspected nor sufficient for this implication. -/
theorem Counterexample.not_absent {pool blocks a b key} (hit : Counterexample pool blocks a b key) :
    ¬ Absent pool blocks a b key :=
  fun absent => absent.2.2 _ _ hit.lower hit.upper hit.atBlock _ hit.inBlock hit.keyEq

theorem Counterexample.membership {pool blocks a b key} (hit : Counterexample pool blocks a b key) :
    hit.occurrence ∈ blocks ∧ hit.event ∈ events pool blocks :=
  ⟨List.mem_of_getElem? hit.atBlock, List.mem_flatMap.mpr
    ⟨hit.occurrence, List.mem_of_getElem? hit.atBlock, hit.inBlock⟩⟩

private theorem event_coordinates_from {pool height start transactions event}
    (member : event ∈ blockEventsFrom pool height start transactions) :
    event.pool = pool ∧ event.height = height ∧
      ∃ (offset : Nat) (tx : Transaction) (bundle : Bundle),
        event.transactionIndex = start + offset ∧ transactions[offset]? = some tx ∧
        pool.projected tx = some bundle ∧ bundle.actions[event.actionIndex]? = some event.action := by
  induction transactions generalizing start with
  | nil => simp [blockEventsFrom] at member
  | cons tx rest ih =>
      rcases List.mem_append.mp member with earlier | later
      · cases selected : pool.projected tx with
        | none => simp [transactionEvents, selected] at earlier
        | some bundle =>
            simp only [transactionEvents, selected] at earlier
            obtain ⟨index, found⟩ := List.getElem?_of_mem earlier
            rw [actionsFrom_at] at found
            cases atAction : bundle.actions[index]? with
            | none => simp [atAction] at found
            | some action =>
                simp only [atAction, Option.map_some, Option.some.injEq, Nat.zero_add] at found
                subst event
                exact ⟨rfl, rfl, 0, tx, bundle, by simp, rfl, selected, atAction⟩
      · obtain ⟨owner, recordedHeight, offset, origin, bundle, coordinate, atTx, selected, atAction⟩ :=
          ih (start := start + 1) later
        refine ⟨owner, recordedHeight, offset + 1, origin, bundle, ?_, atTx, selected, atAction⟩
        omega

/-- The coordinates read back in the same original projected transaction
and Action, not another occurrence with the same nullifier bytes. -/
theorem Counterexample.coordinates {pool blocks a b key} (hit : Counterexample pool blocks a b key) :
    hit.event.pool = pool ∧ hit.event.height = hit.occurrence.height ∧
      ∃ (tx : Transaction) (bundle : Bundle),
        hit.occurrence.block.transactions[hit.event.transactionIndex]? = some tx ∧
        pool.projected tx = some bundle ∧ bundle.actions[hit.event.actionIndex]? = some hit.event.action := by
  obtain ⟨owner, height, offset, tx, bundle, coordinate, atTx, selected, atAction⟩ :=
    event_coordinates_from (start := 0) hit.inBlock
  exact ⟨owner, height, tx, bundle, by simpa only [coordinate, Nat.zero_add] using atTx, selected, atAction⟩

theorem Counterexample.height_eq {pool blocks a b key} (hit : Counterexample pool blocks a b key)
    (chronological : CheckedHistory.Chronological blocks) : hit.event.height = hit.blockIndex + 1 :=
  hit.coordinates.2.1.trans (chronological _ _ hit.atBlock)

/-- An accepted source trace reads the same nullifier and commitment out of
the owning component in the original serialized block at the hit's ordinal. -/
theorem Counterexample.sourceReadback {sha hash pool blocks state a b key}
    (hit : Counterexample pool blocks a b key) (history : SourceHistory sha hash blocks state) :
    hit.event.height = hit.blockIndex + 1 ∧
    ∃ projection tx bundle txView plan view tail row,
      projection.block = hit.occurrence.block ∧
      MixedBlockProjection.Source sha hash ⟨hit.occurrence.raw, 0, hit.occurrence.raw.size⟩ projection ∧
      projection.block.transactions[hit.event.transactionIndex]? = some tx ∧
      projection.view.transactions[hit.event.transactionIndex]? = some txView ∧ plan.view = txView ∧
      MixedBlockProjection.TransactionSource sha hash hit.event.transactionIndex [plan] [tx] ∧
      pool.projected tx = some bundle ∧ bundle.actions[hit.event.actionIndex]? = some hit.event.action ∧
      component plan pool = some view ∧ view.tail = some tail ∧
      view.actions[hit.event.actionIndex]? = some row ∧ row.nullifier = key ∧
      row.cmx = hit.event.action.commitment ∧ tail.anchor = bundle.anchor := by
  obtain ⟨projection, projected, source⟩ := history.originalAt hit.atBlock
  obtain ⟨_, _, tx, bundle, atTx, selected, atAction⟩ := hit.coordinates
  rw [← projected] at atTx
  have within : hit.event.transactionIndex < projection.view.transactions.length := by
    rw [source.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let txView := projection.view.transactions[hit.event.transactionIndex]
  have atView : projection.view.transactions[hit.event.transactionIndex]? = some txView :=
    List.getElem?_eq_getElem within
  obtain ⟨plan, original, planned, atOriginal, role⟩ := source.transaction_at_role atView
  have same := Option.some.inj (atOriginal.symm.trans atTx)
  subst original
  obtain ⟨view, tail, row, componentAt, tailAt, rowAt, nullifier, commitment, anchor⟩ :=
    sourceActionAt role pool selected atAction
  exact ⟨hit.height_eq history.chronological.2, projection, tx, bundle, txView, plan, view, tail, row,
    projected, source, atTx, atView, planned, role, selected, atAction, componentAt, tailAt, rowAt,
    nullifier.symm.trans hit.keyEq, commitment.symm, anchor.symm⟩

/-- The checker returns absence exactly when the independent relation holds.
Invalid bounds, including reversed or saturating slices, cannot succeed. -/
theorem query_absent_iff {pool blocks a b key} :
    (∃ cert, query pool blocks a b key = .absent cert) ↔ Absent pool blocks a b key := by
  constructor
  · rintro ⟨cert, _⟩
    exact cert.absent
  · intro absent
    cases result : query pool blocks a b key with
    | invalidBounds => exact False.elim ((query_invalid_iff.mp result) ⟨absent.1, absent.2.1⟩)
    | present hit => exact False.elim (hit.not_absent absent)
    | absent cert => exact ⟨cert, rfl⟩

theorem query_present_iff {pool blocks a b key} :
    (∃ hit, query pool blocks a b key = .present hit) ↔
      (a ≤ b ∧ b ≤ blocks.length) ∧ Nonempty (Counterexample pool blocks a b key) := by
  constructor
  · rintro ⟨hit, found⟩
    have bounds : a ≤ b ∧ b ≤ blocks.length := Decidable.byContradiction fun invalid => by
      rw [query_invalid_iff.mpr invalid] at found
      cases found
    exact ⟨bounds, ⟨hit⟩⟩
  · rintro ⟨bounds, ⟨hit⟩⟩
    cases result : query pool blocks a b key with
    | invalidBounds => exact False.elim (query_invalid_iff.mp result bounds)
    | present found => exact ⟨found, rfl⟩
    | absent cert => exact False.elim (hit.not_absent cert.absent)

theorem recheckCertificate_iff {blocks : List AcceptedOccurrence} {request : IntervalRequest} :
    (∃ cert, recheckCertificate blocks request = some cert) ↔
      Absent request.pool blocks request.a request.b request.key := by
  rw [← query_absent_iff]
  cases result : query request.pool blocks request.a request.b request.key <;>
    simp [recheckCertificate, result]

theorem recheckJoin_iff {blocks : List AcceptedOccurrence} {left right : IntervalRequest} :
    (∃ cert, recheckJoin blocks left right = some cert) ↔
      (left.b = right.a ∧ left.a ≤ left.b ∧ right.a ≤ right.b ∧
        left.pool = right.pool ∧ left.key = right.key) ∧
      Absent left.pool blocks left.a right.b left.key := by
  unfold recheckJoin
  split
  · rename_i connected
    exact (recheckCertificate_iff (blocks := blocks) (request := ⟨left.pool, left.a, right.b, left.key⟩)).trans
      ⟨fun absent => ⟨connected, absent⟩, And.right⟩
  · simp [*]

theorem Absent.empty {pool blocks a key} (within : a ≤ blocks.length) : Absent pool blocks a a key :=
  ⟨Nat.le_refl _, within, fun _ _ lower upper _ => False.elim ((Nat.not_lt_of_ge lower) upper)⟩

theorem Absent.restrict {pool blocks a b key} (absent : Absent pool blocks a b key)
    {c d : Nat} (lower : a ≤ c) (ordered : c ≤ d) (upper : d ≤ b) : Absent pool blocks c d key :=
  ⟨ordered, Nat.le_trans upper absent.2.1, fun _ _ start stop =>
    absent.2.2 _ _ (Nat.le_trans lower start) (Nat.lt_of_lt_of_le stop upper)⟩

theorem Absent.adjacent {pool blocks a b c key} (lower : a ≤ b) (upper : b ≤ c) :
    Absent pool blocks a b key ∧ Absent pool blocks b c key ↔ Absent pool blocks a c key := by
  constructor
  · rintro ⟨left, right⟩
    refine ⟨Nat.le_trans lower upper, right.2.1, ?_⟩
    intro index occurrence start stop atBlock
    by_cases inLeft : index < b
    · exact left.2.2 _ _ start inLeft atBlock
    · exact right.2.2 _ _ (Nat.le_of_not_gt inLeft) stop atBlock
  · intro joined
    exact ⟨joined.restrict (Nat.le_refl _) lower upper, joined.restrict lower upper (Nat.le_refl _)⟩

/-- Transport needs equality of the original prefix, including the last
occurrence before the ending cut. Equal heights or roots do not suffice. -/
theorem Absent.transport {pool blocks replacement a b key} (absent : Absent pool blocks a b key)
    (shared : blocks.take b = replacement.take b) : Absent pool replacement a b key := by
  have lengths := congrArg List.length shared
  rw [List.length_take_of_le absent.2.1, List.length_take] at lengths
  refine ⟨absent.1, by omega, ?_⟩
  intro index occurrence lower upper atBlock
  have atShared := congrArg (fun prefixBlocks : List AcceptedOccurrence => prefixBlocks[index]?) shared
  simp only [List.getElem?_take_of_lt upper] at atShared
  exact absent.2.2 _ _ lower upper (atShared.trans atBlock)

theorem Absent.append {pool blocks a b key} (absent : Absent pool blocks a b key) (extension : List AcceptedOccurrence) :
    Absent pool (blocks ++ extension) a b key :=
  absent.transport (List.take_append_of_le_length absent.2.1).symm

theorem Absent.append_iff {pool blocks extension a b key} (within : b ≤ blocks.length) :
    Absent pool (blocks ++ extension) a b key ↔ Absent pool blocks a b key :=
  ⟨fun absent => absent.transport (List.take_append_of_le_length within), fun absent => absent.append extension⟩

/-- Relative cuts of the appended list are rebased onto the exact source
sequence. The original event fields, including height, are unchanged. -/
theorem Absent.append_shift_iff {pool blocks extension a b key} :
    Absent pool (blocks ++ extension) (blocks.length + a) (blocks.length + b) key ↔
      Absent pool extension a b key := by
  constructor
  · intro absent
    have bound := absent.2.1
    rw [List.length_append] at bound
    refine ⟨by have := absent.1; omega, by omega, ?_⟩
    intro index occurrence lower upper atBlock
    exact absent.2.2 (blocks.length + index) occurrence (by omega) (by omega)
      (by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
  · intro absent
    refine ⟨by have := absent.1; omega, by rw [List.length_append]; have := absent.2.1; omega, ?_⟩
    intro index occurrence lower upper atBlock
    have offset : blocks.length ≤ index := by omega
    rw [List.getElem?_append_right offset] at atBlock
    exact absent.2.2 _ _ (by omega) (by omega) atBlock

/-- Extend an interval that reached the old tip using absence on the actual
appended occurrences. Absence of the old interval alone cannot cover them. -/
theorem Absent.extend_iff {pool blocks extension a key} (lower : a ≤ blocks.length) :
    Absent pool (blocks ++ extension) a (blocks ++ extension).length key ↔
      Absent pool blocks a blocks.length key ∧ Absent pool extension 0 extension.length key := by
  rw [← Absent.adjacent lower (by simp : blocks.length ≤ (blocks ++ extension).length),
    Absent.append_iff (Nat.le_refl _), List.length_append]
  have shifted : Absent pool (blocks ++ extension) blocks.length (blocks.length + extension.length) key ↔
      Absent pool extension 0 extension.length key := by
    simpa only [Nat.add_zero] using
      (Absent.append_shift_iff (pool := pool) (blocks := blocks) (extension := extension)
        (a := 0) (b := extension.length) (key := key))
  rw [shifted]

def Certificate.empty {pool blocks a key} (within : a ≤ blocks.length) : Certificate pool blocks a a key :=
  ⟨Absent.empty within⟩

def Certificate.restrict {pool blocks a b key} (cert : Certificate pool blocks a b key)
    {c d : Nat} (lower : a ≤ c) (ordered : c ≤ d) (upper : d ≤ b) : Certificate pool blocks c d key :=
  ⟨cert.absent.restrict lower ordered upper⟩

def Certificate.join {pool blocks a b c key} (left : Certificate pool blocks a b key)
    (right : Certificate pool blocks b c key) : Certificate pool blocks a c key :=
  ⟨(Absent.adjacent left.absent.1 right.absent.1).mp ⟨left.absent, right.absent⟩⟩

def Certificate.transport {pool blocks replacement a b key} (cert : Certificate pool blocks a b key)
    (shared : blocks.take b = replacement.take b) : Certificate pool replacement a b key :=
  ⟨cert.absent.transport shared⟩

def Certificate.append {pool blocks a b key} (cert : Certificate pool blocks a b key)
    (extension : List AcceptedOccurrence) : Certificate pool (blocks ++ extension) a b key :=
  ⟨cert.absent.append extension⟩

def Certificate.extend {pool blocks extension a key} (cert : Certificate pool blocks a blocks.length key)
    (new : Certificate pool extension 0 extension.length key) :
    Certificate pool (blocks ++ extension) a (blocks ++ extension).length key :=
  ⟨(Absent.extend_iff cert.absent.1).mpr ⟨cert.absent, new.absent⟩⟩

theorem Absent.parentKeys {pool blocks key} (parent : Absent pool blocks 0 blocks.length key) :
    key ∉ (events pool blocks).map (fun event => event.action.nullifier) := by
  intro member
  obtain ⟨event, fromStream, keyEq⟩ := List.mem_map.mp member
  obtain ⟨occurrence, fromHistory, fromBlock⟩ := List.mem_flatMap.mp fromStream
  obtain ⟨index, atBlock⟩ := List.getElem?_of_mem fromHistory
  exact parent.2.2 index occurrence (Nat.zero_le _) (List.getElem?_eq_some_iff.mp atBlock).1 atBlock event fromBlock keyEq

/-- A complete parent interval and absence among preceding candidate Actions
supply the existing `SourceFreshEntries.add` lookup premise at this actual
ordered Action. For a supplied map, exactness at insertion is separate. -/
theorem candidateFresh {pool blocks} {block : Block} {transactionIndex actionIndex : Nat}
    {tx : Transaction} {bundle : Bundle} {action : Action}
    {cut : HashSet} (parent : Absent pool blocks 0 blocks.length action.nullifier)
    (atTx : block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action)
    (earlier : action.nullifier ∉ (precedingCandidate pool (blocks.length + 1) block transactionIndex actionIndex).map
      (fun event => event.action.nullifier))
    (inventory : Exact cut ((events pool blocks ++ precedingCandidate pool (blocks.length + 1)
      block transactionIndex actionIndex).map (fun event => event.action.nullifier))) :
    (blockEvents pool (blocks.length + 1) block)[candidatePosition pool (blocks.length + 1)
      block transactionIndex actionIndex]? = some ⟨pool, blocks.length + 1, transactionIndex, actionIndex, action⟩ ∧
    cut[action.nullifier]? = none := by
  refine ⟨blockEvents_at pool (blocks.length + 1) block atTx selected atAction, (inventory.absent_iff _).mpr ?_⟩
  rw [List.map_append, List.mem_append]
  exact fun found => found.elim parent.parentKeys earlier

/-- When the full parent and the preceding candidate insertions come from
source, the exact cut inventory is derived rather than supplied. The actual
candidate height is the successor of this complete parent. -/
theorem candidateFreshFromHistory {sha hash pool blocks before} {block : Block} {transactionIndex actionIndex : Nat}
    {tx : Transaction} {bundle : Bundle} {action : Action}
    {cut : HashSet} (history : SourceHistory sha hash blocks before)
    (parent : Absent pool blocks 0 blocks.length action.nullifier)
    (atTx : block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action)
    (earlier : action.nullifier ∉ (precedingCandidate pool (before.height + 1) block transactionIndex actionIndex).map
      (fun event => event.action.nullifier))
    (insertions : SourceFreshEntries (poolState pool before).nullifiers
      ((precedingCandidate pool (before.height + 1) block transactionIndex actionIndex).map
        (fun event => event.action.nullifier)) cut) :
    (blockEvents pool (before.height + 1) block)[candidatePosition pool (before.height + 1)
      block transactionIndex actionIndex]? = some ⟨pool, before.height + 1, transactionIndex, actionIndex, action⟩ ∧
    cut[action.nullifier]? = none := by
  have height := history.chronological.1
  have owning := history.inventory pool
  have inventory := (fresh_exact_nodup insertions owning.nullifiers owning.unique).1
  have exactCut : Exact cut ((events pool blocks ++ precedingCandidate pool (blocks.length + 1)
      block transactionIndex actionIndex).map (fun event => event.action.nullifier)) := by
    simpa only [height, List.map_append] using inventory
  simpa only [height] using candidateFresh parent atTx selected atAction (by simpa only [height] using earlier) exactCut

end Zcash.Chain.Historical.Witness
