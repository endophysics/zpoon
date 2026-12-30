module

public import Zcash.Types
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types

/-- Pools with opened inventories. An unopened Sprout reservoir is separate. -/
inductive ShieldedPool where
  | sapling | orchard | ironwood
  deriving DecidableEq

/-- A position in one pool's tree on the creator's branch. Neither equal
commitment bytes nor the same position on a sibling branch identify a note. -/
structure Occurrence where
  pool : ShieldedPool
  creator : Hash32
  position : Nat
  deriving DecidableEq

structure Note where
  occurrence : Occurrence
  commitment : Hash32
  value : Nat
  deriving DecidableEq

structure Spend where
  pool : ShieldedPool
  nullifier : Hash32
  value : Nat
  origin : Option Occurrence
  deriving DecidableEq

def Spend.key (row : Spend) : ShieldedPool × Hash32 := (row.pool, row.nullifier)

/-- A zero Spend still inserts its serialized nullifier but need not consume
an accounting occurrence, even if a witness identifies a leaf. -/
def Spend.consumed (row : Spend) : Option Occurrence :=
  if row.value = 0 then none else row.origin

structure Batch where
  spends : List Spend
  creations : List Note

structure Inventory where
  creations : List Note
  spends : List Spend

def Note.amount (pool : ShieldedPool) (note : Note) : Nat :=
  if note.occurrence.pool = pool then note.value else 0

def Spend.amount (pool : ShieldedPool) (row : Spend) : Nat :=
  if row.pool = pool then row.value else 0

def Batch.delta (batch : Batch) (pool : ShieldedPool) : Int :=
  ((batch.creations.map (Note.amount pool)).sum : Int) - (batch.spends.map (Spend.amount pool)).sum

/-- The declarations here contain only post-cut spends. The opening and
unspentness of initial notes at their actual cut are certified separately. -/
def Inventory.initial (notes : List Note) : Inventory := ⟨notes, []⟩

def Inventory.advance (before : Inventory) (batch : Batch) : Inventory :=
  ⟨before.creations ++ batch.creations, before.spends ++ batch.spends⟩

def Inventory.outstanding (inventory : Inventory) : List Note :=
  inventory.creations.filter fun note =>
    !(inventory.spends.any fun row => decide (row.consumed = some note.occurrence))

/-- This counts accounting resources, not notes anyone is known to control. -/
def Inventory.value (inventory : Inventory) (pool : ShieldedPool) : Nat :=
  (inventory.outstanding.map (Note.amount pool)).sum

def Spend.Matches (row : Spend) (note : Note) : Prop :=
  row.origin = some note.occurrence ∧ row.pool = note.occurrence.pool ∧ row.value = note.value

structure Inventory.Valid (inventory : Inventory) : Prop where
  creations : (inventory.creations.map Note.occurrence).Nodup
  fresh : (inventory.spends.map Spend.key).Nodup
  «matches» : ∀ s ∈ inventory.spends, 0 < s.value → ∃ n ∈ inventory.creations, s.Matches n

/-- Supply source-order freshness and the binding/nullifier implication on
these actual openings, not a premise that the selected note is outstanding.
`binding` does not forbid two compatible rows for one occurrence; source
nullifier freshness will prove that such a history cannot contain them. -/
structure Inventory.Step (before : Inventory) (batch : Batch) : Prop where
  creations : ((before.creations ++ batch.creations).map Note.occurrence).Nodup
  fresh : ((before.spends ++ batch.spends).map Spend.key).Nodup
  «matches» : ∀ s ∈ batch.spends, 0 < s.value → ∃ n ∈ before.creations, s.Matches n
  binding : ∀ a ∈ batch.spends, ∀ b ∈ before.spends ++ batch.spends, ∀ id,
    a.consumed = some id → b.consumed = some id → a.key = b.key

namespace Inventory

@[simp] theorem outstanding_initial (notes : List Note) : (initial notes).outstanding = notes := by
  simp [initial, outstanding]

theorem initial_valid {notes : List Note} (unique : (notes.map Note.occurrence).Nodup) :
    (initial notes).Valid := ⟨unique, List.nodup_nil, by simp [initial]⟩

theorem value_nonnegative (inventory : Inventory) (pool : ShieldedPool) :
    0 ≤ (inventory.value pool : Int) := Int.natCast_nonneg _

theorem mem_outstanding {inventory : Inventory} {note : Note} :
    note ∈ inventory.outstanding ↔
      note ∈ inventory.creations ∧ ∀ s ∈ inventory.spends, s.consumed ≠ some note.occurrence := by
  simp [outstanding]

/-- Filtering keeps creator order, including repeated commitment bytes. -/
theorem outstanding_sublist (inventory : Inventory) : inventory.outstanding.Sublist inventory.creations :=
  List.filter_sublist

theorem creation_at {before : Inventory} {batch : Batch} {i : Nat} {n : Note}
    (atRow : batch.creations[i]? = some n) :
    (before.advance batch).creations[before.creations.length + i]? = some n := by
  simpa [advance, List.getElem?_append_right (Nat.le_add_right _ _)] using atRow

theorem spend_at {before : Inventory} {batch : Batch} {i : Nat} {s : Spend}
    (atRow : batch.spends[i]? = some s) :
    (before.advance batch).spends[before.spends.length + i]? = some s := by
  simpa [advance, List.getElem?_append_right (Nat.le_add_right _ _)] using atRow

theorem Step.valid {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : before.Valid) : (before.advance batch).Valid := by
  refine ⟨h.creations, h.fresh, ?_⟩
  intro s member positive
  rcases List.mem_append.mp member with past | current
  · obtain ⟨n, hn, compatible⟩ := prior.matches s past positive
    exact ⟨n, List.mem_append_left _ hn, compatible⟩
  · obtain ⟨n, hn, compatible⟩ := h.matches s current positive
    exact ⟨n, List.mem_append_left _ hn, compatible⟩

theorem Step.no_reconsume {before : Inventory} {batch : Batch} (h : before.Step batch)
    {s old : Spend} {id : Occurrence} (current : s ∈ batch.spends) (earlier : old ∈ before.spends)
    (consumes : s.consumed = some id) : old.consumed ≠ some id := by
  intro spent
  have same := h.binding s current old (List.mem_append_left _ earlier) id consumes spent
  have fresh := h.fresh
  rw [List.map_append] at fresh
  exact (List.nodup_append.mp fresh).2.2 _ (List.mem_map_of_mem earlier) _
    (List.mem_map_of_mem current) same.symm

/-- A positive Spend matches a live prior occurrence. No prior-live premise
was needed; an earlier use of that occurrence would repeat its actual key. -/
theorem Step.positive_outstanding {before : Inventory} {batch : Batch} (h : before.Step batch)
    {s : Spend} (atSpend : s ∈ batch.spends) (positive : 0 < s.value) :
    ∃ note ∈ before.outstanding, s.Matches note := by
  obtain ⟨note, atNote, opening⟩ := h.matches s atSpend positive
  have consumed : s.consumed = some note.occurrence := by
    simp [Spend.consumed, Nat.ne_of_gt positive, opening.1]
  exact ⟨note, mem_outstanding.mpr ⟨atNote, fun _ old => h.no_reconsume atSpend old consumed⟩, opening⟩

/-- Within the batch the index, not membership as a set, distinguishes uses. -/
theorem Step.same_consumption_index {before : Inventory} {batch : Batch} (h : before.Step batch)
    {a b : Spend} {i j : Nat} {id : Occurrence}
    (first : batch.spends[i]? = some a) (second : batch.spends[j]? = some b)
    (useA : a.consumed = some id) (useB : b.consumed = some id) : i = j := by
  have same := h.binding a (List.mem_of_getElem? first) b
    (List.mem_append_right _ (List.mem_of_getElem? second)) id useA useB
  have fresh := h.fresh
  rw [List.map_append] at fresh
  have unique := (List.nodup_append.mp fresh).2.1
  have left : (batch.spends.map Spend.key)[i]? = some a.key := by simp [first]
  have right : (batch.spends.map Spend.key)[j]? = some a.key := by simp [second, same]
  exact (unique.getElem?_inj (List.getElem?_eq_some_iff.mp left).1).mp (left.trans right.symm)

private theorem fresh_consumed {rows : List Spend} (fresh : (rows.map Spend.key).Nodup)
    (binding : ∀ a ∈ rows, ∀ b ∈ rows, ∀ id,
      a.consumed = some id → b.consumed = some id → a.key = b.key) :
    (rows.filterMap Spend.consumed).Nodup := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨newKey, restFresh⟩ := List.nodup_cons.mp fresh
    have tail := ih restFresh fun a ha b hb => binding a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    cases chosen : row.consumed with
    | none => simpa [List.filterMap_cons, chosen] using tail
    | some id =>
      simp only [List.filterMap_cons, chosen, List.nodup_cons]
      refine ⟨?_, tail⟩
      intro taken
      obtain ⟨old, member, consumed⟩ := List.mem_filterMap.mp taken
      have same := binding row (by simp) old (List.mem_cons_of_mem _ member) id chosen consumed
      exact newKey (same.symm ▸ List.mem_map_of_mem member)

theorem Step.consumptions_nodup {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : (before.spends.filterMap Spend.consumed).Nodup) :
    ((before.advance batch).spends.filterMap Spend.consumed).Nodup := by
  have fresh := h.fresh
  rw [List.map_append] at fresh
  simp only [advance, List.filterMap_append, List.nodup_append]
  refine ⟨prior, fresh_consumed (List.nodup_append.mp fresh).2.1 ?_, ?_⟩
  · intro a ha b hb
    exact h.binding a ha b (List.mem_append_right _ hb)
  · intro a old b current eq
    obtain ⟨earlier, he, spent⟩ := List.mem_filterMap.mp old
    obtain ⟨later, hl, consumes⟩ := List.mem_filterMap.mp current
    exact h.no_reconsume hl he (eq.symm ▸ consumes) spent

private theorem filter_spend (before : Inventory) (row : Spend) :
    (before.advance ⟨[row], []⟩).outstanding = before.outstanding.filter
      (fun note => decide (row.consumed ≠ some note.occurrence)) := by
  simp only [outstanding, advance, List.append_nil, List.any_append, List.any_cons,
    List.any_nil, Bool.or_false, Bool.not_or, List.filter_filter, decide_not, Bool.and_comm]

private theorem remove_value {rows : List Note} {n : Note} (inRows : n ∈ rows)
    (unique : (rows.map Note.occurrence).Nodup) (pool : ShieldedPool) :
    ((rows.filter fun x => decide (n.occurrence ≠ x.occurrence)).map (Note.amount pool)).sum
      + n.amount pool = (rows.map (Note.amount pool)).sum := by
  induction rows with
  | nil => simp at inRows
  | cons head tail ih =>
    obtain ⟨distinct, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp inRows with rfl | inTail
    · have keep : (tail.filter fun x => decide (n.occurrence ≠ x.occurrence)) = tail :=
        List.filter_eq_self.mpr fun _ hx => decide_eq_true fun eq =>
          distinct (eq ▸ List.mem_map_of_mem hx)
      have drop : decide (n.occurrence ≠ n.occurrence) = false := by simp
      simp only [List.filter_cons, drop, Bool.false_eq_true, ite_false, keep, List.map_cons, List.sum_cons,
        Nat.add_comm]
    · have apart : n.occurrence ≠ head.occurrence :=
        fun eq => distinct (eq ▸ List.mem_map_of_mem inTail)
      have sum := ih inTail rest
      simp only [List.filter_cons, decide_eq_true apart, ite_true, List.map_cons, List.sum_cons]
      omega

private theorem one_spend {before : Inventory} {row : Spend}
    (prior : before.Valid)
    (live : 0 < row.value → ∃ note ∈ before.outstanding, row.Matches note)
    (pool : ShieldedPool) :
    (before.advance ⟨[row], []⟩).value pool + row.amount pool = before.value pool := by
  unfold value
  rw [filter_spend]
  by_cases zero : row.value = 0
  · simp [Spend.consumed, Spend.amount, zero]
  · obtain ⟨note, inRows, origin, samePool, val⟩ := live (Nat.pos_of_ne_zero zero)
    have unique := prior.creations.sublist (before.outstanding_sublist.map Note.occurrence)
    rw [show row.consumed = some note.occurrence by simp [Spend.consumed, zero, origin]]
    simpa [Spend.amount, samePool, val, Note.amount] using remove_value inRows unique pool

private theorem spend_sequence {before : Inventory} {rows : List Spend}
    (prior : before.Valid) (h : before.Step ⟨rows, []⟩) (pool : ShieldedPool) :
    (before.advance ⟨rows, []⟩).value pool + (rows.map (Spend.amount pool)).sum = before.value pool := by
  induction rows generalizing before with
  | nil => simp [advance]
  | cons row rest ih =>
    let next := before.advance ⟨[row], []⟩
    have split : before.spends ++ row :: rest = next.spends ++ rest := by simp [next, advance]
    have firstFresh : (next.spends.map Spend.key).Nodup := by
      have fresh := h.fresh
      change ((before.spends ++ row :: rest).map Spend.key).Nodup at fresh
      rw [split, List.map_append] at fresh
      exact (List.nodup_append.mp fresh).1
    have first : before.Step ⟨[row], []⟩ := by
      refine ⟨h.creations, firstFresh, ?_, ?_⟩
      · intro s selected
        exact h.matches s (List.mem_cons.mpr (.inl (List.mem_singleton.mp selected)))
      · intro a inA b inB id useA useB
        apply h.binding a (List.mem_cons.mpr (.inl (List.mem_singleton.mp inA))) b _ id useA useB
        change b ∈ before.spends ++ row :: rest
        rw [split]
        exact List.mem_append_left _ inB
    have nextValid := first.valid prior
    have trailing : next.Step ⟨rest, []⟩ := by
      refine ⟨by simpa [next, advance] using h.creations, ?_, ?_, ?_⟩
      · change ((next.spends ++ rest).map Spend.key).Nodup
        rw [← split]
        exact h.fresh
      · intro s selected positive
        simpa [next, advance] using h.matches s (List.mem_cons_of_mem _ selected) positive
      · intro a inA b inB id useA useB
        have belongs : b ∈ before.spends ++ row :: rest := split.symm ▸ inB
        exact h.binding a (List.mem_cons_of_mem _ inA) b belongs id useA useB
    have later := ih nextValid trailing
    have now := one_spend (row := row) prior (first.positive_outstanding (by simp)) pool
    have both : next.advance ⟨rest, []⟩ = before.advance ⟨row :: rest, []⟩ := by
      simp [next, advance]
    rw [both] at later
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem Step.creations_unspent {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : before.Valid) {note : Note} (member : note ∈ batch.creations) :
    ∀ s ∈ before.spends ++ batch.spends, s.consumed ≠ some note.occurrence := by
  intro s inserted consumed
  have positive : 0 < s.value := by
    by_contra hz
    have zero : s.value = 0 := by omega
    simp [Spend.consumed, zero] at consumed
  have matched : ∃ n ∈ before.creations, s.Matches n :=
    (List.mem_append.mp inserted).elim (fun old => prior.matches s old positive)
      (fun new => h.matches s new positive)
  obtain ⟨old, earlier, origin, _, _⟩ := matched
  have same : old.occurrence = note.occurrence := by
    simpa [Spend.consumed, Nat.ne_of_gt positive, origin] using consumed
  have unique := h.creations
  rw [List.map_append] at unique
  exact (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem earlier) _
    (List.mem_map_of_mem member) same

/-- New rows are appended in source order, even if zero-valued or their
commitments equal earlier rows. Only selected past occurrences are removed. -/
theorem Step.outstanding_append {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : before.Valid) :
    (before.advance batch).outstanding =
      (before.advance ⟨batch.spends, []⟩).outstanding ++ batch.creations := by
  simp only [outstanding, advance, List.filter_append, List.append_nil]
  congr 1
  apply List.filter_eq_self.mpr
  intro note member
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro s selected eq
  exact h.creations_unspent prior member s selected (of_decide_eq_true eq)

/-- The installed-delta adapter identifies `batch.delta` with the original
public pool delta; the inventory identity itself follows from consumption. -/
theorem Step.value_change {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : before.Valid) (pool : ShieldedPool) :
    ((before.advance batch).value pool : Int) = (before.value pool : Int) + batch.delta pool := by
  have oldUnique := prior.creations
  have spend := spend_sequence (rows := batch.spends) prior
    ⟨by simpa using oldUnique, h.fresh, h.matches, h.binding⟩ pool
  unfold value at spend ⊢
  rw [h.outstanding_append prior, List.map_append, List.sum_append]
  unfold Batch.delta
  omega

theorem Step.value_frame {before : Inventory} {batch : Batch} (h : before.Step batch)
    (prior : before.Valid) (pool : ShieldedPool)
    (noSpends : ∀ s ∈ batch.spends, s.pool ≠ pool)
    (noCreations : ∀ n ∈ batch.creations, n.occurrence.pool ≠ pool) :
    (before.advance batch).value pool = before.value pool := by
  have emptySum {α : Type} (f : α → Nat) (xs : List α) (zeros : ∀ x ∈ xs, f x = 0) :
      (xs.map f).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [zeros x (by simp), ih (fun y hy => zeros y (List.mem_cons_of_mem _ hy))]
  have new := emptySum (Note.amount pool) batch.creations fun n hn => by simp [Note.amount, noCreations n hn]
  have old := emptySum (Spend.amount pool) batch.spends fun s hs => by simp [Spend.amount, noSpends s hs]
  have value := h.value_change prior pool
  simp [Batch.delta, new, old] at value
  omega

/-- This sequence is branch-local and chronological; common-prefix
restriction and suffix reapplication select a new inventory, rather than
mutating a global cumulative spend list. -/
inductive Path : Inventory → List Batch → Inventory → Prop where
  | nil : Path before [] before
  | cons : before.Step batch → Path (before.advance batch) batches after →
      Path before (batch :: batches) after

theorem Path.valid {before : Inventory} {batches : List Batch} {after : Inventory}
    (path : Path before batches after) (prior : before.Valid) : after.Valid := by
  induction path with
  | nil => exact prior
  | cons step _ ih => exact ih (step.valid prior)

theorem Path.consumptions_nodup {before : Inventory} {batches : List Batch} {after : Inventory}
    (path : Path before batches after) (prior : (before.spends.filterMap Spend.consumed).Nodup) :
    (after.spends.filterMap Spend.consumed).Nodup := by
  induction path with
  | nil => exact prior
  | cons step _ ih => exact ih (step.consumptions_nodup prior)

/-- Across a complete branch from an initial cut, each consumed occurrence
appears once, not once per block or per distinct commitment encoding. -/
theorem Path.initial_consumptions_nodup {notes : List Note} {batches : List Batch} {after : Inventory}
    (path : Path (initial notes) batches after) : (after.spends.filterMap Spend.consumed).Nodup :=
  path.consumptions_nodup List.nodup_nil

theorem Path.value_change {before : Inventory} {batches : List Batch} {after : Inventory}
    (path : Path before batches after) (prior : before.Valid) (pool : ShieldedPool) :
    (after.value pool : Int) = (before.value pool : Int) + (batches.map (fun b => b.delta pool)).sum := by
  induction path with
  | nil => simp
  | cons step _ ih => rw [ih (step.valid prior), step.value_change prior]; simp [Int.add_assoc]

theorem Path.append {before middle after : Inventory} {leading suffix : List Batch}
    (first : Path before leading middle) (rest : Path middle suffix after) :
    Path before (leading ++ suffix) after := by
  induction first with
  | nil => exact rest
  | cons step _ ih => exact .cons step (ih rest)

theorem Path.split {before after : Inventory} {leading suffix : List Batch}
    (path : Path before (leading ++ suffix) after) :
    ∃ middle, Path before leading middle ∧ Path middle suffix after := by
  induction leading generalizing before with
  | nil => exact ⟨before, .nil, path⟩
  | cons batch leading ih =>
    cases path with
    | cons step rest =>
      obtain ⟨middle, first, last⟩ := ih rest
      exact ⟨middle, .cons step first, last⟩

theorem Path.ordered {before after : Inventory} {batches : List Batch}
    (path : Path before batches after) :
    after.creations = before.creations ++ batches.flatMap Batch.creations ∧
    after.spends = before.spends ++ batches.flatMap Batch.spends := by
  induction path with
  | nil => simp
  | cons _ _ ih => simpa [advance, List.append_assoc] using ih

end Inventory
end Zcash.Chain.Historical.Monetary
