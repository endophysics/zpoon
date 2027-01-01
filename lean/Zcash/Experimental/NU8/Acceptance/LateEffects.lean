module

public import Zcash.Experimental.NU8.Acceptance.Effects
public import Zcash.Experimental.NU8.Economics.Exec
public import Zcash.Experimental.NU8.ShieldedState.InventoryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateState

open Zcash.Pools Zcash.Validation.Historical ShieldedState

/-- The order matters: a failing Orchard rule precedes inventory and tree checks.
Only the prefix of this occurrence is required to satisfy the restriction. -/
structure Restricted (rows : List Events) (row : Events) : Prop where
  earlier : ∃ pre post, rows = pre ++ row :: post ∧ ∀ r ∈ pre, OrchardRule r
  invalid : ¬ OrchardRule row

private theorem Restricted.first {rows row} (h : Restricted rows row) :
    rows.find? (fun r => !decide (OrchardRule r)) = some row := by
  obtain ⟨⟨pre, post, rfl, prior⟩, bad⟩ := h
  induction pre with
  | nil => simp [bad]
  | cons a rest ih =>
    have good := prior a (by simp)
    have tail := ih (fun r mem => prior r (List.mem_cons_of_mem _ mem))
    simpa [good] using tail

private theorem all_clear {rows : List Events} (prior : ∀ r ∈ rows, OrchardRule r) :
    rows.find? (fun r => !decide (OrchardRule r)) = none := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have good := prior a (by simp)
    simp [List.find?, good, ih (fun r mem => prior r (List.mem_cons_of_mem _ mem))]

/-- Lookup is in the owning parent's anchors. Freshness is the ordered
source relation, including insertions earlier in this same block. -/
def Anchored (s : State) (rows : List Events) (p : Pool) : Prop :=
  Inventory.anchorsPresent p rows = true ∧
  Inventory.AnchorsKnown (p.parent s.asState) (anchors p rows)

def Fresh (s : State) (rows : List Events) (p : Pool) : Prop :=
  ∃ next, SourceFreshEntries (p.parent s.asState).nullifiers (Inventory.keys p rows) next

inductive InventoryRefusal (s : State) (rows : List Events) : Inventory.Error → Prop where
  | saplingAnchor (missing : ¬ Anchored s rows .sapling) : InventoryRefusal s rows (.anchor .sapling)
  | orchardAnchor (sap : Anchored s rows .sapling) (missing : ¬ Anchored s rows .orchard) :
      InventoryRefusal s rows (.anchor .orchard)
  | ironwoodAnchor (sap : Anchored s rows .sapling) (orc : Anchored s rows .orchard)
      (missing : ¬ Anchored s rows .ironwood) : InventoryRefusal s rows (.anchor .ironwood)
  | saplingDuplicate (prior : ∀ p, Anchored s rows p) (bad : ¬ Fresh s rows .sapling) :
      InventoryRefusal s rows (.duplicate .sapling)
  | orchardDuplicate (prior : ∀ p, Anchored s rows p) (sap : Fresh s rows .sapling)
      (bad : ¬ Fresh s rows .orchard) : InventoryRefusal s rows (.duplicate .orchard)
  | ironwoodDuplicate (prior : ∀ p, Anchored s rows p) (sap : Fresh s rows .sapling)
      (orc : Fresh s rows .orchard) (bad : ¬ Fresh s rows .ironwood) :
      InventoryRefusal s rows (.duplicate .ironwood)

private theorem anchor_value (s rows p) :
    (Inventory.anchorsPresent p rows && Inventory.checkAnchors (p.parent s.asState) (anchors p rows)) =
      true ↔ Anchored s rows p := by
  rw [Bool.and_eq_true, Inventory.checkAnchors_iff]; rfl

private theorem fresh_insert {s rows p} (h : Fresh s rows p) :
    ∃ next, Inventory.insertFresh (p.parent s.asState).nullifiers (Inventory.keys p rows) = some next := by
  obtain ⟨next, source⟩ := h
  exact ⟨next, (Inventory.insertFresh_iff ..).mpr source⟩

private theorem duplicate {s rows p} (h : ¬ Fresh s rows p) :
    Inventory.insertFresh (p.parent s.asState).nullifiers (Inventory.keys p rows) = none := by
  cases found : Inventory.insertFresh (p.parent s.asState).nullifiers (Inventory.keys p rows) with
  | none => rfl
  | some next => exact False.elim (h ⟨next, (Inventory.insertFresh_iff ..).mp found⟩)

theorem InventoryRefusal.check {s rows e} (h : InventoryRefusal s rows e) :
    Inventory.check s.asState rows = .error e := by
  have hs := anchor_value s rows .sapling
  have ho := anchor_value s rows .orchard
  have hi := anchor_value s rows .ironwood
  simp only [Pool.parent] at hs ho hi
  cases h with
  | saplingAnchor bad =>
    rw [Inventory.check, Bool.eq_false_iff.mpr (mt hs.mp bad)]; rfl
  | orchardAnchor sap bad =>
    rw [Inventory.check, hs.mpr sap, Bool.eq_false_iff.mpr (mt ho.mp bad)]; rfl
  | ironwoodAnchor sap orc bad =>
    rw [Inventory.check, hs.mpr sap, ho.mpr orc, Bool.eq_false_iff.mpr (mt hi.mp bad)]; rfl
  | saplingDuplicate prior bad =>
    have dup := duplicate bad
    simp only [Pool.parent] at dup
    rw [Inventory.check, hs.mpr (prior _), ho.mpr (prior _), hi.mpr (prior _)]
    simp [Inventory.checkedInsert, dup, bind, Except.bind]
  | orchardDuplicate prior sap bad =>
    obtain ⟨_, first⟩ := fresh_insert sap
    have dup := duplicate bad
    simp only [Pool.parent] at first dup
    rw [Inventory.check, hs.mpr (prior _), ho.mpr (prior _), hi.mpr (prior _)]
    simp [Inventory.checkedInsert, first, dup, bind, Except.bind]
  | ironwoodDuplicate prior sap orc bad =>
    obtain ⟨_, first⟩ := fresh_insert sap
    obtain ⟨_, second⟩ := fresh_insert orc
    have dup := duplicate bad
    simp only [Pool.parent] at first second dup
    rw [Inventory.check, hs.mpr (prior _), ho.mpr (prior _), hi.mpr (prior _)]
    simp [Inventory.checkedInsert, first, second, dup, bind, Except.bind]

/-- A field that cannot be decoded in its own pool. Equal commitments at
different source intervals do not identify the same failing occurrence. -/
def BadField {α : Type} (decode : Zcash.Types.Hash32 → Option α) (sites : List Site) (bad : Site) : Prop :=
  ∃ pre post, sites = pre ++ bad :: post ∧
    (∀ site ∈ pre, ∃ node, decode site.field.value = some node) ∧ decode bad.field.value = none

private theorem bad_field {α : Type} {decode : Zcash.Types.Hash32 → Option α}
    {sites bad} (h : BadField decode sites bad) (leaf : Site → Except Trees.Error α)
    (fault : Site → Trees.Error)
    (read : ∀ site, leaf site = match decode site.field.value with
      | some node => .ok node | none => .error (fault site)) :
    sites.mapM leaf = .error (fault bad) := by
  obtain ⟨pre, post, rfl, valid, invalid⟩ := h
  induction pre with
  | nil => simp [List.mapM_cons, read bad, invalid, bind, Except.bind]
  | cons a rest ih =>
    obtain ⟨node, ha⟩ := valid a (by simp)
    have tail := ih (fun r mem => valid r (List.mem_cons_of_mem _ mem))
    simp [List.mapM_cons, read a, ha, tail, bind, Except.bind]

/-- The checked parent is an earlier gate. The limit is the protocol
capacity, not the staged compressor's request ceiling. -/
inductive ModernRefusal (pool : NoteTreeOccurrences.Pool) (parent : NotePoolState)
    (sites : List Site) : Trees.Error → Prop where
  | capacity {fr} (prior : NoteTreeValidation.checkParent pool parent = .ok fr)
      (full : fr.count + sites.length > Orchard.NoteTree.capacity Orchard.NoteTree.depth) :
      ModernRefusal pool parent sites (.modern (.capacity pool))
  | encoding {fr site} (prior : NoteTreeValidation.checkParent pool parent = .ok fr)
      (room : fr.count + sites.length ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth)
      (bad : BadField Orchard.Statement.decodeBase sites site) :
      ModernRefusal pool parent sites (.modern (.commitmentEncoding pool site.ordinal site.field.index))

theorem ModernRefusal.check {pool parent sites e} (h : ModernRefusal pool parent sites e) :
    Trees.prepareModern pool parent sites = .error e := by
  cases h with
  | capacity prior full => simp [Trees.prepareModern, prior, full, Except.mapError, bind, Except.bind]; rfl
  | encoding prior room bad =>
    have refused := bad_field bad (Trees.modernLeaf pool)
      (fun s => .modern (.commitmentEncoding pool s.ordinal s.field.index)) (fun s => by
        unfold Trees.modernLeaf; cases Orchard.Statement.decodeBase s.field.value <;> rfl)
    simp [Trees.prepareModern, prior, Nat.not_lt_of_ge room, refused, Except.mapError, bind, Except.bind]

inductive TreeRefusal (s : State) (rows : List Events) : Trees.Error → Prop where
  | saplingCapacity {fr} (parent : SaplingTreeValidation.checkParent s.profile s.sapling = .ok fr)
      (full : fr.count + (commitments .sapling rows).length > Orchard.NoteTree.capacity Sapling.NoteTree.depth) :
      TreeRefusal s rows (.sapling .capacity)
  | saplingEncoding {fr site} (parent : SaplingTreeValidation.checkParent s.profile s.sapling = .ok fr)
      (room : fr.count + (commitments .sapling rows).length ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth)
      (bad : BadField Sapling.Statement.decodeBase (commitments .sapling rows) site) :
      TreeRefusal s rows (.sapling (.commitmentEncoding site.ordinal site.field.index))
  | action {fr leaves e} (parent : SaplingTreeValidation.checkParent s.profile s.sapling = .ok fr)
      (room : fr.count + (commitments .sapling rows).length ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth)
      (prior : (commitments .sapling rows).mapM Trees.saplingLeaf = .ok leaves)
      (bad : ModernRefusal .orchard s.orchard (commitments .orchard rows) e ∨
        ((∃ old, Trees.prepareModern .orchard s.orchard (commitments .orchard rows) = .ok old) ∧
          ModernRefusal .ironwood s.ironwood (commitments .ironwood rows) e)) : TreeRefusal s rows e

theorem TreeRefusal.check {s rows e} (h : TreeRefusal s rows e)
    (sap : (commitments .sapling rows).length ≤ SaplingTreeStaged.maxCommitments)
    (modern : (commitments .orchard rows).length + (commitments .ironwood rows).length ≤
      NoteTreeStaged.maxCommitments) : Trees.prepare s.asState rows = .error e := by
  have sb := Nat.not_lt_of_ge sap
  have mb := Nat.not_lt_of_ge modern
  cases h with
  | saplingCapacity parent full =>
    simp [Trees.prepare, State.asState, sb, mb, parent, full, bind, Except.bind, Except.mapError]; rfl
  | saplingEncoding parent room bad =>
    have refused := bad_field bad Trees.saplingLeaf
      (fun i => .sapling (.commitmentEncoding i.ordinal i.field.index)) (fun i => by
        unfold Trees.saplingLeaf; cases Sapling.Statement.decodeBase i.field.value <;> rfl)
    simp [Trees.prepare, State.asState, sb, mb, parent, Nat.not_lt_of_ge room, refused, bind,
      Except.bind, Except.mapError]
  | action parent room prior bad =>
    rcases bad with bad | ⟨⟨_, before⟩, bad⟩
    · simp [Trees.prepare, State.asState, sb, mb, parent, Nat.not_lt_of_ge room, prior, bad.check,
        bind, Except.bind, Except.mapError]
    · simp [Trees.prepare, State.asState, sb, mb, parent, Nat.not_lt_of_ge room, prior, before,
        bad.check, bind, Except.bind, Except.mapError]

abbrev rowsOf (c : Economics.Candidate) := c.prepared.proposal.rows.map events

/-- Reached only on the already resolved, original proposal. Neither a
successful effects check nor a complete source-validity witness is an input. -/
inductive Defect (s : State) (rows : List Events) : Failure → Prop where
  | restriction {row} (bad : Restricted rows row) : Defect s rows (.rejected (.orchardRestriction row.ordinal))
  | inventory {e} (prior : ∀ row ∈ rows, OrchardRule row) (bad : InventoryRefusal s rows e) :
      Defect s rows (.rejected (.inventory e))
  | tree {fresh e} (prior : ∀ row ∈ rows, OrchardRule row) (inventory : Inventory.Valid s.asState rows fresh)
      (sap : (commitments .sapling rows).length ≤ SaplingTreeStaged.maxCommitments)
      (modern : (commitments .orchard rows).length + (commitments .ironwood rows).length ≤
        NoteTreeStaged.maxCommitments) (bad : TreeRefusal s rows e) : Defect s rows (treeFailure e)

structure EffectsRefusal (q : Scope) (c : Economics.Candidate) (f : Failure) : Prop where
  activeS : q.before.sapling.active = true
  activeO : q.before.orchard.active = true
  activeI : q.before.ironwood.active = true
  defect : Defect q.before (rowsOf c) f

theorem EffectsRefusal.check {q c f} (h : EffectsRefusal q c f) : effects q.before c.prepared = .error f := by
  have active := h.activeS
  have orc := h.activeO
  have iron := h.activeI
  cases h.defect with
  | restriction bad =>
    simp only [effects, active, orc, iron, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bad.first, bind, Except.bind]; rfl
  | inventory prior bad =>
    simp only [effects, active, orc, iron, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      all_clear prior, bad.check, bind, Except.bind, Except.mapError]; rfl
  | tree prior inventory sap modern bad =>
    simp only [effects, active, orc, iron, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      all_clear prior, (Inventory.check_iff ..).mpr inventory, bad.check sap modern,
      bind, Except.bind, Except.mapError]

end Zcash.Experimental.NU8.Acceptance.LateState
