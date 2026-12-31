module

public import Zcash.Experimental.NU8.Selection.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical

theorem exact_replay (s : Book) (tip : Tip) :
    (ticket s tip).withinCapacity (replacement s.current.active tip.path).length = true :=
  (within_capacity_iff ..).mpr (Nat.le_refl _)

theorem one_short (s : Book) (tip : Tip) (n : Nat)
    (h : (replacement s.current.active tip.path).length = n + 1) :
    (ticket s tip).withinCapacity n = false ∧ (ticket s tip).withinCapacity (n + 1) = true := by
  simp [Ticket.withinCapacity, replacement_cost, h]

-- Supplied-state separation only: no assertion that these paths are reachable.
-- The phase and sequence hypotheses retain the actual publication boundary.
theorem boundary_positive (p : Path) : Matches p p := by
  exact ⟨rfl, RetainedCore.Phase.ConsensusEq.refl p.image.phase⟩

theorem boundary_fdldf (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (different : a.fdldf ≠ b.fdldf) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq, different]

theorem boundary_entries (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (different : a.entries ≠ b.entries) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq, different]

theorem boundary_reserve (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (different : a.nsmValueBalance ≠ b.nsmValueBalance) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq, different]

theorem boundary_anchor (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (different : a.sprout.anchors.toList ≠ b.sprout.anchors.toList) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq,
    Branch.SproutEq, different]

theorem boundary_nullifier (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (different : a.sapling.nullifiers.toList ≠ b.sapling.nullifiers.toList) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq,
    Branch.NotePoolEq, different]

theorem boundary_sequence (p q : Path) (different : sequence p ≠ sequence q) :
    ¬ Matches p q := by
  simp [Matches, different]

theorem original_source_separates (p q : Path) (f g : Frame)
    (left : p.frames = [f]) (right : q.frames = [g])
    (different : f.request.block.source ≠ g.request.block.source) : ¬ Matches p q := by
  apply boundary_sequence
  simp [sequence, left, right, different]

theorem original_order_separates (p q : Path) (f g : Frame)
    (left : p.frames = [f,g]) (right : q.frames = [g,f])
    (different : f.request.block.source ≠ g.request.block.source) : ¬ Matches p q := by
  apply boundary_sequence
  simp [sequence, left, right, different, Ne.symm different]

theorem matching_reserve_interpretation (p q : Path) (a b : State)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (matching : Matches p q) : a.reserve = b.reserve := by
  simp only [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq] at matching
  rcases matching with ⟨_, profile, height, _, _, _, _, _, _, _, _, _, _, _, _, reserve, _⟩
  simp [State.reserve, profile, height, reserve]

theorem finish_accepts_matching (s : Book) (t : Tip) (out : Outcome)
    (success : out.failure = none) (matching : Matches out.published.active t.path) :
    (finish s t out).status = .published := by
  simp [finish, success, matching]

theorem finish_refuses_mismatch (s : Book) (t : Tip) (out : Outcome)
    (success : out.failure = none) (different : ¬ Matches out.published.active t.path) :
    (finish s t out).status = .mismatch ∧ (finish s t out).book.current.active = s.current.active := by
  simp [finish, success, different]

-- These singleton enumerations deliberately leave tip, work, height, and all
-- other observations unconstrained. Keys and stored values are both observed.
theorem payload_separates (p q : Path) (a b : State) (key : Zcash.Types.OutPoint)
    (c d : Zcash.Experimental.NU8.Coins.Coin)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.entries = [(key,c)]) (hb : b.entries = [(key,d)])
    (different : c.payload ≠ d.payload) : ¬ Matches p q := by
  apply boundary_entries p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  have coins : c = d := by simpa using equal
  exact different (congrArg (·.payload) coins)

theorem creator_separates (p q : Path) (a b : State) (key : Zcash.Types.OutPoint)
    (c d : Zcash.Experimental.NU8.Coins.Coin)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.entries = [(key,c)]) (hb : b.entries = [(key,d)])
    (different : c.created ≠ d.created) : ¬ Matches p q := by
  apply boundary_entries p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  have coins : c = d := by simpa using equal
  exact different (congrArg (·.created) coins)

theorem anchor_value_separates (p q : Path) (a b : State)
    (key : Zcash.Types.Hash32) (x y : Zcash.Validation.Historical.TreeState)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.sprout.anchors.toList = [(key,x)]) (hb : b.sprout.anchors.toList = [(key,y)])
    (different : x ≠ y) : ¬ Matches p q := by
  apply boundary_anchor p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  exact different (by simpa using equal)

theorem anchor_key_separates (p q : Path) (a b : State)
    (x y : Zcash.Types.Hash32) (value : Zcash.Validation.Historical.TreeState)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.sprout.anchors.toList = [(x,value)]) (hb : b.sprout.anchors.toList = [(y,value)])
    (different : x ≠ y) : ¬ Matches p q := by
  apply boundary_anchor p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  exact different (by simpa using equal)

theorem nullifier_value_separates (p q : Path) (a b : State)
    (key x y : Zcash.Types.Hash32)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.sapling.nullifiers.toList = [(key,x)]) (hb : b.sapling.nullifiers.toList = [(key,y)])
    (different : x ≠ y) : ¬ Matches p q := by
  apply boundary_nullifier p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  exact different (by simpa using equal)

theorem nullifier_key_separates (p q : Path) (a b : State)
    (x y value : Zcash.Types.Hash32)
    (hp : p.image.phase = .modern a) (hq : q.image.phase = .modern b)
    (ha : a.sapling.nullifiers.toList = [(x,value)]) (hb : b.sapling.nullifiers.toList = [(y,value)])
    (different : x ≠ y) : ¬ Matches p q := by
  apply boundary_nullifier p q a b hp hq
  intro equal
  rw [ha, hb] at equal
  exact different (by simpa using equal)

end Zcash.Experimental.NU8.Selection
