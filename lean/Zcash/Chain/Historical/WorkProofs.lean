module

public import Zcash.Chain.Historical.WorkSpec
public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Header.CompactProofs
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Zcash.Validation.Historical Zcash.Header.Compact

theorem work_unique {bits a b : Nat} (ha : SourceCompactWork bits a)
    (hb : SourceCompactWork bits b) : a = b := by
  have a' := (workFor_eq_some_iff bits a).2 ha
  have b' := (workFor_eq_some_iff bits b).2 hb
  rw [a'] at b'
  exact Option.some.inj b'

theorem work_positive {bits work : Nat} (h : SourceCompactWork bits work) : 0 < work := by
  obtain ⟨target, ht, rfl⟩ := h
  have bound := ht.2.2.2.2
  apply Nat.div_pos
  · omega
  · omega

theorem genesis_header_work {profile block state} (h : GenesisOrigin profile block state) :
    SourceCompactWork block.nBits state.chainWork := by
  obtain ⟨work, hw, score, _⟩ := h.2.2.2.2.2.2.2
  rw [score]
  exact (workFor_eq_some_iff _ _).1 hw

theorem genesis_work {profile block state} (h : GenesisOrigin profile block state) :
    GenesisWork state state.chainWork := by
  obtain ⟨work, hw, score, headers, _⟩ := h.2.2.2.2.2.2.2
  refine ⟨block.nBits, ?_, ?_⟩
  · simp [headers]
  · rw [score]
    exact (workFor_eq_some_iff _ _).1 hw

theorem edge_work {sha hash edge} (h : Branch.SourceEdge sha hash edge) :
    ∃ work, EdgeWork edge work ∧ edge.after.chainWork = edge.before.chainWork + work := by
  have source := h.1
  have binding := source.binding
  obtain ⟨_, _, ⟨_, _, _, _, _, canonical, _⟩⟩ := source.admission.header
  obtain ⟨target, decoded, _⟩ := canonical
  change Zcash.Header.Compact.decodeCompact edge.result.commitments.projection.block.nBits = some target at decoded
  have blockEq : edge.result.prepared.block = edge.result.commitments.projection.block := binding.2.1
  have parentEq : edge.result.prepared.before = edge.before := binding.1
  have hw : Zcash.Header.Compact.workFor edge.result.prepared.block.nBits = some (2 ^ 256 / (target + 1)) := by
    rw [blockEq]
    simp [Zcash.Header.Compact.workFor, decoded]
  refine ⟨_, (workFor_eq_some_iff _ _).1 hw, ?_⟩
  have effects := (Branch.journal_of_source h).effects.1
  have score := effects.2.2.2.1
  change edge.after.chainWork = edge.result.prepared.before.chainWork + (Zcash.Header.Compact.workFor edge.result.prepared.block.nBits).getD 0 at score
  simpa [parentEq, hw] using score

theorem edge_strict {sha hash edge} (h : Branch.SourceEdge sha hash edge) :
    edge.before.chainWork < edge.after.chainWork := by
  obtain ⟨work, valid, score⟩ := edge_work h
  have positive := work_positive valid
  omega

theorem total_positive {path total} (h : SourceTotal path total) : 0 < total := by
  induction h with
  | genesis h =>
    obtain ⟨_, _, work⟩ := h
    exact work_positive work
  | step _ _ ih => omega

theorem stored_total {p : Branch.Interpreters} {path : Branch.Path}
    (h : Branch.Certified p path) : SourceTotal path path.state.chainWork := by
  induction h with
  | genesis initialized =>
    exact .genesis (genesis_work (initializeGenesis_success_origin _ _ _ _ initialized))
  | step history observed ih =>
    obtain ⟨work, valid, score⟩ := edge_work observed.source
    dsimp [Branch.Edge.after] at score ⊢
    rw [score]
    exact .step ih valid

theorem total_unique {path : Branch.Path} {a b : Nat}
    (ha : SourceTotal path a) (hb : SourceTotal path b) : a = b := by
  induction ha generalizing b with
  | genesis ga =>
    cases hb with
    | genesis gb =>
      obtain ⟨bits, eq, work⟩ := ga
      obtain ⟨bits', eq', work'⟩ := gb
      rw [eq] at eq'
      have : bits = bits' := Option.some.inj eq'
      subst bits'
      exact work_unique work work'
  | step previous edge ih =>
    cases hb with
    | step previous' edge' =>
      have := ih previous'
      have := work_unique edge edge'
      omega

end Zcash.Chain.Historical.Selection
