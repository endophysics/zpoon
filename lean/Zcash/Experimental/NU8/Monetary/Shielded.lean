module

public import Zcash.Experimental.NU8.Monetary.Inventory
public import Zcash.Experimental.NU8.Monetary.Opening

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Validation.Historical.ShieldedInventory (Exact fresh_exact_nodup)
open Acceptance (State Scope Transition Fidelity)

/-- Independent facts about one installed edge. The update consumes only
preceding occurrences, and its values have the installed pool increments. -/
structure ShieldedStep (q : Scope) (after : State) (before : Inventory) (b : Batch) : Prop where
  update : before.Step b
  balance : ∀ pool, poolBalance pool after = poolBalance pool q.before + b.delta pool
  tracked : Tracked after (before.advance b)

theorem ShieldedStep.agreement {q after before b} (step : ShieldedStep q after before b)
    (prior : before.Valid) (pool : ShieldedPool) :
    ((before.advance b).value pool : Int) - (before.value pool : Int) =
      poolBalance pool after - poolBalance pool q.before := by
  have actual := step.balance pool
  have assets := step.update.value_change prior pool
  omega

def OpeningFamily.batch {m q after build c w r a trees mmr p}
    (_ : Transition m q after build c w r a trees mmr)
    (family : OpeningFamily p c.prepared.proposal.rows) (origins : ShieldedPool → Hash32 → Option Occurrence) : Batch :=
  Monetary.batch q.before c.prepared.block.headerId family.rows origins

/-- Installed source and finite openings determine the batch; only the
per-occurrence opening/authority relation is used to discharge consumption. -/
theorem OpeningFamily.installed {m q after build c w r a trees mmr p before origins authority}
    (step : Transition m q after build c w r a trees mmr)
    (family : OpeningFamily p c.prepared.proposal.rows)
    (fidelity : Fidelity m q.before) (tracked : Tracked q.before before) (valid : before.Valid)
    (opened : ∀ x ∈ before.spends ++ (family.batch step origins).spends, 0 < x.value →
      ∃ n ∈ before.creations, OpenedConsumption authority x n) :
    ShieldedStep q after before (family.batch step origins) := by
  have weights := family.readback
  have keys (pool : ShieldedPool) : (family.rows pool).spends.map Prod.fst =
      ShieldedState.Inventory.keys (statePool pool) w.effects.rows := by
    rw [step.events, ← inputWords_stream, (weights pool).nullifiers_eq]
  have leaves (pool : ShieldedPool) : leafCount pool after = leafCount pool q.before +
      (family.rows pool).outputs.length := by
    have lengths := congrArg List.length (weights pool).commitments_eq
    rw [outputWords_stream] at lengths
    simp only [List.length_map] at lengths
    rw [lengths, ← step.events]
    exact installed_counts step fidelity pool
  have exactKeys (pool : ShieldedPool) : ∃ old,
      Exact (nullifiers pool q.before) old ∧
      Exact (nullifiers pool after) (old ++ (family.rows pool).spends.map Prod.fst) ∧
      (old ++ (family.rows pool).spends.map Prod.fst).Nodup := by
    obtain ⟨tbl, fresh, same⟩ := installed_fresh step pool
    obtain ⟨old, exact, unique⟩ := tracked.exact pool
    rw [← keys pool] at fresh
    obtain ⟨next, distinct⟩ := fresh_exact_nodup fresh exact unique
    exact ⟨old, exact, fun k v => (same k v).trans (next k v), distinct⟩
  have newKeys (pool : ShieldedPool) : ((family.rows pool).spends.map Prod.fst).Nodup ∧
      ∀ key ∈ (family.rows pool).spends.map Prod.fst, (nullifiers pool q.before)[key]? = none := by
    obtain ⟨old, exact, _, unique⟩ := exactKeys pool
    obtain ⟨_, current, apart⟩ := List.nodup_append.mp unique
    exact ⟨current, fun k hit => (exact.absent_iff k).mpr fun prior => apart _ prior _ hit rfl⟩
  refine ⟨⟨batch_creations_fresh valid tracked, batch_keys_fresh valid tracked newKeys, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro x member positive
    obtain ⟨n, hn, h⟩ := opened x (List.mem_append_right _ member) positive
    exact ⟨n, hn, h.matched⟩
  · intro x hx y hy id first second
    have positive {s : Spend} (h : s.consumed = some id) : 0 < s.value := by
      by_contra neg
      have zero : s.value = 0 := by omega
      simp [Spend.consumed, zero] at h
    obtain ⟨_, _, h⟩ := opened x (List.mem_append_right _ hx) (positive first)
    obtain ⟨_, _, h'⟩ := opened y hy (positive second)
    exact h.sameKey h' first second
  · intro pool
    rw [OpeningFamily.batch, batch_delta, ← (weights pool).balance_eq, ← step.events]
    have actual := installed_balance step pool
    omega
  · intro note member
    rcases List.mem_append.mp member with earlier | current
    · have h := tracked.creations note earlier
      rw [leaves]
      omega
    · obtain ⟨pool, index, pair, atPair, rfl⟩ := batch_creation current
      have bound := (List.getElem?_eq_some_iff.mp atPair).1
      change leafCount pool q.before + index < leafCount pool after
      rw [leaves]
      omega
  · intro spend member
    rcases List.mem_append.mp member with earlier | current
    · obtain ⟨_, old, next, _⟩ := exactKeys spend.pool
      exact (next.contains_iff _).mpr (List.mem_append_left _ ((old.contains_iff _).mp (tracked.spends spend earlier)))
    · obtain ⟨pool, pair, atPair, rfl⟩ := batch_spend current
      obtain ⟨_, _, next, _⟩ := exactKeys pool
      exact (next.contains_iff _).mpr (List.mem_append_right _ (List.mem_map_of_mem atPair))
  · intro pool
    obtain ⟨_, _, exact, unique⟩ := exactKeys pool
    exact ⟨_, exact, unique⟩

end Zcash.Experimental.NU8.Monetary
