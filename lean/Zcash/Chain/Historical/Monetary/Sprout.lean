module

public import Zcash.Chain.Historical.LedgerProofs
public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Validation.Historical.ConcreteSproutHistoryProofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical

/-- The selected deployment, not a transaction version claimed by a producer. -/
def ActionEra (prepared : Prepared) : Prop := prepared.era = .nu6_3 ∨ prepared.era = .nu7

/-- The supported frozen reservoir scope. NU6.3 still allows V4 withdrawals,
so outside NU7 emptiness must be checked on the actual original block. -/
def SproutFrozen (block : Block) : Prop := ∀ tx ∈ block.transactions, tx.joinSplits = []

private theorem empty_of_count {txs : List Transaction}
    (empty : (sourceNu7ShieldedCounts txs).joinSplits = 0) :
    ∀ tx ∈ txs, tx.joinSplits = [] := by
  induction txs with
  | nil => simp
  | cons first rest ih =>
    simp only [sourceNu7ShieldedCounts] at empty
    intro tx member
    rcases List.mem_cons.mp member with rfl | later
    · exact List.length_eq_zero_iff.mp (by omega)
    · exact ih (by omega) tx later

theorem SproutFrozen.ofNu7 {before : State} {block : Block} {time fees deferred subsidy reserve}
    (admission : SourceBlockAdmission before block time .nu7 fees deferred subsidy reserve) :
    SproutFrozen block :=
  empty_of_count (admission.shieldedBudget rfl).2.2.2.1

private theorem fold_frozen {before : State} {height : Nat} {start finish : Fold} {txs : List Transaction}
    (fold : SourceOrdinaries before height start txs finish) (empty : ∀ tx ∈ txs, tx.joinSplits = []) :
    finish.sproutValueDelta = start.sproutValueDelta ∧ finish.sproutNullifiers = start.sproutNullifiers := by
  induction fold with
  | empty => exact ⟨rfl, rfl⟩
  | @append first middle last tx rest step _ ih =>
    have noWork := empty tx List.mem_cons_self
    have tail := ih (fun other h => empty other (List.mem_cons_of_mem _ h))
    have fresh := step.sproutFresh
    simp only [noWork, List.flatMap_nil] at fresh
    have frame : middle.sproutNullifiers = first.sproutNullifiers := by
      generalize first.sproutNullifiers = a at fresh ⊢
      generalize middle.sproutNullifiers = b at fresh ⊢
      cases fresh
      rfl
    exact ⟨tail.1.trans (by simpa [noWork] using step.sproutDelta), tail.2.trans frame⟩

/-- No claim about the prior hidden inventory is needed to preserve its public
reservoir. The amount and original nullifier namespace are both retained. -/
theorem SproutFrozen.installed {before after : State} {block : Block} {prepared : Prepared} {completion : Completion}
    (empty : SproutFrozen block) (bound : prepared.before = before)
    (fold : SourcePreparedFold before block prepared)
    (rules : SourceCompletionRules prepared completion after) :
    after.sprout.valueBalance = before.sprout.valueBalance ∧ after.sprout.nullifiers = before.sprout.nullifiers := by
  obtain ⟨_, ordinary, _, _, _, _, _, txs, _, _, _, _, _, _, ordinaries, _, nullifiers,
    _, _, _, _, _, delta, _⟩ := fold
  have frame := fold_frozen ordinaries (fun tx member => empty tx (by simp [txs, member]))
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨_, _, _, _, _, _, _, _, installed, value, _⟩ := effects
  have noDelta : prepared.sproutDelta = 0 := delta.trans frame.1
  exact ⟨by simpa [bound, noDelta] using value, installed.trans (nullifiers.trans frame.2)⟩

/-- Both active Action pools select the exact post-NU6.3 proof statement.
The NU7 deployment remains conditioned on the original supported admission. -/
theorem ActionEra.revision {prepared : Prepared} (era : ActionEra prepared)
    (pool : ActionAuthorization.Pool) : pool.revision prepared.era = some .postNu63 := by
  rcases era with h | h <;> cases pool <;>
    simp [ActionAuthorization.Pool.revision, h, Era.orchardCircuit, Era.hasIronwood]

end Zcash.Chain.Historical.Monetary
