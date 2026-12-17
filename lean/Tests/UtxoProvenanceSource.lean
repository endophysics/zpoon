module

import Zcash.Validation.Historical.UtxoOperationsProofs

namespace Tests.UtxoProvenanceSource

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance

private def original : Creation :=
  ⟨⟨7, 2, 1⟩, ⟨⟨BitVec.ofNat 256 73, 1⟩, ⟨41, ByteArray.mk #[0x51]⟩, 7, false, 4⟩⟩

private def live : Trace := [.create original]
private def spent : Trace := .spend ⟨8, 1, 0⟩ original :: live
private def input : TxInput := ⟨original.coin.point, 0, ByteArray.empty⟩

/-- An empty map satisfies the lookup-implies-live direction, but is not a
model of the same trace once its one actual live output must be installed. -/
theorem omission_countermodel :
    (∀ key coin, (∅ : UtxoTable)[key]? = some coin →
      ∃ origin, Live live origin ∧ origin.coin.point = key ∧ origin.coin = coin) ∧
    ¬ Inventory live (∅ : UtxoTable) := by
  refine ⟨by simp, ?_⟩
  intro inventory
  have found := (inventory.lookup original.coin.point original.coin).mpr ⟨original, .inl rfl, rfl, rfl⟩
  simp at found

/-- Conversely an invented nonempty table vacuously covers all live outputs
of an empty history; lookup in the unchanged independent relation detects it. -/
theorem invention_countermodel :
    let table := (∅ : UtxoTable).insert original.coin.point original.coin
    (∀ key coin, (∃ origin, Live [] origin ∧ origin.coin.point = key ∧ origin.coin = coin) → table[key]? = some coin) ∧
    ¬ Inventory [] table := by
  refine ⟨by simp [Live], ?_⟩
  intro inventory
  have found := (inventory.lookup original.coin.point original.coin).mp (by simp)
  simp [Live] at found

/-- A real source relation selects the original output at the first cut. A
second occurrence of the same input cannot use the already-consumed coin. -/
theorem one_spend_not_two (consensus : Consensus) :
    Resolve consensus 8 1 0 live [input] spent [original] ∧
    ¬ ∃ after origins, Resolve consensus 8 1 0 live [input, input] after origins := by
  refine ⟨.spend (.inl rfl) rfl (.inl rfl) (.empty 1 spent), ?_⟩
  rintro ⟨after, origins, twice⟩
  cases twice with
  | spend first _ _ rest =>
    have firstEq : _ = original := first.elim id False.elim
    subst_vars
    cases rest with
    | spend second _ _ _ =>
      obtain ⟨retained, different⟩ := second
      exact retained.elim different False.elim

end Tests.UtxoProvenanceSource
