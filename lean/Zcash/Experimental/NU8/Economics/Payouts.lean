module

public import Zcash.Experimental.NU8.Economics.Schedule

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Validation.Historical

/-- Read the physical vector, not the spendable index. A PQ key commitment
is not an encoding of a transparent script or a shielded recipient. -/
def eligible (row : Coins.Resolved) : List Output :=
  row.frame.outputs.filterMap fun
    | .legacy o => some ⟨o.value,o.scriptPubKey⟩
    | .pq _ => none

def Payouts (required : List CoinbaseOutputObligation) (rows : List Coins.Resolved) : Prop :=
  ∃ cb tail, rows = cb :: tail ∧
    SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch (eligible cb) required []

def consume (outputs : List Output) (required : List CoinbaseOutputObligation) :=
  outputs.foldl (init := required) fun remaining o =>
    consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch o) remaining

def paid (required : List CoinbaseOutputObligation) : List Coins.Resolved → Bool
  | [] => false
  | cb :: _ => (consume (eligible cb) required).isEmpty

private theorem single (o : Output) (before after : List CoinbaseOutputObligation) :
    consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch o) before = after ↔
    SourceConsumeCoinbaseOutput (SourceTransparentCoinbaseOutputMatch o) before after := by
  induction before generalizing after with
  | nil => simp [consumeCoinbaseOutputMatch, consumeCoinbaseOutputMatch.remove,
      SourceConsumeCoinbaseOutput, eq_comm]
  | cons x xs ih =>
    have match_iff : transparentCoinbaseOutputMatch o x = true ↔ SourceTransparentCoinbaseOutputMatch o x := by
      cases x <;> simp [transparentCoinbaseOutputMatch, SourceTransparentCoinbaseOutputMatch,
        transparentFundingMatch, SourceTransparentFundingMatch, and_assoc]
    rw [SourceConsumeCoinbaseOutput, ← match_iff]
    cases h : transparentCoinbaseOutputMatch o x with
    | true => simp [consumeCoinbaseOutputMatch, consumeCoinbaseOutputMatch.remove, h,eq_comm]
    | false =>
      have skip : consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch o) (x :: xs) =
          x :: consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch o) xs := by
        unfold consumeCoinbaseOutputMatch
        cases e : consumeCoinbaseOutputMatch.remove (transparentCoinbaseOutputMatch o) xs <;>
          simp [consumeCoinbaseOutputMatch.remove, h, e]
      simp [skip, ← ih, eq_comm]

theorem consume_iff (outputs : List Output) (before after : List CoinbaseOutputObligation) :
    consume outputs before = after ↔
      SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch outputs before after := by
  induction outputs generalizing before with
  | nil => simp [consume,SourceConsumeCoinbaseOutputs,eq_comm]
  | cons o os ih =>
    rw [SourceConsumeCoinbaseOutputs]
    simp only [← single, ← ih, exists_eq_left']
    rfl

theorem paid_iff (required rows) : paid required rows = true ↔ Payouts required rows := by
  cases rows <;> simp [paid,Payouts,← consume_iff]

end Zcash.Experimental.NU8.Economics
