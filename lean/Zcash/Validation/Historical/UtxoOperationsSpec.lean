module

public import Zcash.Pools.Transparent.Historical.ProvenanceSpec
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Network.Historical

def creation (tx : Transaction) (height txOrdinal index : Nat) (coinbase : Bool)
    (output : Output) (bounded : index < UInt32.size) : Creation where
  location := ⟨height, txOrdinal, index⟩
  coin := ⟨⟨tx.hash, UInt32.ofNatLT index bounded⟩, output, height, coinbase, tx.version⟩

/-- Ordered consumption from the live inventory at each input cut. -/
inductive Resolve (consensus : Consensus) (height txOrdinal : Nat) :
    Nat → Trace → List TxInput → Trace → List Creation → Prop where
  | empty (index : Nat) (trace : Trace) : Resolve consensus height txOrdinal index trace [] trace []
  | spend {index trace input inputs after coins origin} :
      Live trace origin → origin.coin.point = input.point → SourceMature consensus height origin.coin →
      Resolve consensus height txOrdinal (index + 1)
        (.spend ⟨height, txOrdinal, index⟩ origin :: trace) inputs after coins →
      Resolve consensus height txOrdinal index trace (input :: inputs) after (origin :: coins)

/-- Install exactly the eligible outputs, preserving serialized ordinals across skips. -/
inductive Insert (tx : Transaction) (height txOrdinal : Nat) (coinbase : Bool) :
    Nat → Trace → List Output → Trace → Prop where
  | empty (index : Nat) (trace : Trace) : Insert tx height txOrdinal coinbase index trace [] trace
  | skip {index trace output outputs after} : ¬SourceSpendable output →
      Insert tx height txOrdinal coinbase (index + 1) trace outputs after →
      Insert tx height txOrdinal coinbase index trace (output :: outputs) after
  | insert {index trace output outputs after} (bounded : index < UInt32.size) :
      SourceSpendable output →
      (∀ origin, Live trace origin →
        origin.coin.point ≠ (creation tx height txOrdinal index coinbase output bounded).coin.point) →
      Insert tx height txOrdinal coinbase (index + 1)
        (.create (creation tx height txOrdinal index coinbase output bounded) :: trace) outputs after →
      Insert tx height txOrdinal coinbase index trace (output :: outputs) after

end Zcash.Validation.Historical.UtxoProvenance
