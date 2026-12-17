module

public import Zcash.Pools.Transparent.Historical

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types

def noBip30Overwrite (utxos : UtxoTable) (transactions : List Transaction) : Bool :=
  transactions.all fun transaction =>
    match utxos.getEntryGE? { hash := transaction.hash, index := 0 } with
    | none => true
    | some (point, _) => point.hash != transaction.hash

def addOutputs (transaction : Transaction) (height : Nat) (coinbase : Bool) :
    (index : Nat) → UtxoTable → Int → (outputs : List Output) →
      index + outputs.length ≤ UInt32.size → UtxoTable × Int
  | _, table, added, [], _ => (table, added)
  | index, table, added, output :: outputs, bound =>
      have room : index < UInt32.size := by simp only [List.length_cons] at bound; omega
      let point : OutPoint := { hash := transaction.hash, index := UInt32.ofNatLT index room }
      let next := if unspendableOutput output then table else
        table.insert point {
          point
          output
          originHeight := height
          coinbase
          originVersion := transaction.version
        }
      addOutputs transaction height coinbase (index + 1) next (added + output.value) outputs
        (by simp only [List.length_cons] at bound; omega)

end Zcash.Validation.Historical
