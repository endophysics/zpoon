import Zcash.Transaction.Historical
import Std.Data.TreeMap

namespace Zcash.Validation.Historical

open Zcash.Types

structure Utxo where
  point : OutPoint
  output : Output
  originHeight : Nat
  coinbase : Bool
  originVersion : Int
  deriving DecidableEq, BEq
abbrev UtxoTable := Std.TreeMap OutPoint Utxo

end Zcash.Validation.Historical
