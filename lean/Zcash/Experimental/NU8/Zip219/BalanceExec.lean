module

public import Zcash.Experimental.NU8.Zip219.BalanceSpec
public import Zcash.Accounting.Historical.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Network.Historical Zcash.Validation.Historical

inductive AmountError where
  | parentRange
  | operandRange (ordinal : Nat)
  | poolRange (ordinal : Nat)
  deriving DecidableEq, Repr

def balanceLoop (consensus : Consensus) : Nat → Int → List Facts → Except AmountError (List Int)
  | _, _, [] => .ok []
  | i, start, x :: xs =>
      if !signedMoneyRange consensus x.balance then .error (.operandRange i)
      else match checkedSignedAdd consensus start x.flow.delta with
        | none => .error (.poolRange i)
        | some next =>
          if !moneyRange consensus next then .error (.poolRange i)
          else (balanceLoop consensus (i + 1) next xs).map (next :: ·)

def transition (consensus : Consensus) (start : Int) (xs : List Facts) :
    Except AmountError (List Int) :=
  if !moneyRange consensus start then .error .parentRange
  else balanceLoop consensus 0 start xs

end Zcash.Experimental.NU8.Zip219
