module

public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

namespace Zcash.Transaction.V7.Envelope

/-- Adjacent comparisons suffice for strict numeric ordering. -/
def checkOrdered : List Key → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => x.typeId < y.typeId && checkOrdered (y :: xs)

/-- Merge two ordered maps, comparing variants only at equal types. -/
def checkAgree : List Key → List Key → Bool
  | [], _ => true
  | _, [] => true
  | x :: xs, y :: ys =>
      if x.typeId < y.typeId then checkAgree xs (y :: ys)
      else if y.typeId < x.typeId then checkAgree (x :: xs) ys
      else x.variant == y.variant && checkAgree xs ys
termination_by xs ys => xs.length + ys.length

/-- Ordered subset test on whole keys; authorizing entries must occur in effects. -/
def checkCovered : List Key → List Key → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x.typeId < y.typeId then false
      else if y.typeId < x.typeId then checkCovered (x :: xs) ys
      else x.variant == y.variant && checkCovered xs ys
termination_by xs ys => xs.length + ys.length

def checkMaps (ds es auth : List Key) : Bool :=
  checkOrdered ds && checkOrdered es && checkOrdered auth &&
    checkAgree ds es && checkCovered auth es

end Zcash.Transaction.V7.Envelope
