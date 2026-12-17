module

public import Zcash.Primitives.Historical
public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical

/-- Each job is interpreted in the same original-byte context and with its exact
position in the canonical ordered receipt vector. -/
def ExactNativeMeanings (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (prepared : Prepared) : List Job → List Receipt → Prop
  | [], [] => True
  | job :: jobs, receipt :: receipts => SourceReceiptShape prepared job receipt ∧
      SourceNativeJob primitives context job receipt ∧ ExactNativeMeanings primitives context prepared jobs receipts
  | _, _ => False

end Zcash.Validation.Historical
