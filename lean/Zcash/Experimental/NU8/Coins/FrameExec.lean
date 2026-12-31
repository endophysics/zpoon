module

public import Zcash.Experimental.NU8.Coins.FrameSpec
public import Zcash.Transaction.Identity.V5.Exec
public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Transaction.Digest.V7.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256

def rootsQuery (p : Parameters) (x : Occurrence) : Zcash.Transaction.Digest.V7.Query :=
  ⟨x.source, ⟨p.job, x.ordinal⟩, p.budget, some p.epoch, .roots, true⟩

def frameFailure : Zcash.Transaction.Digest.V7.Error → String
  | .source .envelope => "framing"
  | .source (.unsupported _) => "unsupported"
  | .source .payload => "payload"
  | .source .budget | .provider .budget | .provider (.batch .inputLimit) => "budget"
  | .branch => "branch"
  | .signing .coins => "coins"
  | .signing .site => "site"
  | .signing .metadata => "metadata"
  | .signing .overflow => "overflow"
  | .signing .suffix => "suffix"
  | .provider .transport => "transport"
  | .provider (.batch .wrongCardinality) => "wrongCardinality"
  | .provider (.batch .requestMismatch) => "requestMismatch"
  | .provider (.batch .digestWidth) => "digestWidth"

def readFrame (p : Parameters) (x : Occurrence) : Except String Frame := do
  if modernFrameAt x.source then
    let out ← (Zcash.Transaction.Digest.V7.concrete (rootsQuery p x)).mapError frameFailure
    pure ⟨x, digestPoint out.result.txid, .modern out.view out.result⟩
  else
    if ¬ x.source.remaining ≤ p.budget then throw "budget"
    match Zcash.Transaction.V5.decodeExact x.source with
    | .ok v =>
      if x.selection ≠ .all then throw "selection"
      if p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch then throw "branch"
      pure ⟨x, digestPoint (Zcash.Transaction.Identity.V5.digest hash v).raw,
        .old (.v5 (Zcash.Validation.Historical.V5Projection.fields v))⟩
    | .error _ =>
      match Zcash.Transaction.V6.decodeExact x.source with
      | .ok v =>
        if x.selection ≠ .all then throw "selection"
        if p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch then throw "branch"
        pure ⟨x, digestPoint (Zcash.Transaction.Identity.V6.digest hash v).raw,
          .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v))⟩
      | .error _ => throw "framing"

end Zcash.Experimental.NU8.Coins
