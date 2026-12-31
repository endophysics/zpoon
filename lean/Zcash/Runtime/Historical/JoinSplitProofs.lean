module

public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.JoinSplitPlan.Groth16Schedule

public section

namespace Zcash.Runtime.Historical.JoinSplitProofs

open Lean Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan

/-- Capability failure is a startup error, never a transaction rejection or
permission to fall back to the native positive. -/
def initializeRoute : Groth16Mode → IO Groth16Route
  | .native => pure .native
  | mode => match Zcash.Primitives.Groth16.selectedSproutKey with
    | .error error => throw (IO.userError s!"initialize: sprout-groth16-key: {reprStr error}")
    | .ok key => pure (if mode == .standalone then .standalone key else .compare key)

def fields (mode : Groth16Mode) : List (String × Json) :=
  if mode == .native then [] else [("sproutGroth16Mode", toJson mode.name)]

/-- Report only finished proof operations at their original occurrence. The
mode separately identifies whether the native result was also required. -/
def observations (accepted : MixedBlockValidation.Accepted) : Json :=
  .arr <| (accepted.receipts.filterMap fun row => do
    guard (row.job.kind == .sproutGroth16)
    let proof ← row.sproutProof
    pure <| Json.mkObj [("txIndex", toJson row.job.txIndex), ("joinSplitIndex", toJson row.job.joinSplitIndex),
      ("format", toJson proof.format), ("branchId", toJson proof.branchId), ("revision", toJson proof.revision),
      ("keySha256", toJson proof.keySha256), ("proof", toJson (Protocol.hexOfBytes proof.proof)),
      ("hSig", toJson (Protocol.hexOfBytes proof.hSig)), ("hSigMessage", toJson (Protocol.hexOfBytes proof.hSigMessage)),
      ("hSigPersonalization", toJson (Protocol.hexOfBytes proof.hSigPersonalization)),
      ("publicBytes", toJson (Protocol.hexOfBytes proof.publicBytes)),
      ("inputs", toJson (proof.inputs.map fun n =>
        Protocol.hexOfBytes (Zcash.Encoding.Fields.appendLE (ByteArray.emptyWithCapacity 32) 32 n)))]).toArray

end Zcash.Runtime.Historical.JoinSplitProofs
