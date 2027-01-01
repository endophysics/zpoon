module

public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule

public section

namespace Zcash.Runtime.Historical.JoinSplitProofs

open Lean Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan

private def loadDecoded [Repr ε] (label : String) (decode : Except ε κ) (make : κ → α) : IO α :=
  match decode with
  | .error error => throw (IO.userError s!"initialize: {label}: {reprStr error}")
  | .ok key => pure (make key)

/-- Capability failure is a startup error, never a transaction rejection or
permission to fall back to the native positive. -/
def initializeRoute : Groth16Mode → IO Groth16Route
  | .native => pure .native
  | .standalone => loadDecoded "sprout-groth16-key" Zcash.Primitives.Groth16.selectedSproutKey .standalone
  | .compare => loadDecoded "sprout-groth16-key" Zcash.Primitives.Groth16.selectedSproutKey .compare

def initializePhgrRoute : PhgrMode → IO PhgrRoute
  | .native => pure .native
  | .standalone => loadDecoded "sprout-phgr-key" Zcash.Primitives.PHGR.selectedKey .standalone
  | .compare => loadDecoded "sprout-phgr-key" Zcash.Primitives.PHGR.selectedKey .compare

def fields (mode : Groth16Mode) : List (String × Json) :=
  if mode == .native then [] else [("sproutGroth16Mode", toJson mode.name)]

def phgrFields (mode : PhgrMode) : List (String × Json) :=
  if mode == .native then [] else [("sproutPhgrMode", toJson (PhgrMode.name mode))]

/-- Report only finished proof operations at their original occurrence. The
mode separately identifies whether the native result was also required. -/
private def observationsFor (kind : Zcash.Primitives.Historical.JobKind)
    (accepted : MixedBlockValidation.Accepted) : Json :=
  .arr <| (accepted.receipts.filterMap fun row => do
    guard (row.job.kind == kind)
    let proof ← row.sproutProof
    pure <| Json.mkObj [("txIndex", toJson row.job.txIndex), ("joinSplitIndex", toJson row.job.joinSplitIndex),
      ("format", toJson proof.format), ("branchId", toJson proof.branchId), ("revision", toJson proof.revision),
      ("keySha256", toJson proof.keySha256), ("proof", toJson (Protocol.hexOfBytes proof.proof)),
      ("hSig", toJson (Protocol.hexOfBytes proof.hSig)), ("hSigMessage", toJson (Protocol.hexOfBytes proof.hSigMessage)),
      ("hSigPersonalization", toJson (Protocol.hexOfBytes proof.hSigPersonalization)),
      ("publicBytes", toJson (Protocol.hexOfBytes proof.publicBytes)),
      ("inputs", toJson (proof.inputs.map fun n =>
        Protocol.hexOfBytes (Zcash.Encoding.Fields.appendLE (ByteArray.emptyWithCapacity 32) 32 n)))]).toArray

def observations := observationsFor .sproutGroth16

def phgrObservations := observationsFor .phgr

end Zcash.Runtime.Historical.JoinSplitProofs
