module

public import Std
public import Zcash.Types
public import Zcash.Network.Public

@[expose] public section

namespace Zcash.Commitments.Historical

open Zcash.Types

structure HistoryPeak where
  index : Nat
  entry : ByteArray
  deriving DecidableEq, BEq

/-- Checked projection of the ZIP-221 MMR. Its root is provider-computed; the
pure validator owns only its representational and transition conditions. -/
structure History where
  branchId : Nat
  leafCount : Nat
  nodeCount : Nat
  root : Hash32
  peaks : Array HistoryPeak
  deriving DecidableEq, BEq

def popCountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, value => value % 2 + popCountAux fuel (value / 2)

def popCount (value : Nat) : Nat := popCountAux 64 value

/-- Padded native-cache entry width, not the variable length of a protocol
node. V1 ends at Canopy, V2 at NU6.2, and V3 includes Ironwood. -/
def entryBytes (branch : Nat) : Nat :=
  if (Zcash.Network.branchId .nu6_3).map UInt32.toNat = some branch ||
      (Zcash.Network.branchId .nu7).map UInt32.toNat = some branch then 326
  else if (Zcash.Network.branchId .nu5).map UInt32.toNat = some branch ||
      (Zcash.Network.branchId .nu6).map UInt32.toNat = some branch ||
      (Zcash.Network.branchId .nu6_1).map UInt32.toNat = some branch ||
      (Zcash.Network.branchId .nu6_2).map UInt32.toNat = some branch then 253 else 180

def orderedPeaks : Option Nat → List HistoryPeak → Bool
  | _, [] => true
  | none, peak :: peaks => orderedPeaks (some peak.index) peaks
  | some previous, peak :: peaks => previous < peak.index && orderedPeaks (some peak.index) peaks

def expectedNodes (leaves : Nat) : Nat := 2 * leaves - popCount leaves

def noDuplicateIndices : List Nat → Bool
  | [] => true
  | value :: values => !values.contains value && noDuplicateIndices values

def wellFormed (history : History) : Bool :=
  history.leafCount > 0 && history.nodeCount = expectedNodes history.leafCount &&
    history.peaks.size = popCount history.leafCount && history.peaks.size ≤ 64 &&
      noDuplicateIndices (history.peaks.toList.map HistoryPeak.index) &&
        orderedPeaks none history.peaks.toList &&
          history.peaks.toList.all (fun peak => peak.index < history.nodeCount &&
            peak.entry.size = entryBytes history.branchId)

/-- What the candidate header commits to. The Heartwood activation sentinel
is distinct from a candidate committing to its retained parent history. -/
inductive HeaderRoot where
  | unchecked
  | sapling
  | activationZero
  | parentHistory
  | historyAndAuthorization
  deriving DecidableEq, BEq

def HeaderRoot.accepts (rule : HeaderRoot) (commitment saplingRoot : Hash32) (parent : Option History)
    (combined : Option Hash32 := none) : Bool :=
  match rule with
  | .unchecked => true
  | .sapling => commitment = saplingRoot
  | .activationZero => commitment = Hash32.zero
  | .parentHistory => match parent with
    | some history => commitment = history.root
    | none => false
  | .historyAndAuthorization => parent.isSome && combined = some commitment

/-- Epoch growth follows the header commitment check: `reset` selects the
input to the append, not the prior root used in header admission. -/
structure HistoryRule where
  required : Bool
  reset : Bool
  branch : Nat
  deriving DecidableEq, BEq

def HistoryRule.accepts (rule : HistoryRule) (predecessor : Option History) (history : History) : Bool :=
  history.branchId = rule.branch && wellFormed history &&
    if rule.reset then history.leafCount = 1
    else match predecessor with
      | none => false
      | some prior => history.leafCount = prior.leafCount + 1

end Zcash.Commitments.Historical
