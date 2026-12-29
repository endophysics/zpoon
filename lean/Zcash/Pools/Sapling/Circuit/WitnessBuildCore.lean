module

public import Zcash.Pools.Sapling.Circuit.WitnessSchedule
public import Zcash.Pools.Sapling.Circuit.WitnessTape
public import Zcash.Pools.Sapling.Circuit.WitnessInputs
public import Zcash.Pools.Sapling.Circuit.WitnessVariable
public import Zcash.Pools.Sapling.Circuit.WitnessFixed
public import Zcash.Pools.Sapling.Circuit.WitnessStrict
public import Zcash.Pools.Sapling.Circuit.WitnessPedersen

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub
open WitnessInputs WitnessEdwards

inductive Error where
  | system
  | diversifiedBase
  | authorizationKey
  deriving DecidableEq, Repr

namespace Tape

def word (s : Tape) (width n : Nat) : Tape := s.push (wordValues width n)

def fixedWord (s : Tape) (r : FixedRegion width) : Tape :=
  s.push (WitnessFixed.fixedValues s.get r.base (groupBits r.bits.toList))

def addition (s : Tape) (p q : XY) : Tape := s.push (addFromPorts s.get p q)

def checkedPoint (s : Tape) (p : Affine) : Tape := s.push (pointValues p ++ checkedBaseValues p)

def reprPoint (s : Tape) (site : System.Strict.ReprSite) : Tape :=
  s.push (site.witnessValues s.get)

def variableWord (s : Tape) (p : Affine) (bits : List Var) (inv : Var → Bool := fun _ => false) : Tape :=
  s.push (WitnessVariable.values p (bits.map (readSelect s.get inv)))

def pedersen (s : Tape) (site : HashRegions.Site) : Tape := s.push (site.witnessValues s.get)

def value (s : Tape) (region : ValueRegion) (v : UInt64) (rcv : ScalarBits) : Tape :=
  let s := (s.word 64 v.toNat).fixedWord region.value
  let s := (s.word 252 rcv.val).fixedWord region.randomness
  s.addition region.value.out region.randomness.out

def noteRandomization (s : Tape) (region : NoteRegion) (rcm : ScalarBits) : Tape :=
  let s := (s.word 252 rcm.val).fixedWord region.randomness
  s.addition region.content region.randomness.out

end Tape

/-- Output value commitment and diversified-base opening. -/
def outputPrefix (input : OutputInputs) (w : OutputWitness) (gd : Affine) : Tape :=
  let s := (Tape.start .output input).value outputValueRegion w.value w.valueRandomness
  let s := s.checkedPoint gd
  s.reprPoint (HashRegions.noteBaseSite .output)

def outputKeyLane (s : Tape) (w : OutputWitness) (gd : Affine) : Tape :=
  (s.word 252 w.ephemeralSecret.val).variableWord gd outputEpkBits

/-- The selected Output allocation schedule. Only the supplied raw recipient
    word is consumed: it is not decoded as a curve point. -/
def outputTape (input : OutputInputs) (w : OutputWitness) (gd : Affine) : Tape :=
  let s := outputPrefix input w gd
  let s := outputKeyLane s w gd
  let s := s.word 256 w.transmissionKey.toNat
  let s := s.pedersen (HashRegions.noteSite .output)
  s.noteRandomization outputNoteRegion w.noteRandomness

/-- Build from a semantic witness and an exact selected Output matrix. Input
    validity is a theorem premise, not a row checker in this execution path. -/
def output (artifact : Artifact.Validated .output) (input : OutputInputs) (w : OutputWitness) :
    Except Error Assignment := do
  if !check artifact then throw .system
  let some gd := affine? w.diversifiedBase | throw .diversifiedBase
  return outputTape input w gd

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
