module

public import Zcash.Pools.Sapling.Circuit.WitnessBuildCore
public import Zcash.Pools.Sapling.Circuit.WitnessPath
public import Zcash.Pools.Sapling.Circuit.BlakeProducerCore

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub
open WitnessInputs WitnessEdwards

/-- Spend through the key, address, value and note-representation ports. -/
def spendPrefix (input : SpendInputs) (w : SpendWitness) (ak gd : Affine) : Tape :=
  let s := (Tape.start .spend input).checkedPoint ak
  let s := (s.word 252 w.randomizer.val).fixedWord spendRandomizerRegion
  let s := s.addition spendRkAddition.left spendRkAddition.right
  let s := (s.word 252 w.provingKey.val).fixedWord spendProofKeyRegion
  let s := (s.reprPoint System.Strict.akSite).reprPoint System.Strict.nkSite
  let s := s.push (System.ivkValues s.get)
  let s := (s.checkedPoint gd).variableWord gd spendIvkBits.toList spendIvkInverted
  let s := s.value spendValueRegion w.value w.valueRandomness
  (s.reprPoint (HashRegions.noteBaseSite .spend)).reprPoint HashRegions.spendRecipientSite

/-- The path and position mixing through the exact final PRF input ports. -/
def spendTailBeforeNf (s : Tape) (input : SpendInputs) (w : SpendWitness) (currents : WitnessFill.Currents) : Tape :=
  let s := s.push (WitnessPath.values HashRegions.Site.witnessValues s.get w currents)
  let s := s.push #[toField input.anchor]
  let s := s.push (WitnessFixed.fixedValues s.get positionBaseAffine (groupBits spendPositionBits.toList))
  let s := s.addition spendRhoAddition.left spendRhoAddition.right
  s.reprPoint System.Strict.rhoSite

/-- Spend allocates the PRF and every path layer even for zero value. -/
def spendTail (s : Tape) (input : SpendInputs) (w : SpendWitness) (currents : WitnessFill.Currents) : Tape :=
  let s := spendTailBeforeNf s input w currents
  s.push (System.nfValues s.get)

def spendNoteLane (s : Tape) (w : SpendWitness) : Tape :=
  (s.pedersen (HashRegions.noteSite .spend)).noteRandomization spendNoteRegion w.noteRandomness

/-- All Spend allocations in global advice order. -/
def spendTape (input : SpendInputs) (w : SpendWitness) (currents : WitnessFill.Currents)
    (ak gd : Affine) : Tape :=
  let s := spendPrefix input w ak gd
  spendTail (spendNoteLane s w) input w currents

/-- Build from a semantic witness and its independent path representatives.
    No SDK auxiliary values or successful-solver antecedent are used. -/
def spend (artifact : Artifact.Validated .spend) (input : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) : Except Error Assignment := do
  if !check artifact then throw .system
  let some ak := affine? w.authorizationKey | throw .authorizationKey
  let some gd := affine? w.diversifiedBase | throw .diversifiedBase
  return spendTape input w currents ak gd

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
