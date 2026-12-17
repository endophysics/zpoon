module

import Zcash.Chain.Historical.ActionCompositionProofs

namespace Tests.OrchardActionBalanceCorrections

-- BEGIN arithmetic
namespace Arithmetic

open Zcash.Pools.Orchard.Statement

/-- A finite table of the indicated Pallas multiples of A = (-1, 2), using
ordinary affine addition with y² = x³ + 5. This is a bounded group oracle,
not an implementation of Pallas or a witness to the universal GroupLaws. -/
private def a : Point := .affine (baseOfNat (pallasQ - 1)) 2 (by decide) (by decide) (by decide)
private def negA : Point := .affine (baseOfNat (pallasQ - 1)) (baseOfNat (pallasQ - 2))
  (by decide) (by decide) (by decide)
private def twiceX := 0x1c0000000000000000000000000000000efee2ee4411acfc1303c567b0000003
private def twiceY := 0x2b00000000000000000000000000000017076ec9563fb75e8aea5cdf3bfffffc
private def twice : Point := .affine (baseOfNat twiceX) (baseOfNat twiceY)
  (by decide) (by decide) (by decide)
private def negTwice : Point := .affine (baseOfNat twiceX) (baseOfNat (pallasQ - twiceY))
  (by decide) (by decide) (by decide)
private def thriceX := 0x8e7566fbaa967edb84c45a7474edf4cfff647de5af5fc5cb7f08a3beb32d263
private def thriceY := 0x301d0a4cc182e0f43897d34a1f5ef0cbc7c89e18de142df1187ffb7b17eb87c5
private def thrice : Point := .affine (baseOfNat thriceX) (baseOfNat thriceY)
  (by decide) (by decide) (by decide)
private def negThrice : Point := .affine (baseOfNat thriceX) (baseOfNat (pallasQ - thriceY))
  (by decide) (by decide) (by decide)
private def four : Point := .affine
  (baseOfNat 0x18db920d8e4a51c0c4a477d7e357919b4040698b612794f478b8bcfb8ebc86fc)
  (baseOfNat 0xd704e91a9bd6f5acbf46e1b97ea629a9a1503a7d7ba5091c2a901cb92f46ca2)
  (by decide) (by decide) (by decide)
private def five : Point := .affine
  (baseOfNat 0x330aaaecedffbd4ccd1e2d490ddb9ffdb3d7db2a600cb15d46fb61f4fd700ed1)
  (baseOfNat 0x470a2a2a4ab53eedb1671ab21adb4b908f751349a7926d827446ca1e8709285)
  (by decide) (by decide) (by decide)

private def table : List (Int × Point) :=
  [(-3, negThrice), (-2, negTwice), (-1, negA), (0, .identity), (1, a), (2, twice),
    (3, thrice), (4, four), (5, five)]

private def point (n : Int) : Point := ((table.find? (fun row => row.1 == n)).getD (0, .identity)).2
private def coefficient (p : Point) : Int := ((table.find? (fun row => row.2 == p)).getD (0, .identity)).1

private def group : GroupOps where
  add x y := point (coefficient x + coefficient y)
  neg x := point (-coefficient x)
  scale s x :=
    let n : Int := s.val
    point ((if n > (pallasR : Int) / 2 then n - pallasR else n) * coefficient x)
  valueBase := a
  randomnessBase := a
  spendBase := a

-- A nonzero public balance is subtracted, including a negative signed wire value.
theorem publicSign : group.bindingKey [twice] (-2) = four ∧
    group.bindingKey [twice] 3 = negA := by decide

-- The repeated commitment is not a set member: all three Action slots contribute.
theorem commitmentMultiplicity : group.bindingKey [a, twice, a] 0 = four ∧
    group.bindingKey [a, twice] 0 = thrice := by decide

-- Positive even with either arithmetic mutation; does not use a zero-balance bundle.
theorem scalarAndPointControl : scalarOfInt (-2) ≠ 0 ∧
    group.commit 0 (-2) = negTwice ∧ four ≠ thrice ∧ four ≠ five := by decide

end Arithmetic
-- END arithmetic

-- BEGIN extraction
namespace Extraction

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

/-- Pin the order of the *returned* witnesses, not just some witness list
whose permutation relates to the proof's public inputs. -/
theorem returnedInOrder {g p algorithms source plan} {Transcript : Type} {transcript : Transcript}
    (e : FiniteExtraction g p algorithms source plan transcript)
    (valid : algorithms.aggregateProof source.revision plan.instances source.proofBytes) :
    ∃ ws, e.actionReturned ws ∧ OrderedActions
      (ActionRelation g p source.revision) (plan.actions.map (·.inputs)) ws :=
  e.actionProof valid

/-- Swapping two distinguishable openings preserves the hidden total but does
not open the same commitment rows. No GroupLaws or extraction premise is used. -/
theorem swappedOpenings {g : GroupOps} (left right : AuxiliaryInputs)
    (distinct : g.commit left.rcv.toScalar left.net ≠ g.commit right.rcv.toScalar right.net) :
    let cvs := [g.commit left.rcv.toScalar left.net, g.commit right.rcv.toScalar right.net]
    BundleOpenings g cvs [left, right] ∧
      [right, left].Perm [left, right] ∧ ¬ BundleOpenings g cvs [right, left] ∧
      totalNet [left, right] = totalNet [right, left] := by
  refine ⟨.cons rfl (.cons rfl .nil), .swap _ _ [], ?_, ?_⟩
  · intro swapped
    cases swapped with
    | cons opens _ => exact distinct opens
  · change left.net + (right.net + 0) = right.net + (left.net + 0)
    omega

end Extraction
-- END extraction

-- BEGIN pools
namespace Pools

open Zcash.Types Zcash.Validation.Historical Zcash.Accounting.PoolEffects

private def bundle (balance : Int) : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨true, true, balance, 0, [⟨1, 2⟩], 4992, false⟩

/-- An isolated V6 projection, not an accepted transaction or a native fixture. -/
def tx : Transaction where
  hash := 0
  version := 6
  overwintered := true
  versionGroupId := 0
  expiryHeight := 0
  rawSize := 0
  lockTime := 0
  inputs := []
  outputs := []
  outputsBounded := by decide
  joinSplits := []
  saplingBalance := 0
  saplingSpends := []
  saplingCommitments := []
  orchard := some (bundle 6)
  ironwood := some (bundle (-4))

def flows := PoolEffects.sourceContributions tx []

-- Keep the combined comparison as a control: exchanging the two pools passes it.
theorem combinedDeltasUnchanged : flows.orchard.delta + flows.ironwood.delta = -2 := by decide

theorem exactPoolDeltas : flows.orchard.delta = -6 ∧ flows.ironwood.delta = 4 := by decide

end Pools
-- END pools

-- BEGIN numerical
namespace Numerical

open Zcash.Pools.Orchard.Statement

/-- Dropping the strict upper endpoint admits +r itself. This uses the actual
residual, wire domain and Pallas scalar conversion, not a toy modulus. -/
theorem modulusEndpointCountermodel :
    let b := -(pallasR : Int)
    let z := residual [] b
    (-(pallasR : Int) < z) ∧ z ≤ pallasR ∧ z % (pallasR : Int) = 0 ∧
      scalarOfInt z = 0 ∧ z ≠ 0 ∧ ¬ SignedBalance b := by
  dsimp only [SignedBalance]
  decide

theorem emptyMinusOneStaysInDomain {g : GroupOps} :
    -(pallasR : Int) < residual [] (-1) ∧ residual [] (-1) < pallasR :=
  residual_no_wrap (g := g) .nil _ (by decide) (by unfold SignedBalance; decide)

end Numerical
-- END numerical

-- BEGIN security
namespace Security

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

/-- Distinguish an explicit, exact-transcript premise from a field of the same
name containing only vacuous evidence. -/
theorem requiresFiniteSecurity {g p algorithms source plan} {Transcript : Type} {transcript : Transcript}
    (e : FiniteExtraction g p algorithms source plan transcript) :
    TranscriptNoEquivocation g e.paired transcript plan.bindingKey
      (Hash32.ofWireBytes32 plan.message.val plan.message.property) :=
  e.commitmentSecurity

/-- A pair of different openings is harmless when not obtained; the same
pair actually returned for this key, message and transcript defeats the
security premise. This is a conditional model, not native binding soundness. -/
theorem obtainedPairMatters {g : GroupOps} {key : Point} {message : Hash32}
    {first second : CommitmentOpening} (pair : DistinctValueOpenings g key first second) :
    TranscriptNoEquivocation g (fun (_ : Unit) _ _ _ _ => False) () key message ∧
    ¬ TranscriptNoEquivocation g (fun (_ : Unit) k m fst snd =>
      k = key ∧ m = message ∧ fst = first ∧ snd = second) () key message := by
  refine ⟨fun _ _ absent => absent.elim, ?_⟩
  exact fun secure => secure first second ⟨rfl, rfl, rfl, rfl⟩ pair

end Security
-- END security

section CompositionConsumers

open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization

/-- A combined total cannot stand in for either exact PoolNet, including
when both pool projections are present and have opposite signs. -/
theorem exchangedPoolNetsRefused {g p} :
    (-4 : Int) + 6 = 6 + (-4) ∧
    ¬ PoolNet g p .orchard Pools.tx (-4) ∧ ¬ PoolNet g p .ironwood Pools.tx 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro bad
    have readback : (6 : Int) = -4 := bad.publicBalance
    contradiction
  · intro bad
    have readback : (-4 : Int) = 6 := bad.publicBalance
    contradiction

/-- The arithmetic readback is the very pair of source deltas used by
ordinary composition when exact per-pool nets and source effects are supplied. -/
theorem ordinaryUsesExactNets {g p state height before after fee}
    (effect : PoolEffects.SourceOrdinaryEffect state height before Pools.tx [] Pools.flows fee after)
    (orchard : PoolNet g p .orchard Pools.tx 6) (ironwood : PoolNet g p .ironwood Pools.tx (-4)) :
    Pools.flows.orchard.delta = -6 ∧ Pools.flows.ironwood.delta = 4 ∧
      Pools.flows.transparent.delta + Pools.flows.sprout.delta + Pools.flows.sapling.delta - 6 - (-4) = -fee := by
  have readback := PoolEffects.sourceContributions_sound (transaction := Pools.tx) (previous := [])
  exact ⟨orchard.publicDelta readback, ironwood.publicDelta readback, ordinary_action_composition effect orchard ironwood⟩

end CompositionConsumers

end Tests.OrchardActionBalanceCorrections
