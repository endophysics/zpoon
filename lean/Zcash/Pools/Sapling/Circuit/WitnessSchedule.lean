module

public import Zcash.Pools.Sapling.Circuit.Correspondence

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows
open Zcash.Pools.Sapling.Circuit.System (RowFragment)

/-- Source-transcribed Boolean inputs to a selected fixed-base region. -/
def fixedBits {n : Nat} (region : FixedRegion n) : RowFragment :=
  ⟨region.bitRow, region.bits.toList.map boolean⟩

/-- Exact lookup and addition rows of a selected fixed-base region. -/
def fixedBody {n : Nat} (region : FixedRegion n) : RowFragment :=
  ⟨region.mulRow, fixedRows region.base region.mulAux (groupBits region.bits.toList)⟩

def valueTail (region : ValueRegion) : List RowFragment :=
  [fixedBody region.value, fixedBits region.randomness, fixedBody region.randomness,
    ⟨region.addRow, region.addRows⟩]

def noteTail (region : NoteRegion) : List RowFragment :=
  [fixedBits region.randomness, fixedBody region.randomness,
    ⟨region.addRow, region.addition.rows⟩]

def outputPrefixRows (repr : RowFragment) : List RowFragment :=
  [fixedBits outputValueRegion.value] ++ valueTail outputValueRegion ++
    [⟨1265, checkedBaseRows outputLayout.diversifiedBase 1265⟩, repr]

/-- The order here is the original enforcement order, not the auxiliary
    allocation order. No literal slices from the supplied matrix fill gaps. -/
def outputSchedule : Option (List RowFragment) := do
  let repr ← (HashRegions.noteBaseSite .output).fragment
  return outputPrefixRows repr ++
    [⟨2061, outputEpkBits.map boolean⟩, ⟨2313, outputEpkRows⟩,
      ⟨5580, outputLayout.recipientWord.toList.map boolean⟩,
      (HashRegions.noteSite .output).fragment] ++ noteTail outputNoteRegion ++
    [System.expose 7826 5 7819]

def spendPrefixRows (ak nk gd pk : RowFragment) : List RowFragment :=
  [⟨0, checkedBaseRows spendLayout.authorizationKey 2⟩,
    fixedBits spendRandomizerRegion, fixedBody spendRandomizerRegion,
    ⟨spendRkAddition.row, spendRkAddition.rows⟩,
    ⟨1028, [inputize (.primary 1) spendRkAddition.out.x, inputize (.primary 2) spendRkAddition.out.y]⟩,
    fixedBits spendProofKeyRegion, fixedBody spendProofKeyRegion,
    ak, nk, System.ivkFragment, ⟨24590, checkedBaseRows spendLayout.diversifiedBase 24541⟩,
    ⟨24610, spendAddressRows⟩, fixedBits spendValueRegion.value] ++ valueTail spendValueRegion ++ [gd, pk]

def spendTailRows (rho pack : RowFragment) : List RowFragment :=
    (List.finRange 32).flatMap (fun j => [System.pathPrefix j, (HashRegions.merkleSite j).fragment]) ++
    [System.rootFragment, System.expose 76894 5 76805,
      ⟨76895, fixedRows positionBaseAffine 76806 (groupBits spendPositionBits.toList)⟩,
      ⟨spendRhoAddition.row, spendRhoAddition.rows⟩, rho, System.nfFragment, pack]

def spendSchedule : Option (List RowFragment) := do
  let ak ← System.Strict.akSite.fragment
  let nk ← System.Strict.nkSite.fragment
  let gd ← (HashRegions.noteBaseSite .spend).fragment
  let pk ← HashRegions.spendRecipientSite.fragment
  let rho ← System.Strict.rhoSite.fragment
  let pack ← System.nfPackFragment
  return spendPrefixRows ak nk gd pk ++ [(HashRegions.noteSite .spend).fragment] ++
    noteTail spendNoteRegion ++ spendTailRows rho pack

def schedule : SaplingCircuitKind → Option (List RowFragment)
  | .spend => spendSchedule
  | .output => outputSchedule

def auxCount : SaplingCircuitKind → Nat
  | .spend => 98638
  | .output => 7821

def rows (k : SaplingCircuitKind) (fragments : List RowFragment) : List Constraint :=
  fragments.flatMap RowFragment.rows ++ System.densityRows (k.arity + 1)

def soundGate : {k : SaplingCircuitKind} → Artifact.Validated k → Bool
  | .spend => checkSpend
  | .output => checkOutput

def checkRows {k : SaplingCircuitKind} (artifact : Artifact.Validated k) : Bool :=
  match schedule k with
  | none => false
  | some fragments =>
    decide (artifact.system.auxCount = auxCount k) &&
      System.sameRows artifact.system.rows (rows k fragments)

/-- The stronger gate used by construction. The old gates already suffice
    for soundness of arbitrary satisfying assignments; this gate also checks
    the absence of gaps and literal equality of every row in source order. -/
def check {k : SaplingCircuitKind} (artifact : Artifact.Validated k) : Bool :=
  soundGate artifact && checkRows artifact

theorem checked_schedule {k : SaplingCircuitKind} (m : Artifact.Validated k) (h : check m = true) :
    ∃ fragments, schedule k = some fragments ∧ m.system.auxCount = auxCount k ∧
      m.system.rows = rows k fragments := by
  have hRows := (Bool.and_eq_true_iff.mp h).2
  unfold checkRows at hRows
  cases hs : schedule k with
  | none => simp [hs] at hRows
  | some fs =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq, System.sameRows_eq_true] at hRows
    exact ⟨fs, rfl, hRows.1, hRows.2⟩

theorem check_spend_sound_gate {m : Artifact.Validated .spend} (h : check m = true) :
    checkSpend m = true := (Bool.and_eq_true_iff.mp h).1

theorem check_output_sound_gate {m : Artifact.Validated .output} (h : check m = true) :
    checkOutput m = true := (Bool.and_eq_true_iff.mp h).1

/-- Every checked row is either discharged by its actual producer or a
    generator/prover density row. In particular there is no unchecked row. -/
theorem satisfied_of_schedule {k : SaplingCircuitKind} {m : Artifact.Validated k} {a : Assignment}
    {fragments : List RowFragment} (hc : check m = true) (hs : schedule k = some fragments)
    (fit : a.Fits m.system) (h : ∀ f ∈ fragments, Holds a.get f.rows) : Satisfied m.system a := by
  obtain ⟨fs, he, _, hr⟩ := checked_schedule m hc
  rw [hs, Option.some.injEq] at he
  subst fs
  refine ⟨m.wellFormed, fit, ?_⟩
  rw [hr]
  apply (holds_append ..).mpr
  refine ⟨?_, System.density_holds _ _⟩
  intro row hrow
  obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hrow
  exact h f hf row hr

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
