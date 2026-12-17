module

public import Zcash.Header.Compact
public import Zcash.Network.Historical

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Network.Historical

/-- The selected proof-of-work interval, in seconds. It drives both the
min-difficulty exception and the DigiShield target timespan. -/
structure Spacing where
  seconds : Nat
  deriving DecidableEq, BEq

/-- ZIP 218 keeps eleven timestamps for each median calculation. -/
def medianTimeWindow : Nat := 11

/-- ZIP 218 fixes the NU7 target spacing at 25 seconds. -/
def postNu7TargetSpacing : Nat := 25

/-- ZIP 218 fixes the NU7 averaging window at 102 headers. -/
def postNu7AveragingWindow : Nat := 102

/-- The largest candidate-selected difficulty context: the post-NU7 averaging
window plus the independent older median window. This is retained at every
height so the pre-activation ancestry is still present at activation. -/
def historicalHeaderCapacity : Nat := postNu7AveragingWindow + medianTimeWindow

/-- Source applicability is deliberately a deployment fact, independent of
the executable selector. A scheduled height without supported parameters, or
parameters without a scheduled height, leaves the legacy policy unresolved. -/
def sourceNu7ActiveAt (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7, consensus.activations.nu7 with
  | some _, some start => start ≤ height
  | _, _ => false

/-- The legacy spacing selection used before a supported NU7 deployment. -/
@[inline] def spacingAt (pow : Pow) (blossom : Bool) : Spacing :=
  ⟨if blossom then pow.postBlossomSpacing else pow.preBlossomSpacing⟩

/-- Executable candidate-height spacing. `nu7ActiveAt` is the checked
deployment selector; source rules use `sourceNu7ActiveAt` above instead. -/
@[inline] def targetSpacingAt (consensus : Consensus) (height : Nat) : Spacing :=
  if nu7ActiveAt consensus height then ⟨postNu7TargetSpacing⟩
  else spacingAt consensus.pow (activeAt consensus.activations.blossom height)

/-- Executable candidate-height averaging-window selection. -/
@[inline] def averagingWindowAt (consensus : Consensus) (height : Nat) : Nat :=
  if nu7ActiveAt consensus height then postNu7AveragingWindow
  else consensus.pow.averagingWindow

end Zcash.Header.Historical

namespace Zcash.Validation.Historical

open Zcash.Types Zcash.Network.Historical

structure HeaderRecord where
  hash : Hash32
  time : Nat
  nBits : Nat
  work : Nat
  deriving DecidableEq, BEq

def insertNat (value : Nat) : List Nat → List Nat
  | [] => [value]
  | entry :: entries => if value ≤ entry then value :: entry :: entries else entry :: insertNat value entries

def sortNat : List Nat → List Nat
  | [] => []
  | value :: values => insertNat value (sortNat values)

def median (values : List Nat) : Nat := (sortNat values).getD (values.length / 2) 0
private theorem insertNat_perm (value : Nat) (values : List Nat) :
    (insertNat value values).Perm (value :: values) := by
  induction values with
  | nil =>
      simp [insertNat]
  | cons entry entries ih =>
      simp only [insertNat]
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons entry ih).trans (List.Perm.swap value entry entries)

private theorem insertNat_pairwise (inserted : Nat) : ∀ {values : List Nat},
    List.Pairwise (· ≤ ·) values → List.Pairwise (· ≤ ·) (insertNat inserted values) := by
  intro values
  induction values with
  | nil =>
      intro _
      simp [insertNat]
  | cons entry entries ih =>
      intro ordered
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
      by_cases h : inserted ≤ entry
      · simp only [insertNat, ite_eq_left h]
        apply List.Pairwise.cons
        · intro next member
          rcases List.mem_cons.mp member with rfl | member
          · exact h
          · exact Nat.le_trans h (head next member)
        · exact List.pairwise_cons.mpr ⟨head, tail⟩
      · simp only [insertNat, ite_eq_right h]
        apply List.Pairwise.cons
        · intro next member
          have canonical : next ∈ inserted :: entries :=
            (insertNat_perm inserted entries).mem_iff.mp member
          rcases List.mem_cons.mp canonical with rfl | member
          · exact Nat.le_of_not_le h
          · exact head next member
        · exact ih tail

private theorem sortNat_perm (values : List Nat) : (sortNat values).Perm values := by
  induction values with
  | nil =>
      exact List.Perm.nil
  | cons value values ih =>
      exact (insertNat_perm value (sortNat values)).trans (List.Perm.cons value ih)

private theorem sortNat_pairwise (values : List Nat) : List.Pairwise (· ≤ ·) (sortNat values) := by
  induction values with
  | nil =>
      exact List.Pairwise.nil
  | cons value values ih =>
      exact insertNat_pairwise value ih

/-- The private insertion sort supplies an ordered permutation witness for the
public median. -/
theorem median_has_sorted_permutation (values : List Nat) :
    ∃ ordered : List Nat,
      ordered.Perm values ∧
        ordered.Pairwise (· ≤ ·) ∧
          median values = ordered.getD (values.length / 2) 0 := by
  exact ⟨sortNat values, sortNat_perm values, sortNat_pairwise values, rfl⟩


def workFor (bits : Nat) : Option Nat := Zcash.Header.Compact.workFor bits

end Zcash.Validation.Historical
