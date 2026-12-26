import Ironwood.Circuits.Poseidon.HashTheorems
import Zcash.Primitives.Pallas.Wire

/-! Orchard uses the imported, executable, value-level P128Pow5T3 program.
This opt-in import does not load the Action circuit or verifier certificates. -/
namespace Zcash.Primitives.Poseidon

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas (decodeField decodeField_iff ofField toField)
open Zcash.Circuits (Fp)
open Zcash.Circuits.Poseidon Zcash.Circuits.Poseidon.Permute

/-- `poseidonhash`, `concreteprfs`: exactly two Pallas-base field words; the
nullifier key goes first. This is not a byte-string hash. -/
def hash (nk rho : BaseField) : BaseField :=
  ofField (Hash.ConstantLength.value #v[toField nk, toField rho])

@[simp] theorem hash_ironwood (nk rho : BaseField) :
    toField (hash nk rho) = Hash.ConstantLength.value #v[toField nk, toField rho] := rfl

/-- Canonical little-endian inputs, with exact width and no modular decoding. -/
def hashBytes (nk rho : ByteArray) : Option ByteArray := do
  return (encodeBase (hash (← decodeField nk) (← decodeField rho))).toWireBytes

theorem hashBytes_readback (nk rho out : ByteArray) :
    hashBytes nk rho = some out ↔ ∃ a b : BaseField,
      nk = (encodeBase a).toWireBytes ∧ rho = (encodeBase b).toWireBytes ∧
      out = (encodeBase (hash a b)).toWireBytes := by
  change ((decodeField nk).bind fun a => (decodeField rho).bind fun b =>
    some (encodeBase (hash a b)).toWireBytes) = some out ↔ _
  simp only [Option.bind_eq_some_iff, decodeField_iff, Option.some.injEq]
  exact ⟨fun ⟨a, ha, b, hb, eq⟩ => ⟨a, b, ha, hb, eq.symm⟩,
    fun ⟨a, b, ha, hb, eq⟩ => ⟨a, ha, b, hb, eq.symm⟩⟩

theorem hashBytes_encode (nk rho : BaseField) :
    hashBytes (encodeBase nk).toWireBytes (encodeBase rho).toWireBytes =
      some (encodeBase (hash nk rho)).toWireBytes :=
  (hashBytes_readback _ _ _).mpr ⟨nk, rho, rfl, rfl, rfl⟩

/-- The selected table has 64 rows. Out-of-range defaults in the port are not
part of the protocol parameter domain. -/
def roundConstants (i : Fin 64) : State Fp := P128Pow5T3.roundConstants i.val

/-- Output coordinate first, input coordinate second. -/
def mds (row col : Fin 3) : Fp := P128Pow5T3.mds row.val col.val

/-- A raw entry stores least significant limb first; its value is unreduced
whenever the assembled integer is already canonical. -/
theorem raw_val (a b c d : Nat) (canonical : a + 2^64*b + 2^128*c + 2^192*d < pallasQ) :
    (P128Pow5T3.fromRaw a b c d).val = a + 2^64*b + 2^128*c + 2^192*d := by
  rw [P128Pow5T3.fromRaw, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt canonical

private def mix (s : State Fp) : State Fp :=
  let row (i : Fin 3) := s.x0 * mds i 0 + s.x1 * mds i 1 + s.x2 * mds i 2
  ⟨row 0, row 1, row 2⟩

/-- Ordinary (not paired or transformed) round relation: add constants, take
fifth powers in the selected coordinates, multiply by MDS on the left. -/
def scheduledRound (i : Fin 64) (s : State Fp) : State Fp :=
  let rc := roundConstants i
  let x := s.x0 + rc.x0
  let y := s.x1 + rc.x1
  let z := s.x2 + rc.x2
  if i.val < 4 ∨ 60 ≤ i.val then mix ⟨x^5, y^5, z^5⟩ else mix ⟨x^5, y, z⟩

def scheduledPermutation (s : State Fp) : State Fp :=
  Fin.foldl 64 (fun s i => scheduledRound i s) s

private theorem full_eq (i : Fin 64) (s : State Fp) (full : i.val < 4 ∨ 60 ≤ i.val) :
    FullRound.value (FullRound.params P128Pow5T3.roundConstants P128Pow5T3.mds i.val) s =
      scheduledRound i s := by
  simp [scheduledRound, full, mix, mds, roundConstants, FullRound.value, FullRound.params,
    pow5, pow_succ, mul_assoc]

private theorem pair_eq (i : Nat) (lo : 4 ≤ i) (hi : i + 1 < 60) (s : State Fp) :
    PartialRounds.value (PartialRounds.paramsP128 P128Pow5T3.roundConstants i) s =
      scheduledRound ⟨i + 1, by omega⟩ (scheduledRound ⟨i, by omega⟩ s) := by
  have p : ¬ (i < 4 ∨ 60 ≤ i) := by omega
  have q : ¬ (i + 1 < 4 ∨ 59 ≤ i) := by omega
  simp [scheduledRound, p, q, mix, mds, roundConstants, PartialRounds.value,
    PartialRounds.mid0SboxValue, PartialRounds.paramsP128, PartialRounds.params,
    pow5, pow_succ, mul_assoc]

private theorem splitPairs (f : Nat → State Fp → State Fp) (n : Nat) (s : State Fp) :
    Fin.foldl n (fun x i => f (2 * i.val + 1) (f (2 * i.val) x)) s =
      Fin.foldl (2 * n) (fun x i => f i.val x) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ_last, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Fin.foldl_succ_last, Fin.foldl_succ_last]
    simpa using congrArg (fun x => f (2 * n + 1) (f (2 * n) x)) ih

set_option maxHeartbeats 1000000 in
/-- Universal schedule agreement: four full rounds, 56 ordinary partial
rounds, four full rounds. Inverse MDS is not applied in the value transition. -/
theorem permutation_schedule (s : State Fp) :
    Permute.concreteValue s = scheduledPermutation s := by
  let step (i : Nat) (x : State Fp) := if h : 4 + i < 64 then scheduledRound ⟨4 + i, h⟩ x else x
  have first : (fun x (i : Fin 4) => FullRound.value
      (FullRound.params P128Pow5T3.roundConstants P128Pow5T3.mds i.val) x) =
      fun x i => scheduledRound ⟨i.val, by omega⟩ x := by
    funext x i
    exact full_eq ⟨i.val, by omega⟩ x (Or.inl i.isLt)
  have middle : (fun x (i : Fin 28) => PartialRounds.value
      (PartialRounds.paramsP128 P128Pow5T3.roundConstants (4 + 2 * i.val)) x) =
      fun x i => step (2 * i.val + 1) (step (2 * i.val) x) := by
    funext x i
    have bound := i.isLt
    rw [pair_eq _ (by omega) (by omega)]
    simp [step, ← Nat.add_assoc, show 4 + 2 * i.val < 64 by omega,
      show 4 + 2 * i.val + 1 < 64 by omega]
  have last : (fun x (i : Fin 4) => FullRound.value
      (FullRound.params P128Pow5T3.roundConstants P128Pow5T3.mds (4 + 56 + i.val)) x) =
      fun x i => scheduledRound ⟨60 + i.val, by omega⟩ x := by
    funext x i
    exact full_eq ⟨60 + i.val, by omega⟩ x (Or.inr (Nat.le_add_right 60 i.val))
  unfold Permute.concreteValue Permute.value scheduledPermutation
  rw [first, middle, last]
  dsimp only
  rw [splitPairs step 28, Fin.foldl_add (n := 60) (m := 4), Fin.foldl_add (n := 4) (m := 56)]
  have steps : (fun x (i : Fin 56) => step i.val x) =
      fun x i => scheduledRound ⟨4 + i.val, by omega⟩ x := by
    funext x i
    exact dite_eq_left (show 4 + i.val < 64 by omega)
  rw [steps]
  rfl

/-- The exactly two-element sponge loads both words in a single absorption,
with no padding, and returns coordinate zero. -/
theorem hash_schedule (nk rho : BaseField) :
    toField (hash nk rho) = (scheduledPermutation ⟨toField nk, toField rho, (2^65 : Nat)⟩).x0 := by
  let input : Sponge.AddInputInput Fp :=
    { initialState := ⟨0, 0, (2^65 : Nat)⟩
      input := ⟨toField nk, toField rho⟩ }
  have absorption : Sponge.AddInput.value input = ⟨toField nk, toField rho, (2^65 : Nat)⟩ := by
    simp only [input, Sponge.AddInput.value, zero_add]
  calc
    toField (hash nk rho) = (Permute.concreteValue (Sponge.AddInput.value input)).x0 := rfl
    _ = _ := by rw [absorption, permutation_schedule]

end Zcash.Primitives.Poseidon
