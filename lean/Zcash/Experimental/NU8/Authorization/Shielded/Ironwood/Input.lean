module

public import Zcash.Primitives.Ironwood.Input
public import Zcash.Experimental.NU8.Authorization.Shielded.ActionCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded

/-- The selected circuit predicate is not the decoded Ironwood permission. -/
def restriction (pool : Pool) (flags : UInt8) : Bool :=
  match pool with
  | .orchard => true
  | .ironwood => !Protocol.enableCrossAddress flags

/-- Canonical source fields, without either a provider-verdict claim or an
interpretation of the ephemeral key, which is not a circuit input. -/
structure RowSource (p : ActionPlan) (flags : UInt8) (a : Action) (i : PublicInputs) : Prop where
  anchor : (encodeBase i.anchor).toWireBytes =
    p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes
  cv : Point.Decodes a.effect.cv i.cv
  nullifier : decodeBase a.effect.nullifier = some i.nullifier
  rk : Point.Decodes a.effect.rk i.rk
  rkNonidentity : i.rk ≠ .identity
  cmx : decodeBase a.effect.cmx = some i.cmx
  spend : i.enableSpends = Protocol.enableSpends flags
  output : i.enableOutputs = Protocol.enableOutputs flags
  cross : i.disableCrossAddress = some (restriction p.pool flags)

def proofBytes (p : ActionPlan) : ByteArray :=
  p.source.body.auth.proof.extract p.source.owner.authCursor.bytes

def encodedRows (inputs : List PublicInputs) : List (List Hash32) :=
  inputs.map fun i => i.instanceValues.map encodeBase

theorem encode_canonical (raw : Hash32) (bounded : raw.value < pallasQ) :
    encodeBase ⟨raw.value, bounded⟩ = raw :=
  BitVec.eq_of_toNat_eq (encodeBase_value _)

theorem encode_flag (f : Bool) :
    encodeBase (flagField f) = BitVec.ofNat 256 (if f then 1 else 0) := by
  cases f <;> rfl

private theorem field_eq {a b : BaseField} (same : encodeBase a = encodeBase b) : a = b := by
  have decoded := congrArg decodeBase same
  simpa only [decodeBase_encodeBase, Option.some.injEq] using decoded

private theorem flag_eq {a b : Bool} (same : encodeBase (flagField a) = encodeBase (flagField b)) : a = b := by
  cases a <;> cases b <;> simp_all [encode_flag]

private theorem point_eq {a b : Point} (x : a.coordinates.1 = b.coordinates.1)
    (y : a.coordinates.2 = b.coordinates.2) : a = b := by
  have eq : a.coordinates = b.coordinates := Prod.ext x y
  cases a with
  | identity =>
    exact (Point.extract_eq_zero_iff b).mp (congrArg Prod.fst eq.symm) |>.symm
  | affine xa ya ac ax ay =>
    cases b with
    | identity => exact ((Point.extract_eq_zero_iff (.affine xa ya ac ax ay)).mp x)
    | affine xb yb bc bx by' =>
      cases x
      cases y
      rfl

private theorem cross_eq {a b : Option Bool}
    (same : ((a.map flagField).toList.map encodeBase) = ((b.map flagField).toList.map encodeBase)) :
    a = b := by
  cases a <;> cases b
  · rfl
  · simp at same
  · simp at same
  · simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at same
    exact congrArg some (flag_eq same)

/-- An equal encoded circuit row cannot change a logical instance. Equality
of instances still says nothing about equality of original occurrences. -/
theorem input_eq_of_encoded {a b : PublicInputs}
    (same : a.instanceValues.map encodeBase = b.instanceValues.map encodeBase) : a = b := by
  cases a
  cases b
  simp only [PublicInputs.instanceValues, List.cons_append, List.nil_append, List.map_cons,
    List.cons.injEq] at same
  obtain ⟨anchor, cx, cy, nf, rx, ry, cmx, spend, output, cross⟩ := same
  cases field_eq anchor; cases point_eq (field_eq cx) (field_eq cy); cases field_eq nf
  cases point_eq (field_eq rx) (field_eq ry); cases field_eq cmx
  cases flag_eq spend; cases flag_eq output; cases cross_eq cross
  rfl

/-- Invert the existing coordinate check without a square root or a modular
reduction of any supplied coordinate. The admitted identity row is (0,0). -/
def checkedPoint (raw x y : Hash32) (valid : actionPointCoordinates raw x y = true) :
    {p : Point // Point.Decodes raw p ∧ encodeBase p.coordinates.1 = x ∧
      encodeBase p.coordinates.2 = y} := by
  by_cases zero : raw = 0
  · have xy : x = 0 ∧ y = 0 := by simpa [actionPointCoordinates, zero] using valid
    obtain ⟨rfl, rfl⟩ := xy
    exact ⟨.identity, zero.symm, rfl, rfl⟩
  · have test : (raw == 0) = false := by simpa using zero
    simp only [actionPointCoordinates, test, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at valid
    obtain ⟨hx, hy, nx, ny, curve, repr⟩ := valid
    let X : BaseField := ⟨x.value, hx⟩
    let Y : BaseField := ⟨y.value, hy⟩
    have onCurve : baseOfNat (Y.val * Y.val) = baseOfNat (X.val * X.val * X.val + 5) :=
      Fin.ext curve
    exact ⟨.affine X Y onCurve nx ny, repr.symm, encode_canonical x hx, encode_canonical y hy⟩

def decodeRow (p : ActionPlan) (flags : UInt8) (a : Action) :
    (row : List Hash32) → actionRowValid p flags a row = true →
    {i : PublicInputs // RowSource p flags a i ∧ i.instanceValues.map encodeBase = row}
  | [anchor, cx, cy, nf, rx, ry, cmx, spends, outputs, cross], valid => by
    simp only [actionRowValid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at valid
    obtain ⟨⟨⟨fields, cvValid⟩, rkNonzero⟩, rkValid⟩ := valid
    obtain ⟨ha, anchorAt, nfAt, hn, cmxAt, hm, spendAt, outputAt, crossAt⟩ := fields
    let cv := checkedPoint a.effect.cv cx cy cvValid
    let rk := checkedPoint a.effect.rk rx ry rkValid
    let A : BaseField := ⟨anchor.value, ha⟩
    let N : BaseField := ⟨nf.value, hn⟩
    let M : BaseField := ⟨cmx.value, hm⟩
    refine ⟨⟨A, cv.val, N, rk.val, M, Protocol.enableSpends flags, Protocol.enableOutputs flags,
      some (restriction p.pool flags)⟩, ⟨?_, cv.property.1, ?_, rk.property.1, ?_, ?_, rfl, rfl, rfl⟩, ?_⟩
    · rw [encode_canonical anchor ha]; exact anchorAt
    · rw [← nfAt]; exact (decodeBase_eq_some_iff _ _).mpr rfl
    · intro identity
      change rk.val = .identity at identity
      have := rk.property.1
      rw [identity] at this
      exact rkNonzero (this.symm.trans Point.identity_representation)
    · rw [← cmxAt]; exact (decodeBase_eq_some_iff _ _).mpr rfl
    · simp only [PublicInputs.instanceValues, Option.map_some, Option.toList_some, List.cons_append,
        List.nil_append, List.map_cons, List.map_nil, cv.property.2.1, cv.property.2.2,
        rk.property.2.1, rk.property.2.2, encode_flag, restriction, A, N, M,
        encode_canonical anchor ha, encode_canonical nf hn, encode_canonical cmx hm,
        spendAt, outputAt, crossAt]
      rfl
  | [], valid | [_], valid | [_, _], valid | [_, _, _], valid | [_, _, _, _], valid
  | [_, _, _, _, _], valid | [_, _, _, _, _, _], valid | [_, _, _, _, _, _, _], valid
  | [_, _, _, _, _, _, _, _], valid | [_, _, _, _, _, _, _, _, _], valid
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, valid => by
    simp [actionRowValid] at valid

structure Matrix (p : ActionPlan) (flags : UInt8) (actions : List Action)
    (rows : List (List Hash32)) where
  inputs : List PublicInputs
  source : OrderedActions (RowSource p flags) actions inputs
  encoded : encodedRows inputs = rows

/-- Complete on checked rows; the proof arguments erase. No caller-supplied
second instance list, truncating zip, or equality-based Action lookup. -/
def decodeRows (p : ActionPlan) (flags : UInt8) :
    (actions : List Action) → (rows : List (List Hash32)) →
    actionRowsValid p flags actions rows = true → Matrix p flags actions rows
  | [], [], _ => ⟨[], .nil, rfl⟩
  | a :: actions, row :: rows, valid =>
    have pair : actionRowValid p flags a row = true ∧ actionRowsValid p flags actions rows = true := by
      simpa only [actionRowsValid, Bool.and_eq_true] using valid
    let first := decodeRow p flags a row pair.1
    let rest := decodeRows p flags actions rows pair.2
    ⟨first.val :: rest.inputs, .cons first.property.1 rest.source, by
      change first.val.instanceValues.map encodeBase :: encodedRows rest.inputs = row :: rows
      rw [first.property.2, rest.encoded]⟩
  | [], _ :: _, valid | _ :: _, [], valid => by simp [actionRowsValid] at valid

private theorem ordered_at {α β} {rel : α → β → Prop} {xs ys} (ordered : OrderedActions rel xs ys)
    {i : Nat} {a : α} (atAction : xs[i]? = some a) : ∃ b, ys[i]? = some b ∧ rel a b := by
  induction ordered generalizing i with
  | nil => simp at atAction
  | cons first _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atAction
      cases atAction
      exact ⟨_, rfl, first⟩
    | succ i => exact ih (by simpa using atAction)

theorem Matrix.atAction {p flags actions rows} (m : Matrix p flags actions rows)
    {i : Nat} {a : Action} (atAction : actions[i]? = some a) :
    ∃ input, m.inputs[i]? = some input ∧ RowSource p flags a input ∧
      rows[i]? = some (input.instanceValues.map encodeBase) ∧ input.instanceValues.length = 10 := by
  obtain ⟨input, hit, source⟩ := ordered_at m.source atAction
  exact ⟨input, hit, source, by rw [← m.encoded]; simp [encodedRows, List.getElem?_map, hit],
    PublicInputs.instanceValues_length (revision := .postNu63) (by simp [PublicInputs.CircuitDomain, source.cross])⟩

theorem Matrix.domain {p flags actions rows} (m : Matrix p flags actions rows) :
    ∀ input ∈ m.inputs, input.CircuitDomain .postNu63 := by
  intro input mem
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [← m.source.length_eq] at lt
  obtain ⟨v, atInput, src, _, _⟩ := m.atAction (List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩)
  rw [hit] at atInput
  cases atInput
  simp [PublicInputs.CircuitDomain, src.cross]

end Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
