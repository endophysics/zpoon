module

public import Zcash.Runtime.NU8SourceActionRows
public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Input

@[expose] public section

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8 Acceptance Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Validation.Historical.ActionAuthorization (ActionUse SourceAction SourceRows)
open MixedShielded (ActionCommitments ActionEphemerals)

/-- Compute the binding key from the ordered original commitments and the
owner's signed balance, without consulting either signature. -/
def sourceBindingKey (inputs : List PublicInputs) (balance : Int) : Hash32 :=
  (Zcash.Primitives.Pallas.group.bindingKey (inputs.map (·.cv)) balance).representation

private theorem encoded_field {w : Hash32} {f : BaseField} (h : decodeBase w = some f) :
    encodeBase f = w := BitVec.eq_of_toNat_eq
      ((encodeBase_value f).trans ((decodeBase_eq_some_iff _ _).mp h).symm)

private theorem encoded_bound (f : BaseField) : (encodeBase f).value < pallasQ := by
  rw [encodeBase_value]
  exact f.isLt

private theorem point_admitted {raw : Hash32} {p : Point} (h : Point.Decodes raw p) :
    actionPointCoordinates raw (encodeBase p.coordinates.1) (encodeBase p.coordinates.2) = true := by
  cases p with
  | identity =>
    change (0 : Hash32) = raw at h
    subst raw
    rfl
  | affine x y curve nx ny =>
    have nonzero : raw ≠ 0 := fun z =>
      Point.noConfusion ((Point.decodes_zero_iff _).mp (z ▸ h))
    have test : (raw == 0) = false := beq_eq_false_iff_ne.mpr nonzero
    have c := congrArg Fin.val curve
    change y.val * y.val % pallasQ = (x.val * x.val * x.val + 5) % pallasQ at c
    have repr : raw = BitVec.ofNat 256 (x.val + 2^255 * (y.val % 2)) := h.symm
    simp only [actionPointCoordinates, test, Bool.false_eq_true, ↓reduceIte, Point.coordinates,
      encodeBase_value, decide_eq_true_eq]
    exact ⟨x.isLt, y.isLt, nx, ny, c, repr⟩

private theorem nonzero {raw : Hash32} {p : Point} (h : Point.Decodes raw p) (notId : p ≠ .identity) :
    raw ≠ 0 := fun z => notId ((Point.decodes_zero_iff p).mp (z ▸ h))

private theorem modernRow {b flags a input} (row : Ironwood.RowSource b flags a input) :
    actionRowValid b flags a (input.instanceValues.map encodeBase) = true := by
  have hn := encoded_bound input.nullifier
  have hm := encoded_bound input.cmx
  have cv := point_admitted row.cv
  have rk := point_admitted row.rk
  simp only [PublicInputs.instanceValues, row.spend, row.output, row.cross, Option.map_some,
    Option.toList_some, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    actionRowValid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Ironwood.encode_flag]
  exact ⟨⟨⟨⟨encoded_bound _, row.anchor, encoded_field row.nullifier, hn,
    encoded_field row.cmx, hm, trivial, trivial, rfl⟩, cv⟩, nonzero row.rk row.rkNonidentity⟩, rk⟩

/-- Materialize the checked matrix and commitment vector simultaneously
from an independent traversal of the original Actions. -/
theorem modernMatrix {b flags actions inputs} (rows : OrderedActions (Ironwood.RowSource b flags) actions inputs) :
    actionRowsValid b flags actions (Ironwood.encodedRows inputs) = true ∧
      ActionCommitments (actions.map fun a => a.effect.cv) (inputs.map (·.cv)) := by
  induction rows with
  | nil => exact ⟨rfl, trivial⟩
  | cons row _ ih =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨modernRow row, ih.1⟩, row.cv, ih.2⟩

/-- The actual adapter reads the represented row at the original ordinal,
including any second occurrence of the same Action. -/
theorem modernAdapterAt {b flags inputs} (rows : OrderedActions (Ironwood.RowSource b flags) b.actions inputs)
    {n : Nat} {a : Action} (atAction : b.actions[n]? = some a) (key : Hash32) :
    ∃ input, inputs[n]? = some input ∧ Ironwood.RowSource b flags a input ∧
      (actionAdapterFromRows (Ironwood.encodedRows inputs) key).row b n a = input.instanceValues.map encodeBase := by
  let m : Ironwood.Matrix b flags b.actions (Ironwood.encodedRows inputs) := ⟨inputs, rows, rfl⟩
  obtain ⟨input, hit, source, atRow, _⟩ := m.atAction atAction
  exact ⟨input, hit, source, by simp [actionAdapterFromRows, atRow]⟩

private theorem adapterRoundtrip {b : ActionPlan} {rows : List (List Hash32)}
    (length : b.actions.length = rows.length) (key : Hash32) :
    b.actions.zipIdx.map (fun (a, i) => (actionAdapterFromRows rows key).row b i a) = rows := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases hit : b.actions[n]? with
  | none =>
    rw [List.getElem?_eq_none_iff.mpr (length ▸ List.getElem?_eq_none_iff.mp hit)]
    rfl
  | some a =>
    have lt := length ▸ (List.getElem?_eq_some_iff.mp hit).1
    simp [actionAdapterFromRows, List.getElem?_eq_getElem lt]

/-- Derive the entire V7 call layout from the original flags and ordered
representations; neither the matrix test nor the adapter round trip is an input. -/
theorem modernLayout_of_source {b flags inputs}
    (atFlags : b.source.body.effects.flags = some flags) (shape : Protocol.FlagsShape b.pool flags)
    (rows : OrderedActions (Ironwood.RowSource b flags) b.actions inputs) :
    let key := sourceBindingKey inputs b.source.owner.balance
    SourceArguments.modernAction b key (b.callsWith (Ironwood.encodedRows inputs) key) :=
  ⟨flags, _, atFlags, shape, (modernMatrix rows).1,
    adapterRoundtrip (by simpa [Ironwood.encodedRows] using rows.length_eq) _, rfl⟩

private theorem oldRow {iron tail anchor a sig use}
    (atAnchor : decodeBase tail.anchor = some anchor)
    (row : SourceAction anchor tail.flags (some (oldRestriction iron tail.flags)) a sig use) :
    MixedShielded.oldActionRow iron tail a (use.inputs.instanceValues.map encodeBase) = true := by
  have hn := encoded_bound use.inputs.nullifier
  have hm := encoded_bound use.inputs.cmx
  have cv := point_admitted row.cv
  have rk := point_admitted row.rk
  simp only [PublicInputs.instanceValues, row.anchor, row.spend, row.output, row.crossAddress,
    Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    MixedShielded.oldActionRow, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Ironwood.encode_flag]
  exact ⟨⟨⟨⟨encoded_field atAnchor, encoded_bound _, encoded_field row.nullifier, hn,
    encoded_field row.cmx, hm, trivial, trivial, rfl⟩, cv⟩, nonzero row.rk row.rkNonidentity⟩, rk⟩

/-- Historical source rows carry three independent original columns: effects,
signature spans and typed inputs. Their traversal preserves all three. -/
theorem oldMatrix {iron tail anchor actions sigs uses}
    (atAnchor : decodeBase tail.anchor = some anchor)
    (rows : SourceRows anchor tail.flags (some (oldRestriction iron tail.flags)) actions sigs uses) :
    MixedShielded.oldActionRows iron tail actions (Ironwood.encodedRows (uses.map ActionUse.inputs)) = true ∧
      ActionCommitments (actions.map (·.cv)) (uses.map (·.inputs.cv)) ∧
      ActionEphemerals (actions.map (·.ephemeralKey)) := by
  induction actions generalizing sigs uses with
  | nil =>
    cases sigs <;> cases uses <;> simp_all [SourceRows, MixedShielded.oldActionRows, Ironwood.encodedRows,
      ActionCommitments, ActionEphemerals]
  | cons a actions ih =>
    cases sigs with
    | nil => contradiction
    | cons sig sigs =>
      cases uses with
      | nil => contradiction
      | cons u uses =>
        obtain ⟨head, rest⟩ := rows
        obtain ⟨checked, cv, epks⟩ := ih rest
        exact ⟨Bool.and_eq_true_iff.mpr ⟨oldRow atAnchor head, checked⟩, ⟨head.cv, cv⟩,
          ⟨⟨u.ephemeral, head.ephemeral, head.ephemeralNonidentity⟩, epks⟩⟩

/-- The historical calls use the original mixed transaction's common message,
the original tail spans, and the mathematical binding key. -/
def historicalCalls (r : MixedShielded.OldRow) (c : Zcash.Pools.Orchard.WireV5.View)
    (t : Zcash.Pools.Orchard.WireV5.Tail.View) (uses : List ActionUse) : List Call :=
  let inputs := uses.map ActionUse.inputs
  ⟨.aggregateProof, .proof (Ironwood.encodedRows inputs) (t.proof.extract r.view.bytes)⟩ ::
    (((c.actions.zip t.actionSigs).zipIdx.map fun ((a, sig), i) =>
      Call.mk (.actionSignature i) (.signature a.rk r.message (sig.extract r.view.bytes))) ++
    [⟨.binding, .signature (sourceBindingKey inputs t.balance) r.message (t.bindingSig.extract r.view.bytes)⟩])

/-- Derive the historical association on the selected region and original
proof/signature spans, without assuming the executable row checks. -/
theorem oldLayout_of_source {r iron c t anchor uses}
    (region : r.view.region (if iron then .ironwood else .orchard) = some c)
    (tail : c.tail = some t) (atAnchor : decodeBase t.anchor = some anchor)
    (flags : t.flags.toNat < (if iron then 8 else 4))
    (count : 0 < c.actions.length ∧ c.actions.length < 65536)
    (rows : SourceRows anchor t.flags (some (oldRestriction iron t.flags)) c.actions t.actionSigs uses) :
    SourceArguments.oldAction r iron (sourceBindingKey (uses.map ActionUse.inputs) t.balance)
      (historicalCalls r c t uses) := by
  exact ⟨c, t, _, region, tail, rows.lengths.1.symm.trans rows.lengths.2, count.1, count.2,
    flags, (oldMatrix atAnchor rows).1, rfl⟩

-- Freeze the positional expectation independently of the adapter: both
-- source rows repeat, and the two rows cannot be supplied by a constant lookup.
example {b : ActionPlan} {flags : UInt8} {a d : Action} {x y : PublicInputs}
    (order : b.actions = [a,d,a,d]) (first : Ironwood.RowSource b flags a x)
    (second : Ironwood.RowSource b flags d y) (different : x ≠ y) (key : Hash32) :
    let adapter := actionAdapterFromRows (Ironwood.encodedRows [x,y,x,y]) key
    b.actions.zipIdx.map (fun (act,i) => adapter.row b i act) =
      [x.instanceValues.map encodeBase, y.instanceValues.map encodeBase,
       x.instanceValues.map encodeBase, y.instanceValues.map encodeBase] ∧
      adapter.row b 2 a ≠ adapter.row b 3 d := by
  have rows : OrderedActions (Ironwood.RowSource b flags) b.actions [x,y,x,y] :=
    order.symm ▸ .cons first (.cons second (.cons first (.cons second .nil)))
  refine ⟨adapterRoundtrip (actionRowsValid_length (modernMatrix rows).1) key, ?_⟩
  obtain ⟨input₂, at₂, _, row₂⟩ := modernAdapterAt rows (n := 2) (a := a) (by simp [order]) key
  obtain ⟨input₃, at₃, _, row₃⟩ := modernAdapterAt rows (n := 3) (a := d) (by simp [order]) key
  change some x = some input₂ at at₂
  change some y = some input₃ at at₃
  cases Option.some.inj at₂
  cases Option.some.inj at₃
  rw [row₂, row₃]
  exact fun eq => different (Ironwood.input_eq_of_encoded eq)

end Zcash.Runtime.NU8SourceAction
