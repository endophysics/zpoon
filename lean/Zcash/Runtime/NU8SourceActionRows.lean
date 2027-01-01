module

public import Zcash.Runtime.NU8SourceActionPrepare
public import Zcash.Experimental.NU8.Acceptance.SourcePrimitives
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheckFold
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheckSource
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import Zcash.Validation.Historical.Pallas.Realization
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8 Acceptance LocalActionCheck Authorization.Shielded
open Zcash.Validation.Historical.ActionAuthorization (ActionDomain ActionUse SourceAction)
open MixedShielded (Job ActionEphemerals oldActionRow oldActionRows)
open Zcash.Primitives.Pallas (representation_injective)

private theorem point_eq {w : Hash32} {a b : Point} (ha : Point.Decodes w a)
    (hb : Point.Decodes w b) : a = b := representation_injective (ha.trans hb.symm)

private theorem epk_mem {ks : List Hash32} (h : ActionEphemerals ks) {k : Hash32} (mem : k ∈ ks) :
    ∃ p, Point.Decodes k p ∧ p ≠ .identity := by
  induction ks with
  | nil => simp at mem
  | cons head ks ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h.1
    · exact ih h.2 tail

private theorem field_bounded {w : Hash32} {f : BaseField} (h : decodeBase w = some f) :
    w.value < pallasQ := ((decodeBase_eq_some_iff _ _).mp h).symm ▸ f.isLt

private theorem encoded_field {w : Hash32} {f : BaseField} (h : decodeBase w = some f) :
    encodeBase f = w := BitVec.eq_of_toNat_eq
      ((encodeBase_value f).trans ((decodeBase_eq_some_iff _ _).mp h).symm)

private theorem nonidentity {w : Hash32} {p : Point} (raw : w ≠ 0) (h : Point.Decodes w p) :
    p ≠ .identity := fun id => raw (h.symm.trans (id ▸ Point.identity_representation))

/-- The selected historical statement uses the same restriction bit as its
V7 pool; the historical flags and the original tail remain distinct inputs. -/
def oldRestriction (iron : Bool) (flags : UInt8) : Bool :=
  if iron then !Zcash.Validation.Historical.V6Projection.Body.enableCrossAddress flags else true

private theorem oldCoordinates {iron t a rows} (valid : oldActionRow iron t a rows = true) :
    t.anchor.value < pallasQ ∧
    ((∃ e, Point.Decodes a.ephemeralKey e ∧ e ≠ .identity) → ActionDomain a) ∧
    ∀ {anchor s u}, decodeBase t.anchor = some anchor →
      SourceAction anchor t.flags (some (oldRestriction iron t.flags)) a s u →
      u.inputs.instanceValues.map encodeBase = rows := by
  match rows with
  | [anchor, cx, cy, nf, rx, ry, cmx, spends, outputs, cross] =>
    simp only [oldActionRow, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at valid
    obtain ⟨⟨⟨⟨rfl, ha, rfl, hn, rfl, hm, hs, ho, hc⟩, cvOk⟩, rkNonzero⟩, rkOk⟩ := valid
    let cv := Ironwood.checkedPoint a.cv cx cy cvOk
    let rk := Ironwood.checkedPoint a.rk rx ry rkOk
    refine ⟨ha, fun epk => ⟨hn, hm, ⟨cv.val, cv.property.1⟩,
      ⟨rk.val, rk.property.1, nonidentity rkNonzero rk.property.1⟩, epk⟩, ?_⟩
    intro anchor s u atAnchor source
    have cvEq := point_eq source.cv cv.property.1
    have rkEq := point_eq source.rk rk.property.1
    simp only [PublicInputs.instanceValues, source.anchor, source.spend, source.output, source.crossAddress,
      Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      cvEq, rkEq, cv.property.2.1, cv.property.2.2, rk.property.2.1, rk.property.2.2,
      encoded_field atAnchor, encoded_field source.nullifier, encoded_field source.cmx,
      Ironwood.encode_flag, hs, ho, oldRestriction, hc]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [oldActionRow] at valid

private theorem modernRows_eq {j b flags rows} (p : Prepared (.v7 j))
    (atBundle : j.bundle = .protocol b) (atFlags : b.source.body.effects.flags = some flags)
    (valid : actionRowsValid b flags b.actions rows = true) :
    Ironwood.encodedRows p.input.actions = rows := by
  let m := Ironwood.decodeRows b flags b.actions rows valid
  apply List.ext_getElem?
  intro i
  cases hit : b.actions[i]? with
  | none =>
    have ge := List.getElem?_eq_none_iff.mp hit
    obtain ⟨_, _, _, _, _, wire⟩ := p.modern atBundle
    have length : p.input.actions.length = b.actions.length := by
      simp only [p.inputAt, List.length_map]
      simpa [wire, modernWire] using p.rows.lengths.1
    have noLocal : p.input.actions[i]? = none := List.getElem?_eq_none_iff.mpr (length.symm ▸ ge)
    have noSource : rows[i]? = none := List.getElem?_eq_none_iff.mpr (actionRowsValid_length valid ▸ ge)
    simp [Ironwood.encodedRows, List.getElem?_map, noLocal, noSource]
  | some a =>
    obtain ⟨input, atInput, src, atRow, _⟩ := m.atAction hit
    obtain ⟨f, got, atF, atLocal, localSrc, _, _⟩ := p.modernActionAt atBundle hit
    have same := Option.some.inj (atF.symm.trans atFlags)
    subst f
    have anchors := congrArg Hash32.ofWireBytes (localSrc.anchor.trans src.anchor.symm)
    simp only [Hash32.ofWireBytes_toWireBytes, Option.some.injEq] at anchors
    have anchorEq := congrArg decodeBase anchors
    simp only [decodeBase_encodeBase, Option.some.injEq] at anchorEq
    have agree : got = input := by
      cases got
      cases input
      exact PublicInputs.mk.injEq .. |>.mpr ⟨anchorEq,
        point_eq localSrc.cv src.cv, Option.some.inj (localSrc.nullifier.symm.trans src.nullifier),
        point_eq localSrc.rk src.rk, Option.some.inj (localSrc.cmx.symm.trans src.cmx),
        localSrc.spend.trans src.spend.symm, localSrc.output.trans src.output.symm,
        localSrc.cross.trans src.cross.symm⟩
    simp [Ironwood.encodedRows, List.getElem?_map, atLocal, atRow, agree]

private theorem oldRows_eq {i tx prev msg iron c t rows}
    (p : Prepared (.old i tx prev msg (if iron then .ironwood else .orchard)))
    (len : c.actions.length = t.actionSigs.length)
    (wire : p.wire = oldWire tx (if iron then .ironwood else .orchard) msg c t)
    (valid : oldActionRows iron t c.actions rows = true) :
    Ironwood.encodedRows p.input.actions = rows := by
  have atAnchor : decodeBase t.anchor = some p.anchor := by simpa [wire, oldWire] using p.anchorAt
  have cross : p.wire.cross = oldRestriction iron t.flags := by
    rw [wire]
    cases iron <;> rfl
  have cols := zipColumns (raw := tx.bytes) (msg := msg) len
  have effects : p.wire.actions.map (·.effect) = c.actions := by rw [wire]; exact cols.1
  have flags : p.wire.flags = t.flags := by rw [wire]; rfl
  apply List.ext_getElem?
  intro n
  cases hit : c.actions[n]? with
  | none =>
    have ge := List.getElem?_eq_none_iff.mp hit
    have length : p.input.actions.length = c.actions.length := by
      simp only [p.inputAt, List.length_map]
      simpa only [effects] using p.rows.lengths.1
    have noLocal : p.input.actions[n]? = none := List.getElem?_eq_none_iff.mpr (length.symm ▸ ge)
    have noSource : rows[n]? = none := List.getElem?_eq_none_iff.mpr (MixedShielded.oldActionRows_length valid ▸ ge)
    simp [Ironwood.encodedRows, List.getElem?_map, noLocal, noSource]
  | some a =>
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨s, atSig⟩ : ∃ s, t.actionSigs[n]? = some s := ⟨_,List.getElem?_eq_getElem (len ▸ lt)⟩
    obtain ⟨row, atRow⟩ : ∃ row, rows[n]? = some row :=
      ⟨_,List.getElem?_eq_getElem (MixedShielded.oldActionRows_length valid ▸ lt)⟩
    let slot : ActionSite := ⟨a,s,tx.bytes,msg⟩
    have atSlot : p.wire.actions[n]? = some slot := by
      simp [wire, oldWire, List.getElem?_zipWith, hit, atSig, slot]
    obtain ⟨u, _, atInput, source⟩ := p.useAt atSlot
    rw [cross, flags] at source
    have encoded := (oldCoordinates (MixedShielded.oldActionRows_at valid hit atRow)).2.2 atAnchor source
    simp [Ironwood.encodedRows, List.getElem?_map, atInput, atRow, encoded]

/-- The order and arguments before verification, with the binding key as an
explicit argument so the layout is compared before any signature check. -/
def preparedCalls {site} (p : Prepared site) (key : Hash32) : List Call :=
  ⟨.aggregateProof, .proof (Ironwood.encodedRows p.input.actions) p.input.proof⟩ ::
    (p.wire.spendCalls ++ [p.wire.bindingCall key])

private theorem oldSpends {tx pool msg c t} :
    (oldWire tx pool msg c t).spendCalls =
      ((c.actions.zip t.actionSigs).zipIdx.map (fun ((a,s), n) =>
        Call.mk (.actionSignature n) (.signature a.rk msg (s.extract tx.bytes)))) := by
  apply List.ext_getElem?
  intro n
  simp only [oldWire, Wire.spendCalls, ActionSite.spendCall, List.getElem?_map, List.getElem?_zipIdx,
    Nat.zero_add, Option.map_map, List.zip, List.getElem?_zipWith, Function.comp_def]
  cases c.actions[n]? <;> cases t.actionSigs[n]? <;> rfl

theorem oldLayout {r iron key calls} (layout : SourceArguments.oldAction r iron key calls)
    (epks : ∀ c, r.view.region (if iron then .ironwood else .orchard) = some c →
      ActionEphemerals (c.actions.map (·.ephemeralKey))) :
    ∃ p : Prepared (.old r.ordinal r.view r.previousOutputs r.message (if iron then .ironwood else .orchard)),
      LocalActionCheck.prepare (.old r.ordinal r.view r.previousOutputs r.message
        (if iron then .ironwood else .orchard)) = .ok p ∧ preparedCalls p key = calls := by
  obtain ⟨c,t,rows,region,tail,len,pos,_,flags,matrix,rfl⟩ := layout
  have lenRows := MixedShielded.oldActionRows_length matrix
  have atFirst := List.getElem?_eq_getElem pos
  have atRow := List.getElem?_eq_getElem (lenRows ▸ pos)
  have anchor := (oldCoordinates (MixedShielded.oldActionRows_at matrix atFirst atRow)).1
  have domain : ∀ a ∈ c.actions, ActionDomain a := by
    intro a mem
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    have atRow := List.getElem?_eq_getElem (lenRows ▸ (List.getElem?_eq_some_iff.mp hit).1)
    exact (oldCoordinates (MixedShielded.oldActionRows_at matrix hit atRow)).2.1
      (epk_mem (epks c region) (List.mem_map_of_mem mem))
  have flagBound : t.flags.toNat < (if iron then .ironwood else .orchard :
      Zcash.Validation.Historical.ActionAuthorization.Pool).rawFlagsBound := by
    cases iron <;> exact flags
  obtain ⟨p, prepared, wire⟩ := prepareOld_of_source region tail len flagBound anchor domain
  have proofAt := congrArg Zcash.Primitives.Ironwood.Input.proof p.inputAt
  refine ⟨p, prepared, ?_⟩
  simp only [preparedCalls, oldRows_eq p len wire matrix, proofAt, wire, oldSpends]
  rfl

theorem modernLayout {j b key calls} (atBundle : j.bundle = .protocol b) (encoding : VariantZero b)
    (layout : SourceArguments.modernAction b key calls)
    (epks : ActionEphemerals (b.actions.map (·.effect.ephemeralKey))) (pos : 0 < b.actions.length) :
    ∃ p : Prepared (.v7 j), LocalActionCheck.prepare (.v7 j) = .ok p ∧ preparedCalls p key = calls := by
  obtain ⟨flags, rows, atFlags, shape, matrix, _, rfl⟩ := layout
  let decoded := Ironwood.decodeRows b flags b.actions rows matrix
  have domain : ∀ a ∈ b.actions, ActionDomain a.effect := by
    intro a mem
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨input, _, src, _, _⟩ := decoded.atAction hit
    exact ⟨field_bounded src.nullifier, field_bounded src.cmx, ⟨input.cv, src.cv⟩,
      ⟨input.rk, src.rk, src.rkNonidentity⟩, epk_mem epks (List.mem_map_of_mem mem)⟩
  obtain ⟨row, _, src, _, _⟩ := decoded.atAction (List.getElem?_eq_getElem pos)
  obtain ⟨p, prepared, wire⟩ := prepareModern_of_source atBundle encoding atFlags shape src.anchor domain
  have proofAt := congrArg Zcash.Primitives.Ironwood.Input.proof p.inputAt
  refine ⟨p, prepared, ?_⟩
  simp only [preparedCalls, modernRows_eq p atBundle atFlags matrix, proofAt, wire, modernSpends]
  rfl

theorem prepared_keyFold {j site} (p : Prepared site) (h : select j = .ok (some site)) :
    j.KeyFold Zcash.Primitives.Pallas.group p.bindingPoint.representation :=
  (preparedJob p h).1

end Zcash.Runtime.NU8SourceAction
