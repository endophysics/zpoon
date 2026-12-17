module

public import Zcash.Transaction.V7.Shielded.Spec
public import Zcash.Pools.Sapling.WireV5.Proofs
public import Zcash.Pools.Orchard.WireV5.Proofs
public import Zcash.Encoding.Fields.LocalityProofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

/-- A selected source interval in the original bounded payload. -/
def Located (outer first last : Cursor) : Prop :=
  first.bytes = outer.bytes ∧ first.limit = outer.limit ∧
  outer.position ≤ first.position ∧ last.position ≤ outer.limit

private theorem indexBound {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  exact List.getElem?_eq_some_iff.mp h |>.1

private theorem indexExists {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ x, xs[i]? = some x := by
  exact ⟨xs[i], by simp⟩

private theorem recordMinimum : ElementMinimum 0 RecordSpec := by
  intro c r n h
  obtain ⟨a, info, sig⟩ := h.1
  have x := info.advances
  have y := sig.1.advances
  exact ⟨x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1,
    by simp only [Nat.add_zero]; exact Nat.le_trans x.position_le y.position_le,
    by rw [← x.2.2.1]; exact y.2.2.2.2⟩

private theorem reachSelf (c : Cursor) (valid : c.Valid) : c.AdvancesAtLeast c 0 :=
  ⟨valid, rfl, rfl, by simp, valid.1⟩
 
private theorem reachTrans {a b c : Cursor} (ab : a.AdvancesAtLeast b 0)
    (bc : b.AdvancesAtLeast c 0) : a.AdvancesAtLeast c 0 :=
  ⟨ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1,
    by simpa using Nat.le_trans ab.position_le bc.position_le,
    by rw [← ab.2.2.1]; exact bc.2.2.2.2⟩

private theorem stepsValid {α : Type} {R : Cursor → α → Cursor → Prop} {k n : Nat}
    {c d : Cursor} {xs : List α} (min : ElementMinimum k R)
    (s : Steps R n c xs d) (valid : d.Valid) : c.Valid := by
  cases s with
  | nil => exact valid
  | cons wire _ => exact (min wire).1

private theorem reachSteps {α : Type} {R : Cursor → α → Cursor → Prop} {k n : Nat}
    {c d : Cursor} {xs : List α} (min : ElementMinimum k R)
    (s : Steps R n c xs d) (valid : c.Valid) : c.AdvancesAtLeast d 0 := by
  obtain ⟨bytes, limit, order⟩ := steps_preserve_view min s
  exact ⟨valid, bytes, limit, by simpa using order, steps_endpoint_within min s valid⟩

private theorem locateSteps {α : Type} {R : Cursor → α → Cursor → Prop} {k n i : Nat}
    {root c d : Cursor} {xs : List α} {x : α} (min : ElementMinimum k R)
    (pre : root.AdvancesAtLeast c 0) (s : Steps R n c xs d) (idx : xs[i]? = some x) :
    ∃ a b, R a x b ∧ Located root a b := by
  obtain ⟨a, b, wire, bytes, limit, lower, upper⟩ := s.at_index min idx
  have endBound := (reachSteps min s (pre.nextValid pre.1)).2.2.2.2
  exact ⟨a, b, wire, bytes.trans pre.2.1, limit.trans pre.2.2.1,
    Nat.le_trans pre.position_le lower, by rw [← pre.2.2.1]; exact Nat.le_trans upper endBound⟩

private theorem locateCounted {α : Type} {R : Cursor → α → Cursor → Prop} {k i : Nat}
    {root c d : Cursor} {xs : List α} {x : α} (min : ElementMinimum k R)
    (pre : root.AdvancesAtLeast c 0) (s : CountedSpec R c xs d) (idx : xs[i]? = some x) :
    ∃ a b, R a x b ∧ Located root a b := by
  obtain ⟨a, b, wire, bytes, limit, lower, upper⟩ := s.at_index min idx
  have endBound := (s.advances min).2.2.2.2
  exact ⟨a, b, wire, bytes.trans pre.2.1, limit.trans pre.2.2.1,
    Nat.le_trans pre.position_le lower, by rw [← pre.2.2.1]; exact Nat.le_trans upper endBound⟩
 
private theorem weakenReach {a b : Cursor} {k : Nat} (h : a.AdvancesAtLeast b k) :
    a.AdvancesAtLeast b 0 :=
  ⟨h.1, h.2.1, h.2.2.1, by simpa using h.position_le, h.2.2.2.2⟩

private theorem locatedAdvance {root a b : Cursor} {k : Nat}
    (pre : root.AdvancesAtLeast a 0) (wire : a.AdvancesAtLeast b k) : Located root a b :=
  ⟨pre.2.1, pre.2.2.1, pre.position_le,
    by rw [← pre.2.2.1]; exact wire.2.2.2.2⟩

/-- The wrapper's canonical prefix, nonempty metadata, associated data and signature
are adjacent, bounded regions of the original record. -/
theorem RecordSpec.partition {c n : Cursor} {r : Record} (h : RecordSpec c r n) :
    ∃ a b first,
      CompactSize64Spec c r.info.length a ∧ BytesSpec r.info.length a r.info b ∧
      BytesSpec 64 b r.signature n ∧ byteAt c.bytes r.info.start = some first ∧
      (lengthSpan r.info).start = c.position ∧ (lengthSpan r.info).stop = r.info.start ∧
      r.associatedData.start = r.info.start + 1 ∧ r.associatedData.stop = r.info.stop ∧
      r.info.stop = r.signature.start ∧ r.span.start = c.position ∧ r.span.stop = n.position ∧
      r.info.ValidFor c.bytes ∧ r.signature.ValidFor c.bytes ∧
      r.associatedData.ValidFor c.bytes ∧ r.span.ValidFor c.bytes ∧
      (lengthSpan r.info).ValidFor c.bytes ∧
      (lengthSpan r.info).length = compactSizeWidth r.info.length ∧
      r.associatedData.length + 1 = r.info.length ∧ r.signature.length = 64 := by
  obtain ⟨⟨b, ⟨count, a, pre, info⟩, sig⟩, wrapper⟩ := h
  have len := bytesSpec_length info
  subst count
  have infoValid : r.info.ValidFor c.bytes := by
    simpa [pre.consumes.bytes_eq] using bytesSpec_span_valid info
  have sigValid := bytesSpec_span_valid sig
  have prefixEnd := pre.position_eq_width
  have firstBound : r.info.start < c.bytes.size := by
    have := wrapper.1
    have := infoValid.2
    simp only [Span.length] at *
    omega
  let first := c.bytes[r.info.start]
  have firstEq : byteAt c.bytes r.info.start = some first := by
    simp [byteAt, first, getElem?_pos, firstBound]
  have prefixStart : (lengthSpan r.info).start = c.position := by
    simp only [lengthSpan]
    rw [info.2.1, prefixEnd]
    omega
  have sigStart : r.info.stop = r.signature.start := info.2.2.trans sig.2.1.symm
  refine ⟨a, b, first, pre, info, sig, firstEq, prefixStart, rfl, rfl, rfl,
    sigStart, ?_, ?_, infoValid, ?_, ?_, ?_, ?_, ?_, ?_, bytesSpec_length sig⟩
  · exact prefixStart
  · exact sig.2.2
  · simpa [info.1.bytes_eq, pre.consumes.bytes_eq] using sigValid
  · change r.info.start + 1 ≤ r.info.stop ∧ r.info.stop ≤ c.bytes.size
    have positive := wrapper.1
    have ordered := infoValid.1
    simp only [Span.length] at positive
    exact ⟨by omega, infoValid.2⟩
  · simp only [Signature.span, Span.ValidFor, prefixStart, sig.2.2]
    exact ⟨by have := pre.consumes.advances.position_le; have := info.1.advances.position_le; have := sig.1.advances.position_le; omega,
      Nat.le_trans (by rw [← pre.consumes.limit_eq, ← info.1.limit_eq]; exact sig.1.2.2) pre.consumes.1.2⟩
  · change (lengthSpan r.info).start ≤ (lengthSpan r.info).stop ∧
      (lengthSpan r.info).stop ≤ c.bytes.size
    rw [prefixStart]
    change c.position ≤ r.info.start ∧ r.info.start ≤ c.bytes.size
    have order := pre.consumes.advances.position_le
    rw [info.2.1]
    exact ⟨order, Nat.le_trans pre.consumes.2.2 pre.consumes.1.2⟩
  · change r.info.start - (r.info.start - compactSizeWidth r.info.length) =
      compactSizeWidth r.info.length
    rw [info.2.1, prefixEnd]
    omega
  · change (r.info.stop - (r.info.start + 1)) + 1 = r.info.stop - r.info.start
    have positive := wrapper.1
    simp only [Span.length] at positive
    omega

namespace Sapling
open Zcash.Pools.Sapling.WireV5

theorem BodySpec.cardinality {effect auth : Cursor} {v : View} (h : BodySpec effect auth v) :
    v.auth.spendProofs.length = v.effects.spends.length ∧
    v.auth.spendSigs.length = v.effects.spends.length ∧
    v.auth.outputProofs.length = v.effects.outputs.length := by
  obtain ⟨_, _, _, _, _, p, s, o, _⟩ := h.2.2
  exact ⟨p.length_eq, s.length_eq, o.length_eq⟩

private theorem anchorReach {count : Nat} {c n : Cursor} {a : Option Span}
    (valid : c.Valid) (h : AnchorSpec count c a n) : c.AdvancesAtLeast n 0 := by
  unfold AnchorSpec at h
  split at h
  · rw [h.2]
    exact reachSelf c valid
  · obtain ⟨_, _, wire⟩ := h
    exact weakenReach wire.1.advances

/-- Each lookup selects the actual effect, common anchor, and same-ordinal
proof and signature, all in their original bounded sources. -/
theorem BodySpec.spend {effect auth : Cursor} {v : View} {i : Nat} {x : Spend.View}
    (h : BodySpec effect auth v) (idx : v.effects.spends[i]? = some x) :
    ∃ proof sig anchor es en ps pn ss sn an,
      v.auth.spendProofs[i]? = some proof ∧ v.auth.spendSigs[i]? = some sig ∧
      v.auth.anchor = some anchor ∧ Spend.ViewWireSpec es x en ∧ Located effect es en ∧
      BytesSpec 192 ps proof pn ∧ Located auth ps pn ∧
      RecordSpec ss sig sn ∧ Located auth ss sn ∧
      BytesSpec 32 auth anchor an ∧ Located auth auth an := by
  obtain ⟨mid, spends, outputs⟩ := h.1
  obtain ⟨p, q, r, s, anch, proofs, sigs, outs, binding⟩ := h.2.2
  have nonzero : v.effects.spends.length ≠ 0 := by have := indexBound idx; omega
  unfold AnchorSpec at anch
  rw [ite_eq_right nonzero] at anch
  obtain ⟨anchor, anchorEq, anchorWire⟩ := anch
  have ac := weakenReach anchorWire.1.advances
  have pc := reachSteps (fun z => z.1.advances) proofs (ac.nextValid ac.1)
  have lengthP := proofs.length_eq
  have lengthS := sigs.length_eq
  obtain ⟨proof, proofIdx⟩ := indexExists v.auth.spendProofs i (by rw [lengthP]; exact indexBound idx)
  obtain ⟨sig, sigIdx⟩ := indexExists v.auth.spendSigs i (by rw [lengthS]; exact indexBound idx)
  obtain ⟨es, en, ew, el⟩ := locateCounted Spend.elementMinimum
    (reachSelf effect (spends.advances Spend.elementMinimum).1) spends idx
  obtain ⟨ps, pn, pw, pl⟩ := locateSteps (fun z => z.1.advances) ac proofs proofIdx
  obtain ⟨ss, sn, sw, sl⟩ := locateSteps recordMinimum (reachTrans ac pc) sigs sigIdx
  exact ⟨proof, sig, anchor, es, en, ps, pn, ss, sn, p, proofIdx, sigIdx,
    anchorEq, ew, el, pw, pl, sw, sl, anchorWire,
    locatedAdvance (reachSelf auth anchorWire.1.1) anchorWire.1.advances⟩

/-- Output proof indices come from the same checked effect list. -/
theorem BodySpec.output {effect auth : Cursor} {v : View} {i : Nat} {x : Output.View}
    (h : BodySpec effect auth v) (idx : v.effects.outputs[i]? = some x) :
    ∃ proof es en ps pn,
      v.auth.outputProofs[i]? = some proof ∧ Output.ViewWireSpec es x en ∧
      Located effect es en ∧ BytesSpec 192 ps proof pn ∧ Located auth ps pn ∧
      (v.effects.spends.length = 0 → v.auth.anchor = none) := by
  obtain ⟨mid, spends, outputs⟩ := h.1
  obtain ⟨p, q, r, s, anch, proofs, sigs, outs, binding⟩ := h.2.2
  have av : auth.Valid := by
    by_cases zero : v.effects.spends.length = 0
    · have a := anch
      simp [AnchorSpec, zero] at a
      rw [← a.2]
      exact stepsValid (fun z => z.1.advances) proofs
        (stepsValid recordMinimum sigs
          (stepsValid (fun z => z.1.advances) outs (recordMinimum binding).1))
    · have a := anch
      simp [AnchorSpec, zero] at a
      obtain ⟨_, _, wire⟩ := a
      exact wire.1.1
  have ac := anchorReach av anch
  have pc := reachSteps (fun z => z.1.advances) proofs (ac.nextValid av)
  have sc := reachSteps recordMinimum sigs (pc.nextValid pc.1)
  have ep := spends.advances Spend.elementMinimum
  obtain ⟨es, en, ew, el⟩ := locateCounted Output.elementMinimum ep outputs idx
  obtain ⟨proof, proofIdx⟩ := indexExists v.auth.outputProofs i (by rw [outs.length_eq]; exact indexBound idx)
  obtain ⟨ps, pn, pw, pl⟩ := locateSteps (fun z => z.1.advances)
    (reachTrans (reachTrans ac pc) sc) outs proofIdx
  refine ⟨proof, es, en, ps, pn, proofIdx, ew, el, pw, pl, ?_⟩
  intro zero
  have a := anch
  simp [AnchorSpec, zero] at a
  exact a.1

/-- The unique binding record is covered by the original authorization interval. -/
theorem BodySpec.binding {effect auth : Cursor} {v : View} (h : BodySpec effect auth v) :
    ∃ a b, RecordSpec a v.auth.binding b ∧ Located auth a b := by
  obtain ⟨p, q, r, s, anch, proofs, sigs, outs, binding⟩ := h.2.2
  have av : auth.Valid := by
    by_cases zero : v.effects.spends.length = 0
    · have a := anch
      simp [AnchorSpec, zero] at a
      rw [← a.2]
      exact stepsValid (fun z => z.1.advances) proofs
        (stepsValid recordMinimum sigs
          (stepsValid (fun z => z.1.advances) outs (recordMinimum binding).1))
    · have a := anch
      simp [AnchorSpec, zero] at a
      obtain ⟨_, _, wire⟩ := a
      exact wire.1.1
  have ac := anchorReach av anch
  have pc := reachSteps (fun z => z.1.advances) proofs (ac.nextValid av)
  have sc := reachSteps recordMinimum sigs (pc.nextValid pc.1)
  have oc := reachSteps (fun z => z.1.advances) outs (sc.nextValid sc.1)
  exact ⟨s, _, binding, locatedAdvance (reachTrans (reachTrans (reachTrans ac pc) sc) oc)
    (recordMinimum binding)⟩

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5

theorem BodySpec.cardinality {pool : Pool} {effect auth : Cursor} {v : View}
    (h : BodySpec pool effect auth v) :
    v.auth.actionSigs.length = v.effects.actions.length ∧
    v.auth.proof.length = proofSize v.effects.actions.length := by
  obtain ⟨_, _, _, _, _, sigs, _⟩ := h.2.2.1
  exact ⟨sigs.length_eq, h.2.2.2⟩

/-- The aggregate proof covers the complete ordered action inventory; the only
per-action authorization subrecord is the signature at the same ordinal. -/
theorem BodySpec.action {pool : Pool} {effect auth : Cursor} {v : View}
    {i : Nat} {x : Action.View} (h : BodySpec pool effect auth v)
    (idx : v.effects.actions[i]? = some x) :
    ∃ sig es en ss sn afterActions afterAnchor afterProof,
      v.auth.actionSigs[i]? = some sig ∧
      CountedSpec Action.ViewWireSpec effect v.effects.actions afterActions ∧
      Action.ViewWireSpec es x en ∧ Located effect es en ∧
      BytesSpec 32 auth v.auth.anchor afterAnchor ∧ Located auth auth afterAnchor ∧
      VarBytesSpec afterAnchor v.auth.proof afterProof ∧ Located auth afterAnchor afterProof ∧
      v.auth.proof.length = proofSize v.effects.actions.length ∧
      RecordSpec ss sig sn ∧ Located auth ss sn := by
  obtain ⟨afterActions, actions, flags⟩ := h.1
  obtain ⟨p, q, r, anchor, proof, sigs, binding⟩ := h.2.2.1
  have ac := weakenReach anchor.1.advances
  have pc := proof.advances
  obtain ⟨sig, sigIdx⟩ := indexExists v.auth.actionSigs i (by rw [sigs.length_eq]; exact indexBound idx)
  obtain ⟨es, en, ew, el⟩ := locateCounted Action.elementMinimum
    (reachSelf effect (actions.advances Action.elementMinimum).1) actions idx
  obtain ⟨ss, sn, sw, sl⟩ := locateSteps recordMinimum (reachTrans ac pc) sigs sigIdx
  exact ⟨sig, es, en, ss, sn, afterActions, p, q, sigIdx, actions, ew, el,
    anchor, locatedAdvance (reachSelf auth anchor.1.1) anchor.1.advances,
    proof, locatedAdvance ac pc, h.2.2.2, sw, sl⟩

/-- The unique protocol binding record lies in the same authorization source. -/
theorem BodySpec.binding {pool : Pool} {effect auth : Cursor} {v : View}
    (h : BodySpec pool effect auth v) :
    ∃ a b, RecordSpec a v.auth.binding b ∧ Located auth a b := by
  obtain ⟨p, q, r, anchor, proof, sigs, binding⟩ := h.2.2.1
  have ac := weakenReach anchor.1.advances
  have pc := proof.advances
  have sc := reachSteps recordMinimum sigs (pc.nextValid pc.1)
  exact ⟨r, _, binding, locatedAdvance (reachTrans (reachTrans ac pc) sc) (recordMinimum binding)⟩

end Protocol
end Zcash.Transaction.V7.Shielded
