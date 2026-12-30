module

public import Zcash.Experimental.NU8.Acceptance.LocalActionCheck
public import Zcash.Primitives.RedPallas.Proofs
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical.ActionAuthorization (TxView SourceRows SourceAction ActionUse)
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded

/-- The selected old region is read from the exact V5/V6 source. In this
    adapter both signature roles use the prepared common message. -/
theorem Prepared.old {i tx prev msg pool} (p : Prepared (.old i tx prev msg pool)) :
    ∃ region tail, tx.region pool = some region ∧ region.tail = some tail ∧
      region.actions.length = tail.actionSigs.length ∧ tail.flags.toNat < pool.rawFlagsBound ∧
      p.wire = oldWire tx pool msg region tail := by
  have h := p.original
  simp only [Site.wire] at h
  split at h
  · rename_i region atRegion
    split at h
    · rename_i tail atTail
      split at h
      · contradiction
      · rename_i len
        split at h
        · contradiction
        · rename_i flags
          exact ⟨region, tail, atRegion, atTail, not_ne_iff.mp len,
            Nat.lt_of_not_ge flags, (Except.ok.inj h).symm⟩
    · contradiction
  · contradiction

/-- Framing and flags come from the original split Action owner. -/
theorem Prepared.modern {j b} (p : Prepared (.v7 j)) (bundle : j.bundle = .protocol b) :
    ∃ flags anchor, b.source.body.effects.flags = some flags ∧ Protocol.FlagsShape b.pool flags ∧
      anchor.toWireBytes = b.source.body.auth.anchor.extract b.source.owner.authCursor.bytes ∧
      p.wire = modernWire b flags anchor := by
  have h := p.original
  simp only [Site.wire, bundle] at h
  split at h
  · contradiction
  · split at h
    · rename_i flags flagsAt
      split at h
      · contradiction
      · rename_i shape
        split at h
        · rename_i anchor anchorAt
          exact ⟨flags, anchor, flagsAt, Classical.not_not.mp shape,
            Hash32.toWireBytes_ofWireBytes anchorAt, (Except.ok.inj h).symm⟩
        · contradiction
    · contradiction

/-- Each physical Action ordinal selects the corresponding typed row and
    original signature span; the sequence cannot truncate at either end. -/
theorem Prepared.useAt {site} (p : Prepared site) {i : Nat} {s : ActionSite}
    (hit : p.wire.actions[i]? = some s) :
    ∃ u, p.uses[i]? = some u ∧ p.input.actions[i]? = some u.inputs ∧
      SourceAction p.anchor p.wire.flags (some p.wire.cross) s.effect s.signature u := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  have len := p.rows.lengths.1
  simp only [List.length_map] at len
  obtain ⟨u, atUse⟩ : ∃ u, p.uses[i]? = some u :=
    ⟨_, List.getElem?_eq_getElem (len.symm ▸ within)⟩
  obtain ⟨effect, signature, atEffect, atSig, source⟩ := p.rows.atIndex atUse
  simp [List.getElem?_map, hit] at atEffect atSig
  cases atEffect
  cases atSig
  exact ⟨_, atUse, by simp [p.inputAt,List.getElem?_map,atUse], source⟩

theorem Prepared.modernActionAt {j b} (p : Prepared (.v7 j)) (bundle : j.bundle = .protocol b)
    {i : Nat} {a : Action} (hit : b.actions[i]? = some a) :
    ∃ flags input, b.source.body.effects.flags = some flags ∧
      p.input.actions[i]? = some input ∧ Ironwood.RowSource b flags a input ∧
      (∃ point, Point.Decodes a.effect.ephemeralKey point ∧ point ≠ .identity) ∧
      input.instanceValues.length = 10 := by
  obtain ⟨flags, anchor, flagsAt, _, raw, wire⟩ := p.modern bundle
  have anchorEq : encodeBase p.anchor = anchor := by
    apply BitVec.eq_of_toNat_eq
    rw [show (encodeBase p.anchor).toNat = p.anchor.val from encodeBase_value _]
    symm
    exact (decodeBase_eq_some_iff anchor p.anchor).mp (by simpa [wire, modernWire] using p.anchorAt)
  obtain ⟨u, _, atInput, row⟩ := p.useAt (i := i) (s :=
    ⟨a.effect, a.auth.site.record.signature, a.auth.site.owner.authCursor.bytes, a.auth.message⟩)
    (by simp [wire,modernWire,List.getElem?_map,hit])
  have cross := row.crossAddress
  rw [wire] at cross
  refine ⟨flags, u.inputs, flagsAt, atInput,
    ⟨?_, row.cv, row.nullifier, row.rk, row.rkNonidentity, row.cmx, ?_, ?_, cross⟩,
    ⟨u.ephemeral, row.ephemeral, row.ephemeralNonidentity⟩,
    PublicInputs.instanceValues_length (revision := .postNu63) (by simp [PublicInputs.CircuitDomain, cross])⟩
  · rw [row.anchor, anchorEq, raw]
  · simpa [wire, modernWire, Protocol.enableSpends, Nat.testBit_eq_decide_div_mod_eq,
      Zcash.Validation.Historical.V6Projection.Body.enableSpends] using row.spend
  · simpa [wire, modernWire, Protocol.enableOutputs, Nat.testBit_eq_decide_div_mod_eq,
      Zcash.Validation.Historical.V6Projection.Body.enableOutputs] using row.output

private theorem modernSpends (b : ActionPlan) (f : UInt8) (k : Hash32) :
    (modernWire b f k).spendCalls = b.actions.zipIdx.map (fun (a, i) =>
      ⟨.actionSignature i, .signature a.effect.rk a.auth.message a.auth.signature⟩) := by
  apply List.ext_getElem?
  intro i
  simp only [Wire.spendCalls, ActionSite.spendCall, modernWire, List.getElem?_map, List.getElem?_zipIdx,
    Nat.zero_add, Option.map_map, Function.comp_def, SignedSite.signature]

/-- Aligns the locally verified residual and the independent SpendAuth
    stream with the original V7 owner's calls. -/
theorem Residual.modernArguments (a : Residual) {j b} (source : a.site = .v7 j)
    (bundle : j.bundle = .protocol b) :
    a.input.proof = Ironwood.proofBytes b ∧
    a.spendCalls = b.actions.zipIdx.map (fun (x, i) =>
      ⟨.actionSignature i, .signature x.effect.rk x.auth.message x.auth.signature⟩) ∧
    a.bindingCall = ⟨.binding, .signature a.bindingKey b.binding.message b.binding.signature⟩ := by
  let p : Prepared (.v7 j) := source ▸ a.prepared
  have same : p.wire = a.prepared.wire := by
    cases a with
    | mk owner site checked checker proof binding =>
      cases source
      rfl
  obtain ⟨flags, anchor, _, _, _, hw⟩ := p.modern bundle
  have wire := same.symm.trans hw
  have proofAt : a.input.proof = a.prepared.wire.proof.extract a.prepared.wire.raw :=
    congrArg (·.proof) a.prepared.inputAt
  exact ⟨by rw [proofAt, wire]; rfl,
    by simp only [Residual.spendCalls, wire, modernSpends],
    by rw [Residual.bindingCall, wire]; rfl⟩

/-- Retains the exact call order and signatures used by the V7 owner,
    including sites not eligible for batching. -/
theorem Residual.modernCalls (a : Residual) {j b} (source : a.site = .v7 j)
    (bundle : j.bundle = .protocol b) :
    a.calls = b.callsWith (Ironwood.encodedRows a.input.actions) a.bindingKey := by
  obtain ⟨proofAt, spends, binding⟩ := a.modernArguments source bundle
  simp only [Residual.calls, Residual.proofCall, proofAt, spends, binding]
  rfl

/-- The old action adapter, unlike the V7 adapter, uses the single message
    resolved from the historical transaction context for both roles. -/
theorem Residual.oldArguments (a : Residual) {i tx prev msg pool}
    (source : a.site = .old i tx prev msg pool) :
    ∃ region tail, tx.region pool = some region ∧ region.tail = some tail ∧
      a.input.proof = tail.proof.extract tx.bytes ∧
      a.spendCalls = ((region.actions.zip tail.actionSigs).zipIdx.map (fun ((x, sig), j) =>
        ⟨.actionSignature j, .signature x.rk msg (sig.extract tx.bytes)⟩)) ∧
      a.bindingCall = ⟨.binding, .signature a.bindingKey msg (tail.bindingSig.extract tx.bytes)⟩ := by
  let p : Prepared (.old i tx prev msg pool) := source ▸ a.prepared
  have same : p.wire = a.prepared.wire := by
    cases a with
    | mk owner site checked checker proof binding => cases source; rfl
  obtain ⟨region, tail, reg, tl, _, _, wire⟩ := p.old
  have w := same.symm.trans wire
  have proofAt : a.input.proof = a.prepared.wire.proof.extract a.prepared.wire.raw :=
    congrArg (·.proof) a.prepared.inputAt
  refine ⟨region, tail, reg, tl, by rw [proofAt, w]; rfl, ?_, by rw [Residual.bindingCall, w]; rfl⟩
  apply List.ext_getElem?
  intro n
  simp only [Residual.spendCalls, w, oldWire, Wire.spendCalls, ActionSite.spendCall, List.getElem?_map,
    List.getElem?_zipIdx, Nat.zero_add, Option.map_map, List.zip, List.getElem?_zipWith,
    Function.comp_def]
  cases x : region.actions[n]? <;> cases s : tail.actionSigs[n]? <;> rfl

theorem Evidence.modernSpendAt (a : Evidence) {j b} (source : a.residual.site = .v7 j)
    (bundle : j.bundle = .protocol b) {i x} (selected : b.actions[i]? = some x) :
    ValidSpend ⟨.actionSignature i, .signature x.effect.rk x.auth.message x.auth.signature⟩ := by
  apply a.spends
  rw [(a.residual.modernArguments source bundle).2.1]
  exact List.mem_map.mpr ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr selected, rfl⟩

theorem ValidSpend.semantic {i key message bytes}
    (h : ValidSpend ⟨.actionSignature i, .signature key message bytes⟩) :
    Zcash.Primitives.RedPallas.Valid .spendAuth key.toWireBytes message.val bytes :=
  (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mp h

theorem ValidBinding.semantic {key message bytes}
    (h : ValidBinding ⟨.binding, .signature key message bytes⟩) :
    Zcash.Primitives.RedPallas.Valid .binding key.toWireBytes message.val bytes :=
  (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mp h

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck
