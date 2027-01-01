module

public import Zcash.Experimental.NU8.Acceptance.LocalActionCheckFold
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import all Zcash.Validation.Historical.ActionAuthorizationExec
import Zcash.Validation.Historical.Pallas.Realization
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8 Acceptance LocalActionCheck Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Validation.Historical ActionAuthorization

/-- The locally supported signature encoding is the original zero variant
at both the bundle and signing sites. No decoding or validity is asserted. -/
structure VariantZero (p : ActionPlan) : Prop where
  typeId : p.source.owner.key.typeId = p.pool.typeId
  bundle : p.source.owner.key.variant = 0
  spend : ∀ a ∈ p.actions, a.auth.site.record.info.extract a.auth.site.owner.authCursor.bytes = ByteArray.mk #[0]
  binding : p.binding.site.record.info.extract p.binding.site.owner.authCursor.bytes = ByteArray.mk #[0]

def JobEncoding : MixedShielded.Job → Prop
  | .old _ .sapling => False
  | .old _ .orchard | .old _ .ironwood => True
  | .modern j => match j.bundle with
    | .sapling _ => False
    | .protocol b => VariantZero b

theorem JobEncoding.nonSapling {j} (h : JobEncoding j) : j.pool ≠ .sapling := by
  cases j with
  | old r pool => cases pool <;> simp_all [JobEncoding, MixedShielded.Job.pool]
  | modern j =>
    cases hit : j.bundle with
    | sapling => simp [JobEncoding, hit] at h
    | protocol b => cases pool : b.pool <;> simp [MixedShielded.Job.pool, hit, pool]

private theorem VariantZero.guard {p} (h : VariantZero p) :
    (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
      p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true := by
  have spends : p.actions.all (fun a => variant0 a.auth) = true :=
    List.all_eq_true.mpr (fun a mem => by simp [variant0, h.spend a mem])
  rw [spends]
  simp [h.typeId, h.bundle, variant0, h.binding]

/-- An unsupported signature variant refuses at the real wire boundary,
even if the proof and signature payloads happen to be valid byte strings. -/
theorem modern_variant_refused {j b} (atBundle : j.bundle = .protocol b)
    (variant : b.source.owner.key.variant ≠ 0) :
    LocalActionCheck.prepare (.v7 j) = .error .variant := by
  have wire : (Site.v7 j).wire = .error .variant := by
    simp [Site.wire, atBundle, variant, bind, Except.bind, throwThe, throw,
      MonadExcept.throw, MonadExceptOf.throw]
  change prepareModern j = .error .variant
  unfold prepareModern
  dsimp only
  split
  · rename_i e h
    rw [wire] at h
    cases h
    rfl
  · rename_i w h
    rw [wire] at h
    cases h

/-- An original unsupported bundle variant is not rescued by the checker:
the actual selected authorization gate rejects it before proof evaluation. -/
theorem modern_variant_run_refused {j : Authorization.Shielded.Job} {b : ActionPlan}
    (atBundle : j.bundle = .protocol b) (variant : b.source.owner.key.variant ≠ 0)
    (checker : Checker) (owner : LocalActionCheck.Owner) :
    LocalActionCheck.run checker owner (.modern j) = .error .variant := by
  have bad := modern_variant_refused atBundle variant
  change prepareModern j = .error .variant at bad
  simp [LocalActionCheck.run, LocalActionCheck.select, atBundle, checkSite, checkModern, bad, bind, Except.bind]

/-- Identical historical transaction and authorization spans do not allow
reusing a retained result after changing the resolved signing message. -/
theorem old_changed_message_unassociated {a : Residual} {r : MixedShielded.OldRow} {message}
    (original : a.site = .old r.ordinal r.view r.previousOutputs message .orchard)
    (changed : message ≠ r.message) :
    a.associated (.old r .orchard) = false := by
  apply Bool.eq_false_iff.mpr
  intro associated
  have selected := (Residual.selected associated).symm
  simp only [LocalActionCheck.select, original, Except.ok.injEq, Option.some.injEq,
    Site.old.injEq, true_and, and_true] at selected
  exact changed selected

/-- Source fields and canonical point representations suffice for both
format adapters; no prior result of either adapter is assumed. -/
theorem prepareModern_of_source {j b flags anchor} (atBundle : j.bundle = .protocol b)
    (encoding : VariantZero b) (atFlags : b.source.body.effects.flags = some flags)
    (shape : Protocol.FlagsShape b.pool flags)
    (rawAnchor : (encodeBase anchor).toWireBytes =
      b.source.body.auth.anchor.extract b.source.owner.authCursor.bytes)
    (domain : ∀ a ∈ b.actions, ActionDomain a.effect) :
    ∃ p : Prepared (.v7 j), LocalActionCheck.prepare (.v7 j) = .ok p ∧
      p.wire = modernWire b flags (encodeBase anchor) := by
  have atAnchor : Hash32.ofWireBytes
      (b.source.body.auth.anchor.extract b.source.owner.authCursor.bytes) = some (encodeBase anchor) := by
    rw [← rawAnchor]
    exact Hash32.ofWireBytes_toWireBytes _
  let w := modernWire b flags (encodeBase anchor)
  have wire : (Site.v7 j).wire = .ok w := by
    simp [Site.wire, atBundle, encoding.guard, atFlags, shape, atAnchor, w, pure, Except.pure]
  have anchorAt : decodeBase w.anchor = some anchor := decodeBase_encodeBase anchor
  have lengths : (w.actions.map (·.effect)).length = (w.actions.map (·.signature)).length := by simp
  have rowDomain : ∀ a ∈ w.actions.map (·.effect), ActionDomain a := by
    intro a mem
    simp only [w, modernWire, List.map_map, Function.comp_def] at mem
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp mem
    exact domain x hit
  obtain ⟨rows, built⟩ := buildRows_complete Pallas.faithful anchor w.flags (some w.cross) lengths rowDomain
  let p : Prepared (.v7 j) := ⟨w, wire, anchor, anchorAt, rows.val, rows.property,
    ⟨.postNu63, rows.val.map (·.inputs), w.proof.extract w.raw⟩, rfl,
    Zcash.Primitives.Pallas.group.bindingKey (rows.val.map (·.inputs.cv)) w.balance, rfl⟩
  refine ⟨p, ?_, rfl⟩
  change prepareModern j = .ok p
  unfold prepareModern
  dsimp only
  split
  · rename_i e h
    rw [wire] at h
    cases h
  · rename_i actual h
    have same := Except.ok.inj (h.symm.trans wire)
    subst actual
    split
    · rename_i h
      rw [anchorAt] at h
      cases h
    · rename_i x h
      have same := Option.some.inj (h.symm.trans anchorAt)
      subst x
      simp [built, Except.mapError, p]

/-- The historical adapter uses the mixed source's resolved common digest,
not a digest copied from an executable authorization return. -/
theorem prepareOld_of_source {i tx prev msg pool component tail}
    (region : tx.region pool = some component) (atTail : component.tail = some tail)
    (len : component.actions.length = tail.actionSigs.length) (flags : tail.flags.toNat < pool.rawFlagsBound)
    (anchor : tail.anchor.value < pallasQ) (domain : ∀ a ∈ component.actions, ActionDomain a) :
    ∃ p : Prepared (.old i tx prev msg pool),
      LocalActionCheck.prepare (.old i tx prev msg pool) = .ok p ∧
      p.wire = oldWire tx pool msg component tail := by
  let r : OldRegion tx pool := ⟨component,tail,region,atTail,len,flags⟩
  have framed : oldRegion tx pool = .ok r := by
    unfold oldRegion
    split
    · rename_i h
      rw [region] at h
      cases h
    · rename_i c atC
      have same := Option.some.inj (atC.symm.trans region)
      subst c
      split
      · rename_i h
        rw [atTail] at h
        cases h
      · rename_i t atT
        have same := Option.some.inj (atT.symm.trans atTail)
        subst t
        simp [len, flags, r]
  obtain ⟨a, read⟩ := readField_complete .anchor anchor
  obtain ⟨rows, built⟩ := buildRows_complete Pallas.faithful a.val tail.flags
    (pool.crossAddress .postNu63 tail.flags) len domain
  let source : BundleSource := ⟨pool, .postNu63, tx, component, tail⟩
  have plan : ∃ checked, buildResolvedPlan Zcash.Primitives.Pallas.group Pallas.decoder source
      (fun () => .ok msg) = .ok checked := by
    simp [buildResolvedPlan, source, read, built, bind, Except.bind]
  obtain ⟨plan, builtPlan⟩ := plan
  change buildResolvedPlan Zcash.Primitives.Pallas.group Pallas.decoder
    ⟨pool, .postNu63, tx, r.component, r.tail⟩ (fun () => .ok msg) = .ok plan at builtPlan
  cases out : prepareOld i tx prev msg pool with
  | error e =>
    unfold prepareOld at out
    split at out
    · rename_i e h
      rw [framed] at h
      cases h
    · rename_i actual h
      have same := Except.ok.inj (h.symm.trans framed)
      subst actual
      simp [builtPlan, Except.mapError, bind, Except.bind, pure, Except.pure] at out
  | ok p =>
    obtain ⟨c, t, atC, atT, _, _, atWire⟩ := p.prepared.old
    rw [region] at atC
    cases atC
    rw [atTail] at atT
    cases atT
    exact ⟨p.prepared, by simp [LocalActionCheck.prepare, out, Except.map], atWire⟩

end Zcash.Runtime.NU8SourceAction
