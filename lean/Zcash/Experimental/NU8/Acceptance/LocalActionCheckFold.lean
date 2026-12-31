module

public import Zcash.Experimental.NU8.Acceptance.LocalActionCheckSource
-- Reuse the Job.KeyFold and Job.EphemeralMeaning equations shared with the workers.
public import Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck

open Zcash.Types Zcash.Pools.Orchard.Statement
open MixedShielded (Job ActionFold ActionCommitments ActionEphemerals)
open Zcash.Validation.Historical.ActionAuthorization (SourceRows ActionUse)

private theorem rowContext {anchor flags cross es ss us} (h : SourceRows anchor flags cross es ss us) :
    ActionCommitments (es.map (·.cv)) (us.map (·.inputs.cv)) ∧
      ActionEphemerals (es.map (·.ephemeralKey)) := by
  induction es generalizing ss us with
  | nil => cases ss <;> cases us <;> simp_all [SourceRows, ActionCommitments, ActionEphemerals]
  | cons e es ih =>
    cases ss with
    | nil => simp [SourceRows] at h
    | cons s ss =>
      cases us with
      | nil => simp [SourceRows] at h
      | cons u us =>
        obtain ⟨source, rest⟩ := h
        obtain ⟨cvs, epks⟩ := ih rest
        exact ⟨⟨source.cv, cvs⟩, ⟨⟨u.ephemeral, source.ephemeral, source.ephemeralNonidentity⟩, epks⟩⟩

private theorem preparedContext {site} (p : Prepared site) :
    ActionFold Zcash.Primitives.Pallas.group (p.wire.actions.map (·.effect.cv)) p.wire.balance
      p.bindingPoint.representation ∧ ActionEphemerals (p.wire.actions.map (·.effect.ephemeralKey)) := by
  obtain ⟨cvs, epks⟩ := rowContext p.rows
  refine ⟨⟨p.uses.map (·.inputs.cv), ?_, congrArg Point.representation p.bindingAt.symm⟩, ?_⟩
  · simpa only [List.map_map, Function.comp_def] using cvs
  · simpa only [List.map_map, Function.comp_def] using epks

private theorem oldEffects {tx pool msg} {region : Zcash.Pools.Orchard.WireV5.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View} (len : region.actions.length = tail.actionSigs.length) :
    (oldWire tx pool msg region tail).actions.map (·.effect) = region.actions := by
  apply List.ext_getElem?
  intro i
  simp only [oldWire, List.getElem?_map, List.getElem?_zipWith]
  cases hit : region.actions[i]? with
  | none => rfl
  | some _ =>
    have within := (List.getElem?_eq_some_iff.mp hit).1
    have h : i < tail.actionSigs.length := len ▸ within
    simp [List.getElem?_eq_getElem h]

private theorem preparedOld {i tx prev msg pool} (p : Prepared (.old i tx prev msg pool)) :
    ∃ region tail, tx.region pool = some region ∧ region.tail = some tail ∧
      ActionFold Zcash.Primitives.Pallas.group (region.actions.map (·.cv)) tail.balance
        p.bindingPoint.representation ∧ ActionEphemerals (region.actions.map (·.ephemeralKey)) := by
  obtain ⟨region, tail, reg, tl, len, _, wire⟩ := p.old
  have effects := oldEffects (tx := tx) (pool := pool) (msg := msg) len
  have cvs := congrArg (List.map (·.cv)) effects
  have epks := congrArg (List.map (·.ephemeralKey)) effects
  simp only [List.map_map, Function.comp_def] at cvs epks
  have ctx := preparedContext p
  rw [wire, cvs, epks] at ctx
  exact ⟨region, tail, reg, tl, ctx⟩

private theorem preparedModern {j b} (p : Prepared (.v7 j)) (bundle : j.bundle = .protocol b) :
    ActionFold Zcash.Primitives.Pallas.group (b.actions.map (·.effect.cv)) b.source.owner.balance
      p.bindingPoint.representation ∧ ActionEphemerals (b.actions.map (·.effect.ephemeralKey)) := by
  obtain ⟨_, _, _, _, _, wire⟩ := p.modern bundle
  simpa only [wire, modernWire, List.map_map, Function.comp_def] using preparedContext p

private theorem preparedJob {j site} (p : Prepared site) (h : select j = .ok (some site)) :
    j.KeyFold Zcash.Primitives.Pallas.group p.bindingPoint.representation ∧ j.EphemeralMeaning := by
  cases j with
  | old r pool =>
    cases pool with
    | sapling => exact ⟨trivial, trivial⟩
    | orchard =>
      simp only [select, Except.ok.injEq, Option.some.injEq] at h
      subst site
      obtain ⟨region, tail, reg, tl, fold, epks⟩ := preparedOld p
      exact ⟨by simpa [Job.KeyFold, reg, tl] using fold,
        by simpa [Job.EphemeralMeaning, reg, tl] using epks⟩
    | ironwood =>
      simp only [select, Except.ok.injEq, Option.some.injEq] at h
      subst site
      obtain ⟨region, tail, reg, tl, fold, epks⟩ := preparedOld p
      exact ⟨by simpa [Job.KeyFold, reg, tl] using fold,
        by simpa [Job.EphemeralMeaning, reg, tl] using epks⟩
  | modern j =>
    cases b : j.bundle with
    | sapling => simp [select, b] at h
    | protocol b' =>
      simp only [select, b, Except.ok.injEq, Option.some.injEq] at h
      subst site
      simpa only [Job.KeyFold, Job.EphemeralMeaning, b] using preparedModern p b

/-- The selected key is the concrete fold of the selected job's original commitments. -/
theorem Residual.keyFold {a : Residual} {j : Job} (h : a.associated j = true) :
    j.KeyFold Zcash.Primitives.Pallas.group a.bindingKey :=
  (preparedJob a.prepared (Residual.selected h)).1

/-- Ephemeral-key admission follows from the same ordered local decoding. -/
theorem Residual.ephemerals {a : Residual} {j : Job} (h : a.associated j = true) : j.EphemeralMeaning :=
  (preparedJob a.prepared (Residual.selected h)).2

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck
