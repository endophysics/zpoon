module

public import Zcash.Experimental.NU8.Acceptance.LocalActionCheck
public import Zcash.Primitives.RedPallas.Proofs
import Zcash.Encoding.Fields.CompositionProofs
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.RedPallas.PlanCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck
open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization
  (ActionUse ActionDomain SourceAction SourceRows buildRows buildResolvedPlan)
open Zcash.Primitives.Ironwood (Input Supported)
open Zcash.Validation.Historical.Ironwood
open Zcash.Transaction.V7.Shielded

/-- Bad original flags or anchor width, as distinct from failure to
    associate the site or support its selected signature variant. -/
inductive InvalidWireFields : Site → Prop where
  | oldFlags (region : view.region pool = some component) (tailAt : component.tail = some tail)
      (lengths : component.actions.length = tail.actionSigs.length)
      (invalid : ¬ tail.flags.toNat < pool.rawFlagsBound) :
      InvalidWireFields (.old i view previous message pool)
  | v7MissingFlags (protocol : job.bundle = .protocol p)
      (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
        p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
      (missing : p.source.body.effects.flags = none) : InvalidWireFields (.v7 job)
  | v7Flags (protocol : job.bundle = .protocol p)
      (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
        p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
      (flagsAt : p.source.body.effects.flags = some flags)
      (invalid : ¬ Protocol.FlagsShape p.pool flags) : InvalidWireFields (.v7 job)
  | v7AnchorWidth (protocol : job.bundle = .protocol p)
      (variants : (p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
        p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) = true)
      (flagsAt : p.source.body.effects.flags = some flags) (shape : Protocol.FlagsShape p.pool flags)
      (invalid : (p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes).size ≠ 32) :
      InvalidWireFields (.v7 job)

private theorem InvalidWireFields.wire {site : Site} (h : InvalidWireFields site) :
    site.wire = .error .fields := by
  cases h with
  | oldFlags region tail lengths invalid =>
    simp only [Site.wire, oldRegion]
    split
    · rename_i h
      rw [region] at h
      cases h
    · rename_i c atC
      have same := Option.some.inj (atC.symm.trans region)
      subst c
      split
      · rename_i h
        rw [tail] at h
        cases h
      · rename_i t atT
        have same := Option.some.inj (atT.symm.trans tail)
        subst t
        simp [lengths, invalid, Except.map]
  | v7MissingFlags protocol variants missing =>
    simp [Site.wire, protocol, variants, missing, throwThe, throw,
      MonadExcept.throw, MonadExceptOf.throw]
  | v7Flags protocol variants flagsAt invalid =>
    simp [Site.wire, protocol, variants, flagsAt, invalid, bind, Except.bind, throwThe, throw,
      MonadExcept.throw, MonadExceptOf.throw]
  | v7AnchorWidth protocol variants flagsAt shape invalid =>
    simp [Site.wire, protocol, variants, flagsAt, shape, invalid, Hash32.ofWireBytes,
      throwThe, throw, MonadExcept.throw, MonadExceptOf.throw]

/-- A framed V7 protocol body already owns the flag and anchor-width
    obligations. This does not imply a canonical field value or any
    canonical points in the Action rows. -/
theorem InvalidWireFields.notV7Framed {j : Authorization.Shielded.Job} {p : Authorization.Shielded.ActionPlan}
    (bundle : j.bundle = .protocol p)
    (framed : Protocol.BodySpec p.pool p.source.owner.effectCursor p.source.owner.authCursor p.source.body) :
    ¬ InvalidWireFields (.v7 j) := by
  intro bad
  cases bad with
  | v7MissingFlags protocol _ missing =>
    cases Authorization.Shielded.Bundle.protocol.inj (protocol.symm.trans bundle)
    have present := framed.2.1
    simp [Protocol.Present, missing] at present
  | v7Flags protocol _ flags invalid =>
    cases Authorization.Shielded.Bundle.protocol.inj (protocol.symm.trans bundle)
    have present := framed.2.1
    simp only [Protocol.Present, flags] at present
    exact invalid present.2
  | v7AnchorWidth protocol _ _ _ invalid =>
    cases Authorization.Shielded.Bundle.protocol.inj (protocol.symm.trans bundle)
    have auth := framed.2.2.1
    unfold Exact Protocol.AuthSpec at auth
    obtain ⟨_, _, _, anchor, _, _, _⟩ := auth
    exact invalid ((Span.extract_size (bytesSpec_span_valid anchor)).trans (bytesSpec_length anchor))

/-- The legacy shape witness has an admitted flag byte on the same region
    and tail; bytes inside its encoded point fields still need decoding. -/
theorem InvalidWireFields.notOldFramed {i tx prev msg pool} (framed : OldRegion tx pool) :
    ¬ InvalidWireFields (.old i tx prev msg pool) := by
  intro bad
  cases bad with
  | oldFlags region tail _ invalid =>
    cases Option.some.inj (region.symm.trans framed.atRegion)
    cases Option.some.inj (tail.symm.trans framed.atTail)
    exact invalid framed.flagsAt

/-- These defects concern the original encoded fields, not a local service
    reporting an error. An Action defect carries its physical position even
    though the executable's `.fields` result does not distinguish rows. -/
inductive InvalidFields (site : Site) : Prop where
  | wire (bad : InvalidWireFields site) : InvalidFields site
  | anchor (original : site.wire = .ok w) (invalid : ¬ w.anchor.value < pallasQ) : InvalidFields site
  | action {w : Wire} {i : Nat} {a : ActionSite} (original : site.wire = .ok w) (atAction : w.actions[i]? = some a)
      (invalid : ¬ ActionDomain a.effect) : InvalidFields site

private theorem domain_of_row {anchor flags cross a s u}
    (row : SourceAction anchor flags cross a s u) : ActionDomain a :=
  ⟨((decodeBase_eq_some_iff _ _).mp row.nullifier).symm ▸ u.inputs.nullifier.isLt,
    ((decodeBase_eq_some_iff _ _).mp row.cmx).symm ▸ u.inputs.cmx.isLt,
    ⟨_, row.cv⟩, ⟨_, row.rk, row.rkNonidentity⟩, ⟨_, row.ephemeral, row.ephemeralNonidentity⟩⟩

private theorem domain_of_rows {anchor flags cross actions sigs uses}
    (rows : SourceRows anchor flags cross actions sigs uses)
    {i : Nat} {a} (atAction : actions[i]? = some a) : ActionDomain a := by
  have within : i < uses.length := by simpa [rows.lengths.1] using (List.getElem?_eq_some_iff.mp atAction).1
  obtain ⟨_, _, atSource, _, row⟩ := rows.atIndex (List.getElem?_eq_getElem within)
  rw [atAction] at atSource
  cases atSource
  exact domain_of_row row

/-- Original field defects exclude preparation independently of all proof
    and signature verdicts. -/
theorem InvalidFields.notPrepared {site : Site} (bad : InvalidFields site) (p : Prepared site) : False := by
  cases bad with
  | wire bad => cases p.original.symm.trans bad.wire
  | anchor original invalid =>
    rw [Except.ok.inj (original.symm.trans p.original)] at invalid
    exact invalid (((decodeBase_eq_some_iff _ _).mp p.anchorAt).symm ▸ p.anchor.isLt)
  | @action w i a original atAction invalid =>
    rw [Except.ok.inj (original.symm.trans p.original)] at atAction
    exact invalid (domain_of_rows p.rows (i := i)
      (by simpa only [List.getElem?_map, Option.map_some] using congrArg (Option.map ActionSite.effect) atAction))

private theorem prepareModern_badWire {job} (bad : InvalidWireFields (.v7 job)) :
    prepareModern job = .error .fields := by
  unfold prepareModern
  dsimp only
  split
  · rename_i e h
    rw [bad.wire] at h
    cases h
    rfl
  · rename_i w h
    rw [bad.wire] at h
    cases h

private theorem prepareModern_badFields {job w} (original : (Site.v7 job).wire = .ok w)
    (bad : InvalidFields (.v7 job)) : prepareModern job = .error .fields := by
  unfold prepareModern
  dsimp only
  split
  · rename_i e h
    rw [original] at h
    cases h
  · rename_i actual h
    have same := Except.ok.inj (h.symm.trans original)
    subst actual
    split
    · rfl
    · rename_i anchor ha
      cases hr : buildRows Pallas.decoder anchor w.flags (some w.cross)
          (w.actions.map (·.effect)) (w.actions.map (·.signature)) with
      | error error => simp [Except.mapError, bind, Except.bind]
      | ok rows =>
        exact (bad.notPrepared ⟨w, original, anchor, ha, rows.val, rows.property,
          _, rfl, _, rfl⟩).elim

private theorem InvalidFields.prepareOld {i view previous message pool}
    (bad : InvalidFields (.old i view previous message pool)) :
    prepareOld i view previous message pool = .error .fields := by
  cases ran : LocalActionCheck.prepareOld i view previous message pool with
  | ok prepared => exact (bad.notPrepared prepared.prepared).elim
  | error err =>
    unfold LocalActionCheck.prepareOld at ran
    split at ran
    · rename_i e region
      have wire : (Site.old i view previous message pool).wire = .error e := by
        simp [Site.wire, region, Except.map]
      cases bad with
      | wire bad =>
        cases Except.error.inj (bad.wire.symm.trans wire)
        simpa [throwThe, throw, MonadExcept.throw, MonadExceptOf.throw] using ran.symm
      | anchor original _ => cases wire.symm.trans original
      | action original _ _ => cases wire.symm.trans original
    · rename_i r hr
      cases built : buildResolvedPlan Zcash.Primitives.Pallas.group Pallas.decoder
          ⟨pool, .postNu63, view, r.component, r.tail⟩ (fun () => .ok message) with
      | error error => simpa [built, Except.mapError, bind, Except.bind] using ran.symm
      | ok result => simp [built, Except.mapError, bind, Except.bind, pure, Except.pure] at ran

private theorem InvalidFields.checkSite {verify full who site} (bad : InvalidFields site) :
    checkSite full verify who site = .error .fields := by
  cases site with
  | v7 job =>
    have failed : prepareModern job = .error .fields := by
      cases bad with
      | wire malformed => exact prepareModern_badWire malformed
      | anchor original invalid => exact prepareModern_badFields original (.anchor original invalid)
      | action original atAction invalid => exact prepareModern_badFields original (.action original atAction invalid)
    simp [LocalActionCheck.checkSite, checkModern, failed, bind, Except.bind]
  | old i view previous message pool =>
    simp [LocalActionCheck.checkSite, checkOld, bad.prepareOld, bind, Except.bind]

theorem InvalidFields.individual {verify who job site} (bad : InvalidFields site)
    (selected : select job = .ok (some site)) : run verify who job = .error .fields := by
  simp [run, selected, bad.checkSite, bind, Except.bind]

theorem InvalidFields.residual {verify who job site} (bad : InvalidFields site)
    (selected : select job = .ok (some site)) : runResidual verify who job = .error .fields := by
  simp [runResidual, selected, bad.checkSite, bind, Except.bind]

abbrev Signed (a : ActionSite) : Prop :=
  Zcash.Primitives.RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.message.val (a.signature.extract a.raw)

abbrev Wire.Bound (w : Wire) (key : Point) : Prop :=
  Zcash.Primitives.RedPallas.Valid .binding key.representation.toWireBytes
    w.bindingMessage.val (w.binding.extract w.bindingRaw)

/-- The selected input's reader/key must be available. Rejection means that
    the exact proof lacks canonical admission or the selected verifier
    relation, not that a different adapter reported a negative verdict. -/
structure InvalidProof (accepts : Input → Prop) (b : Input) : Prop where
  count : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16
  domain : ∀ i ∈ b.actions, i.CircuitDomain .postNu63
  invalid : ¬ (Supported b ∧ accepts b)

abbrev AcceptedProof (accepts : Input → Prop) (b : Input) : Prop := Supported b ∧ accepts b

/-- Interpret the deployed proof primitive on its selected circuit. The
    formal-verifier opt-in discharges this relation for the real selected
    implementation; worker code need not import proofs of that verifier. -/
structure Decision (check : Checker) (accepts : Input → Prop) : Prop where
  accepted : ∀ b, b.revision = .postNu63 → AcceptedProof accepts b → check b = .accepted
  invalid : ∀ b, b.revision = .postNu63 → InvalidProof accepts b → check b = .invalid

private theorem Prepared.revision {site} (p : Prepared site) : p.input.revision = .postNu63 := by
  rw [p.inputAt]

/-- The first invalid original signing occurrence, with only the preceding
    individual equations imposed. The suffix is unconstrained. -/
inductive Unspent : Nat → List ActionSite → Nat → Prop where
  | here (invalid : ¬ Signed a) : Unspent i (a :: as) i
  | later (valid : Signed a) (rest : Unspent (i + 1) as bad) : Unspent i (a :: as) bad

private abbrev verifyActions := RedPallas.verifySpends (fun a : ActionSite => a.message.val)
  (fun i _ => i) (·.effect.rk) (fun a => a.signature.extract a.raw)

private theorem Unspent.verify {i as bad} (h : Unspent i as bad) :
    verifyActions i as = .error (.spend bad) := by
  induction h with
  | here invalid =>
    have no := (Zcash.Primitives.RedPallas.verify_false_iff _ _ _ _).mpr invalid
    simp [verifyActions, RedPallas.verifySpends, no]
  | later valid _ ih =>
    have yes := (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr valid
    simpa [verifyActions, RedPallas.verifySpends, yes] using ih

private theorem verifyActions_ok {i as} (h : ∀ a ∈ as, Signed a) : verifyActions i as = .ok () := by
  induction as generalizing i with
  | nil => rfl
  | cons a rest ih =>
    have yes := (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr (h a (by simp))
    simpa [verifyActions, RedPallas.verifySpends, yes] using
      ih (i := i + 1) (fun x mem => h x (List.mem_cons_of_mem _ mem))

private theorem oldSpends_eq {anchor flags cross es ss uses raw message}
    (rows : SourceRows anchor flags cross es ss uses) (i : Nat) :
    RedPallas.verifySpends (fun _ => message.val) (fun n _ => n) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract raw) i uses =
      verifyActions i (es.zipWith (fun a s => ActionSite.mk a s raw message) ss) := by
  induction es generalizing ss uses i with
  | nil => cases ss <;> cases uses <;> first | rfl | simp [SourceRows] at rows
  | cons a as ih =>
    cases ss with
    | nil => cases uses <;> simp [SourceRows] at rows
    | cons s ss =>
      cases uses with
      | nil => simp [SourceRows] at rows
      | cons u us =>
        obtain ⟨row, tail⟩ := rows
        have more := ih tail (i + 1)
        have key : u.inputs.rk.representation = a.rk := row.rk
        simp [verifyActions, RedPallas.verifySpends, List.zipWith, key, row.signatureAt, ← more]

/-- Full legacy checks SpendAuth before Binding; V7 and the residual route
    check Binding before (or without) individual SpendAuth. The selected
    message and proof revision are part of the one prepared occurrence. -/
inductive Refuses (accepts : Input → Prop) (full : Bool) {site : Site} (p : Prepared site) : Error → Prop where
  | proof (invalid : InvalidProof accepts p.input) : Refuses accepts full p .invalidProof
  | spend (fullAt : full = true) (proof : AcceptedProof accepts p.input)
      (preceding : match site with | .old .. => True | .v7 _ => p.wire.Bound p.bindingPoint)
      (invalid : Unspent 0 p.wire.actions i) : Refuses accepts full p (.spend i)
  | binding (proof : AcceptedProof accepts p.input)
      (preceding : match site with
        | .old .. => full = true → ∀ a ∈ p.wire.actions, Signed a
        | .v7 _ => True)
      (invalid : ¬ p.wire.Bound p.bindingPoint) : Refuses accepts full p .binding

private theorem binding_bad {w : Wire} {point : Point} (h : ¬ w.Bound point) :
    RedPallas.verifyBinding point.representation w.bindingMessage.val
      (w.binding.extract w.bindingRaw) = .error .binding := by
  simp [RedPallas.verifyBinding, (Zcash.Primitives.RedPallas.verify_false_iff _ _ _ _).mpr h]

private theorem binding_good {w : Wire} {point : Point} (h : w.Bound point) :
    RedPallas.verifyBinding point.representation w.bindingMessage.val
      (w.binding.extract w.bindingRaw) = .ok () := by
  simp [RedPallas.verifyBinding, (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr h]

private theorem refusesModern {verify accepts full who job p why} (opened : prepareModern job = .ok p)
    (decision : Decision verify accepts) (h : Refuses accepts full p why) :
    checkModern full verify who job = .error why := by
  cases h with
  | proof invalid =>
    have denied := decision.invalid p.input p.revision invalid
    simp only [checkModern, opened, bind, Except.bind]
    split <;> first | rfl | simp_all
  | spend fullAt proof preceding invalid =>
    have proved := decision.accepted p.input p.revision proof
    have bound := binding_good preceding
    have denied := invalid.verify
    subst full
    simp only [checkModern, opened, bind, Except.bind]
    split <;> try simp_all only [reduceCtorEq]
    next accepted =>
      split
      · rename_i failure actual
        cases actual.symm.trans bound
      · split
        · split <;> simp_all [verifyActions, signatureError, throwThe, throw] <;> rfl
        · rename_i impossible
          exact (impossible (by trivial)).elim
  | binding proof _ invalid =>
    have proved := decision.accepted p.input p.revision proof
    have denied := binding_bad invalid
    simp only [checkModern, opened, bind, Except.bind]
    split <;> try simp_all only [reduceCtorEq]
    next accepted =>
      split <;> simp_all [signatureError, throwThe, throw] <;> rfl

set_option maxHeartbeats 600000 in
private theorem refusesOld {verify accepts full who i tx previous message pool p why}
    (opened : prepareOld i tx previous message pool = .ok p)
    (decision : Decision verify accepts) (h : Refuses accepts full p.prepared why) :
    checkOld full verify who i tx previous message pool = .error why := by
  have spends : RedPallas.verifySpends (fun _ => p.plan.message.val) (fun n _ => n)
      (·.inputs.rk.representation) (fun a : ActionUse => a.signature.extract p.source.transaction.bytes) 0 p.plan.actions =
      verifyActions 0 p.prepared.wire.actions := by
    rw [p.wireAt]
    exact oldSpends_eq p.rows 0
  have bound : RedPallas.verifyBinding p.plan.bindingKey.representation p.plan.message.val p.source.bindingSignature =
      RedPallas.verifyBinding p.prepared.bindingPoint.representation p.prepared.wire.bindingMessage.val
        (p.prepared.wire.binding.extract p.prepared.wire.bindingRaw) := by
    rw [p.wireAt, p.bindingAt]
    rfl
  cases h with
  | proof invalid =>
    have denied := decision.invalid p.prepared.input p.prepared.revision invalid
    have failed : LocalAuthorization.checkResolved verify
        (if full then .full else .bindingOnly) p.source p.plan p.prepared.input p.inputAt = .error .invalid := by
      unfold LocalAuthorization.checkResolved
      split <;> first | rfl | simp_all
    simp [checkOld, opened, failed, resolvedError, bind, Except.bind, Except.mapError]
  | @spend j fullAt proof _ invalid =>
    have proved := decision.accepted p.prepared.input p.prepared.revision proof
    subst full
    have sig : RedPallas.verifyResolvedPlan p.source p.plan = .error (.spend j) := by
      simp [RedPallas.verifyResolvedPlan, spends, invalid.verify, bind, Except.bind]
    have failed : LocalAuthorization.checkResolved verify .full p.source p.plan p.prepared.input p.inputAt =
        .error (.signature (.spend j)) := by
      unfold LocalAuthorization.checkResolved
      split <;> try simp_all only [reduceCtorEq]
      next accepted =>
        split <;> simp_all
    simp [checkOld, opened, failed, resolvedError, signatureError, bind, Except.bind, Except.mapError]
  | binding proof preceding invalid =>
    have proved := decision.accepted p.prepared.input p.prepared.revision proof
    cases full with
    | false =>
      have sig : RedPallas.verifyBinding p.plan.bindingKey.representation p.plan.message.val p.source.bindingSignature =
          .error .binding := bound.trans (binding_bad invalid)
      have failed : LocalAuthorization.checkResolved verify .bindingOnly p.source p.plan p.prepared.input p.inputAt =
          .error (.signature .binding) := by
        unfold LocalAuthorization.checkResolved
        split
        · rename_i actual
          cases actual.symm.trans proved
        · rename_i actual
          cases actual.symm.trans proved
        · split
          · rename_i f eq
            have same := Except.error.inj (eq.symm.trans sig)
            subst f
            rfl
          · rename_i eq
            cases eq.symm.trans sig
      simp [checkOld, opened, failed, resolvedError, signatureError, bind, Except.bind, Except.mapError]
    | true =>
      have sig : RedPallas.verifyResolvedPlan p.source p.plan = .error .binding := by
        simp [RedPallas.verifyResolvedPlan, spends, verifyActions_ok (preceding rfl), bound, binding_bad invalid,
          bind, Except.bind]
      have failed : LocalAuthorization.checkResolved verify .full p.source p.plan p.prepared.input p.inputAt =
          .error (.signature .binding) := by
        unfold LocalAuthorization.checkResolved
        split <;> try simp_all only [reduceCtorEq]
        next accepted => split <;> simp_all
      simp [checkOld, opened, failed, resolvedError, signatureError, bind, Except.bind, Except.mapError]

private theorem Refuses.checkSite {verify accepts full who site p why} (opened : prepare site = .ok p)
    (decision : Decision verify accepts) (h : Refuses accepts full p why) : checkSite full verify who site = .error why := by
  cases site with
  | v7 job => exact refusesModern opened decision h
  | old i tx prev msg pool =>
    cases result : prepareOld i tx prev msg pool with
    | error e => simp [prepare, result, Except.map] at opened
    | ok old =>
      have same : old.prepared = p := by simpa [prepare, result, Except.map] using opened
      subst p
      exact refusesOld result decision h

theorem Refuses.individual {verify accepts who job site p why} (selected : select job = .ok (some site))
    (opened : prepare site = .ok p) (decision : Decision verify accepts) (h : Refuses accepts true p why) :
    run verify who job = .error why := by
  simp [run, selected, h.checkSite opened decision, bind, Except.bind]

theorem Refuses.residual {verify accepts who job site p why} (selected : select job = .ok (some site))
    (opened : prepare site = .ok p) (decision : Decision verify accepts) (h : Refuses accepts false p why) :
    runResidual verify who job = .error why := by
  simp [runResidual, selected, h.checkSite opened decision, bind, Except.bind]

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck
