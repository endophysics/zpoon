module

public import Zcash.Experimental.NU8.Acceptance.LocalActionCheck
public import Zcash.Primitives.RedPallas.Proofs
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.RedPallas.PlanCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck
open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization (ActionUse SourceRows)
open Zcash.Primitives.Ironwood (Input Supported)
open Zcash.Validation.Historical.Ironwood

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
