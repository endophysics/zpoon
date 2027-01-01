module

public import Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
public import Zcash.Experimental.NU8.Acceptance.LatePQOpening
public import Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateTransparent
open Zcash.Experimental.NU8.Authorization Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical

abbrev scopeOf (p : Policy.Prepared) := Legacy.binding p.flight.context.profile p.request

/-- The receipts here are just primitive events. A negative signature alone
    is not a negative program result. In particular multisig can continue
    after a false trial. -/
structure V7Script (prim : VM.Primitives) (p : Policy.Prepared) (t : Legacy.Transcript)
    (tx input : Nat) (why : VM.Failure) : Prop where
  scope : t.scope = scopeOf p
  reaches : ∃ before failed remaining,
    t.records = before ++ [failed] ∧
    Legacy.jobs p.proposal = before.map Legacy.Record.input ++ failed.input :: remaining ∧
    (∀ row ∈ before, Legacy.Execution row (.ok ())) ∧
    failed.input.occurrence = tx ∧ failed.input.context.inputIndex = input ∧
    Legacy.Execution failed (.error why)
  meanings : ∀ row ∈ t.records, ∀ e ∈ row.events, VM.Meaning prim e

theorem V7Script.finish {prim p t tx input why} (h : V7Script prim p t tx input why) :
    Legacy.finish p.flight.context.profile p.request p.proposal t = .error (.script tx input why) := by
  have failed := (Legacy.scan_script _ _ _ _ _).mpr h.reaches
  simp [Legacy.finish, h.scope, scopeOf, failed]

/-- Successful SHA and verification events use the binding's selected build
    and the prepared input digest, under the explicit primitive meaning. -/
inductive PQFailure (s : PQ.Session) (r : PQ.Record) : PQ.VM.Failure → Prop where
  | opening (invalid : PQOpeningFailure r.input.script why)
      (noBody : r.body = none) (noCalls : r.calls = []) : PQFailure s r why
  | commitment (opened : PQ.VM.Input)
      (opening : AuthorizationProgress.PQOpening r.input.script (PQ.VM.bodyCommitment opened.body.data) opened)
      (different : PQ.VM.bodyCommitment opened.body.data ≠ r.input.commitment)
      (noBody : r.body = none) (noCalls : r.calls = []) : PQFailure s r .commitment
  | evaluation (opened : PQ.VM.Input)
      (opening : AuthorizationProgress.PQOpening r.input.script r.input.commitment opened)
      (body : r.body = some opened.body.data)
      (association : ∀ c ∈ r.calls, c.header = PQ.header s r.input opened.body.data)
      (execution : PQ.VM.Runs (PQ.program r.input opened) r.events (.error why)) : PQFailure s r why

private theorem parse_body {script commitment opened} (h : PQ.VM.parse script commitment = .ok opened) :
    PQ.VM.parseUnchecked script = .ok opened := by
  cases raw : PQ.VM.parseUnchecked script with
  | error e =>
    have failed : PQ.VM.parse script commitment = .error e := by simp only [PQ.VM.parse, raw]
    cases failed.symm.trans h
  | ok x =>
    by_cases same : PQ.VM.bodyCommitment x.body.data = commitment
    · have good : PQ.VM.parse script commitment = .ok x := by simp only [PQ.VM.parse, raw, same, ↓reduceIte]
      exact good.symm.trans h
    · have failed : PQ.VM.parse script commitment = .error .commitment := by
        simp only [PQ.VM.parse, raw, same, ↓reduceIte]
      cases failed.symm.trans h

theorem PQFailure.replay {s r why} (h : PQFailure s r why) : PQ.replay s r = some (.error why) := by
  cases h with
  | opening invalid noBody noCalls =>
    simp [PQ.replay, invalid.parse r.input.commitment, noBody, noCalls]
  | commitment opened opening different noBody noCalls =>
    have raw := parse_body (AuthorizationProgress.pq_open_complete opening)
    have refused : PQ.VM.parse r.input.script r.input.commitment = .error .commitment := by
      simp only [PQ.VM.parse, raw, different, ↓reduceIte]
    simp only [PQ.replay, refused, noBody, noCalls]
    rfl
  | evaluation opened opening body association execution =>
    simp only [PQ.replay, AuthorizationProgress.pq_open_complete opening, body, true_and, ite_eq_left association]
    exact (PQ.VM.replay_iff ..).mpr execution

structure V7PQ (meaning : Transparent.Meaning) (p : Policy.Prepared) (build : PQ.Build)
    (t : PQ.Transcript) (tx input : Nat) (why : PQ.VM.Failure) : Prop where
  supported : PQ.supported p.proposal = true
  session : t.session = ⟨scopeOf p, build⟩
  reaches : ∃ before failed remaining,
    t.records = before ++ [failed] ∧
    PQ.jobs p.proposal = before.map PQ.Record.input ++ failed.input :: remaining ∧
    (∀ r ∈ before, AuthorizationProgress.PQRecordSource t.session r) ∧
    failed.input.occurrence = tx ∧ failed.input.index = input ∧ PQFailure t.session failed why
  meanings : ∀ row ∈ t.records, ∀ c ∈ row.calls, Transparent.CallMeaning meaning build row c

theorem V7PQ.finish {m p build t tx input why} (h : V7PQ m p build t tx input why) :
    PQ.finish ⟨scopeOf p,build⟩ p.proposal t = .error (.script tx input why) := by
  obtain ⟨before,failed,rest,rows,order,passed,atTx,atInput,bad⟩ := h.reaches
  have failScan := (PQ.scan_refusal t.session (PQ.jobs p.proposal) t.records tx input why).mpr
    ⟨before,failed,rest,rows,order,fun r mem => (passed r mem).execution_complete,atTx,atInput,bad.replay⟩
  simp [← h.session, PQ.finish, h.supported, failScan]

/-- An older transaction retains its resolved previous output vector and
    one independently computed signing demand for every reached trial. -/
inductive OldStops (prim : VM.Primitives) : List OldScript.Job → List OldScript.Record →
    Nat → Nat → VM.Failure → Prop where
  | here : OldScript.FailedSource Model.hash prim job row why →
      OldStops prim (job :: jobs) [row] job.occurrence job.input why
  | later : OldScript.InputSource Model.hash prim job row → OldStops prim jobs rows tx i why →
      OldStops prim (job :: jobs) (row :: rows) tx i why

private theorem OldStops.scan {prim js rs tx input why} (h : OldStops prim js rs tx input why)
    (wire : ∀ j ∈ js, j.tx.Wire) : OldScript.scan Model.hash js rs = .error (.script tx input why) := by
  induction h with
  | @here j r why rest leaf =>
    obtain ⟨occurrence, idx, path, _, messages⟩ := leaf
    have signing := j.signing_complete (wire j (by simp)) messages
    have run := (ScriptExecution.replay_exact j.signing j.input j.wire j.coin _ _).mpr
      (by simpa only [OldScript.Job.signing_bytes] using path)
    simp [OldScript.scan, occurrence, idx, OldScript.program, run, signing, bind, Except.bind,
      Except.mapError]
    rfl
  | @later j r js rs tx i why passed later ih =>
    obtain ⟨occurrence, idx, path, _, messages⟩ := passed
    have signing := j.signing_complete (wire j (by simp)) messages
    have run := (ScriptExecution.replay_exact j.signing j.input j.wire j.coin _ _).mpr
      (by simpa only [OldScript.Job.signing_bytes] using path)
    have down := ih (fun job mem => wire job (List.mem_cons_of_mem _ mem))
    simp [OldScript.scan, occurrence, idx, OldScript.program, run, signing, bind, Except.bind, Except.mapError, down]

structure OldScriptFailure (prim : VM.Primitives) (p : Policy.Prepared) (t : OldScript.Transcript)
    (tx input : Nat) (why : VM.Failure) : Prop where
  scope : t.scope = scopeOf p
  reaches : ∃ jobs, OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
    OldStops prim jobs t.records tx input why

theorem OldScriptFailure.finish {prim p t tx input why} (h : OldScriptFailure prim p t tx input why) :
    OldScript.finish Model.hash p t = .error (.script tx input why) := by
  obtain ⟨jobs, planned, semantic⟩ := h.reaches
  have built := AuthorizationProgress.rows_complete planned
  simp [OldScript.finish, h.scope, scopeOf, OldScript.plan, built, semantic.scan planned.wire,
    bind, Except.bind]

abbrev v7ScriptRule (tx input : Nat) (why : VM.Failure) : Failure :=
  transparentError (.consensusPolicy (Policy.legacyError (.script tx input why)))

abbrev v7PQRule (tx input : Nat) (why : PQ.VM.Failure) : Failure :=
  transparentError (.consensusPolicy (Policy.pqError (.script tx input why)))

abbrev oldScriptRule (tx input : Nat) (why : VM.Failure) : Failure :=
  transparentError (.consensusScript tx input why)

abbrev sigopsRule : Failure := transparentError (.consensusPolicy (.resource .sigops))

/-- The selected legacy primitives authorize all original V7 jobs, including
    their signing demands. This prefix precedes PQ as well as late charging. -/
structure LegacyPassed (prim : VM.Primitives) (p : Policy.Prepared) (t : Legacy.Transcript) : Prop where
  scope : t.scope = scopeOf p
  order : t.records.map Legacy.Record.input = Legacy.jobs p.proposal
  execution : ∀ r ∈ t.records, Legacy.Execution r (.ok ())
  meanings : Legacy.Truthful prim t.records

theorem LegacyPassed.finish {prim p t} (h : LegacyPassed prim p t) :
    Legacy.finish p.flight.context.profile p.request p.proposal t = .ok ⟨p.proposal, t.records⟩ := by
  have ran := (Legacy.scan_success _ _).mpr ⟨h.order, h.execution⟩
  simp [Legacy.finish, h.scope, scopeOf, ran]

/-- Successful modern replay, with both classes of primitive events bound to
    the meaning and build selected for this attempt. Older Script is checked
    only after charging and is not part of this prefix. -/
structure ModernPassed (m : Transparent.Meaning) (p : Policy.Prepared) (build : PQ.Build)
    (a : Policy.Answers) : Prop where
  inputs : AuthorizationProgress.ModernInputs p build a
  legacy : Legacy.Truthful m.script a.legacy.records
  pq : ∀ r ∈ a.pq.records, ∀ c ∈ r.calls, Transparent.CallMeaning m build r c

theorem ModernPassed.legacyPassed {m p build a} (h : ModernPassed m p build a) :
    LegacyPassed m.script p a.legacy :=
  ⟨h.inputs.legacyScope, h.inputs.legacyOrder, h.inputs.legacyRun, h.legacy⟩

theorem ModernPassed.supported {m p build a} (h : ModernPassed m p build a) :
    PQ.supported p.proposal = true := by
  simp only [PQ.supported, h.inputs.pqRowsLength, decide_true, Bool.true_and, List.all_eq_true]
  intro pair member
  exact AuthorizationProgress.pq_row_complete (h.inputs.pqRowsSupported pair member)

theorem ModernPassed.pqFinish {m p build a} (h : ModernPassed m p build a) :
    PQ.finish ⟨scopeOf p, build⟩ p.proposal a.pq = .ok ⟨p.proposal, a.pq.records⟩ := by
  have ran := (PQ.scan_success a.pq.session _ _).mpr
    ⟨h.inputs.pqOrder, fun r member => (h.inputs.pqRun r member).execution_complete⟩
  simp [scopeOf, ← h.inputs.pqScope, PQ.finish, h.supported, ran]

/-- Binding and ordering at the charge gate. There is deliberately no bound
    on the total here: the same inputs can witness either side of the limit. -/
structure ChargeInputs (p : Policy.Prepared) (a : Policy.Answers) : Prop where
  rowCount : p.flight.transactions.length = p.proposal.rows.length
  rowSource : ∀ item ∈ ((p.flight.transactions.zip p.proposal.rows).zipIdx),
    AuthorizationProgress.ResourceRow p.flight.context.source item.2 item.1.1 item.1.2
  valid : p.flight.context.source.Valid
  disjoint : PQ.Within p.flight.context.source.position p.flight.context.source.limit
    (a.pq.records.map PQ.Record.resource)
  original : ∀ r ∈ a.pq.records,
    r.input.script = r.input.span.extract p.flight.context.source.bytes

theorem ChargeInputs.rowsAgree {p a} (h : ChargeInputs p a) :
    Policy.rowsAgree p.flight.context.source p.flight.transactions p.proposal.rows = true := by
  simp only [Policy.rowsAgree, h.rowCount, decide_true, Bool.true_and, List.all_eq_true]
  intro item member
  exact AuthorizationProgress.resource_row_complete (h.rowSource item member)

theorem ChargeInputs.finish {m p build a} (h : ChargeInputs p a)
    (passed : ModernPassed m p build a) (limit : (AuthorizationProgress.charges p a).total ≤ 20000) :
    Policy.finish p build a =
      .ok ⟨p.flight.context, p.block.fingerprint, p.block.headerId, AuthorizationProgress.charges p a⟩ := by
  have intervals := AuthorizationProgress.intervals_complete h.disjoint h.original
  have cost := Policy.charge_complete h.rowsAgree passed.supported passed.inputs.pqOrder h.valid intervals limit
  simp [Policy.finish, passed.legacyPassed.finish, passed.pqFinish, cost,
    AuthorizationProgress.charges, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- An over-limit candidate can reach this rule only with an associated,
    successfully replayed authorization prefix. The inequality includes
    original legacy scripts, resolved P2SH redeems and opened PQ bodies. -/
structure SigopsFailure (m : Transparent.Meaning) (p : Policy.Prepared) (build : PQ.Build)
    (a : Policy.Answers) : Prop where
  passed : ModernPassed m p build a
  inputs : ChargeInputs p a
  exceeds : 20000 < (AuthorizationProgress.charges p a).total

/-- On a successfully prepared candidate the excess cannot come from legacy
    static counting alone; at least one of the late contributions is nonzero. -/
theorem SigopsFailure.lateContribution {sha q m p build a} (h : SigopsFailure m p build a)
    (prepared : Policy.PreparedFrom sha q p) :
    0 < (AuthorizationProgress.charges p a).p2sh ∨ 0 < (AuthorizationProgress.charges p a).pq := by
  have cheap := prepared.flight.cheap
  rw [prepared.flight.legacy, Policy.Context.maxSigops] at cheap
  have over := h.exceeds
  simp only [AuthorizationProgress.charges, Policy.Charges.total] at over ⊢
  omega

theorem SigopsFailure.charge {m p build a} (h : SigopsFailure m p build a) :
    Policy.charge p.flight.context.source p.flight.transactions p.proposal a.pq.records =
      .error .sigops := by
  have intervals := AuthorizationProgress.intervals_complete h.inputs.disjoint h.inputs.original
  have over : ¬ Policy.staticLegacy p.flight.transactions + (p.proposal.rows.map Policy.p2shRow).sum +
      (a.pq.records.map fun r => r.resource.sigops).sum ≤ 20000 := Nat.not_le_of_lt h.exceeds
  simp [Policy.charge, h.inputs.rowsAgree, h.passed.supported, h.passed.inputs.pqOrder,
    h.inputs.valid, intervals, Policy.Charges.total, over]
  rfl

theorem SigopsFailure.finish {m p build a} (h : SigopsFailure m p build a) :
    Policy.finish p build a = .error (.resource .sigops) := by
  simp [Policy.finish, h.passed.legacyPassed.finish, h.passed.pqFinish, h.charge,
    bind, Except.bind, Except.mapError]

/-- Each constructor records precisely the earlier successful checks that
    this transparent consumer actually requires, under the selected authority. -/
inductive Refuses (m : Transparent.Meaning) (p : Policy.Prepared) (build : PQ.Build)
    (a : Policy.Answers) (old : OldScript.Transcript) : Failure → Prop where
  | v7Script (semantic : V7Script m.script p a.legacy tx input why) :
      Refuses m p build a old (v7ScriptRule tx input why)
  | pq (preceding : LegacyPassed m.script p a.legacy)
      (semantic : V7PQ m p build a.pq tx input why) :
      Refuses m p build a old (v7PQRule tx input why)
  | sigops (semantic : SigopsFailure m p build a) : Refuses m p build a old sigopsRule
  | oldScript (preceding : Policy.finish p build a = .ok prior)
      (semantic : OldScriptFailure m.script p old tx input why) :
      Refuses m p build a old (oldScriptRule tx input why)

/-- The selected guard consults only reached legacy Script events on PQ
    parse/evaluation and sigop exits, not the older Script transcript. -/
theorem V7PQ.checkLocal {m p build a old tx input why profile}
    (h : V7PQ m p build a.pq tx input why) (preceding : LegacyPassed m.script p a.legacy)
    (readback : Legacy.scriptCheck profile a.legacy.records = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError =
      .error (v7PQRule tx input why) := by
  simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, Policy.finish, preceding.finish,
    h.finish, Transparent.policyFailure, Policy.pqError, Transparent.readbackLegacy, readback,
    Except.mapError, bind, Except.bind, v7PQRule]

theorem SigopsFailure.checkLocal {m p build a old profile} (h : SigopsFailure m p build a)
    (readback : Legacy.scriptCheck profile a.legacy.records = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError = .error sigopsRule := by
  simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, h.finish,
    Transparent.policyFailure, Transparent.readbackLegacy, readback, Except.mapError, bind, Except.bind, sigopsRule]

theorem Refuses.checkLocal {m p build a old why profile} (h : Refuses m p build a old why)
    (readback : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError = .error why := by
  have modern : Legacy.scriptCheck profile a.legacy.records = true := (Bool.and_eq_true_iff.mp readback).1
  cases h with
  | v7Script semantic =>
    simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, Policy.finish, semantic.finish,
      Transparent.policyFailure, Policy.legacyError, Transparent.readbackLegacy, modern, Except.mapError,
      bind, Except.bind, v7ScriptRule]
  | pq preceding semantic => exact semantic.checkLocal preceding modern
  | sigops semantic => exact semantic.checkLocal modern
  | oldScript preceding semantic =>
    simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, preceding, semantic.finish,
      Transparent.oldFailure, readback, Except.mapError, bind, Except.bind, oldScriptRule]

end Zcash.Experimental.NU8.Acceptance.LateTransparent
