module

public import Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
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
  | commitment opened opening different noBody noCalls =>
    have raw := parse_body (AuthorizationProgress.pq_open_complete opening)
    have refused : PQ.VM.parse r.input.script r.input.commitment = .error .commitment := by
      simp only [PQ.VM.parse, raw, different, ↓reduceIte]
    simp only [PQ.replay, refused, noBody, noCalls]
    rfl
  | evaluation opened opening body association execution =>
    simp only [PQ.replay, AuthorizationProgress.pq_open_complete opening, body, true_and, if_pos association]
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
  simpa [← h.session, PQ.finish, h.supported, failScan]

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
      Except.mapError, throw] <;> rfl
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

/-- Each constructor records precisely the earlier successful checks that
    this transparent consumer actually requires. -/
inductive Refuses (p : Policy.Prepared) (build : PQ.Build) (a : Policy.Answers) (old : OldScript.Transcript) :
    Failure → Prop where
  | v7Script (semantic : V7Script prim p a.legacy tx input why) :
      Refuses p build a old (v7ScriptRule tx input why)
  | pq (preceding : Legacy.finish p.flight.context.profile p.request p.proposal a.legacy = .ok prior)
      (semantic : V7PQ m p build a.pq tx input why) : Refuses p build a old (v7PQRule tx input why)
  | oldScript (preceding : Policy.finish p build a = .ok prior)
      (semantic : OldScriptFailure prim p old tx input why) : Refuses p build a old (oldScriptRule tx input why)

theorem Refuses.checkLocal {p build a old why profile} (h : Refuses p build a old why)
    (readback : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError = .error why := by
  have modern : Legacy.scriptCheck profile a.legacy.records = true := (Bool.and_eq_true_iff.mp readback).1
  cases h with
  | v7Script semantic =>
    simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, Policy.finish, semantic.finish,
      Transparent.policyFailure, Policy.legacyError, Transparent.readbackLegacy, modern, Except.mapError,
      bind, Except.bind, oldScriptRule, v7ScriptRule]
  | pq preceding semantic =>
    simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, Policy.finish, preceding,
      semantic.finish, scopeOf, Transparent.policyFailure, Policy.pqError, Transparent.readbackLegacy, modern,
      Except.mapError, bind, Except.bind, v7PQRule]
  | oldScript preceding semantic =>
    simp [Transparent.checkLocal, Transparent.guardResult, Transparent.check, preceding, semantic.finish,
      Transparent.oldFailure, readback, Except.mapError, bind, Except.bind, oldScriptRule]

end Zcash.Experimental.NU8.Acceptance.LateTransparent
