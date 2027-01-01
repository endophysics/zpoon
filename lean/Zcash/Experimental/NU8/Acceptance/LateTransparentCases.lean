module

import Zcash.Experimental.NU8.Acceptance.LateTransparent
import all Zcash.Pools.Transparent.Script.VM.Values
import all Init.Data.Range.Basic

namespace Zcash.Experimental.NU8.Acceptance.LateTransparentCases
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open LateTransparent

private def body (op : UInt8) : ByteArray := ByteArray.mk #[op]
private def script (op : UInt8) : ByteArray := ByteArray.mk #[1, op]
private def pushed : Instruction := ⟨1, 0, 2, 1, 2⟩
private def opened (op : UInt8) : PQ.VM.Input := ⟨[], ⟨pushed, body op⟩⟩

private theorem framing (op : UInt8) : InstructionSpec (script op) 0 pushed :=
  ⟨(by decide : 0 < 2), (by decide : 1 ≤ 2), (by decide : 2 ≤ 2), rfl⟩

private theorem opening {original commitment op} (bytes : original = script op)
    (minimal : PQ.VM.minimalPush 1 (body op) = true)
    (committed : PQ.VM.bodyCommitment (body op) = commitment) :
    AuthorizationProgress.PQOpening original commitment (opened op) := by
  subst original
  refine ⟨[pushed], .next (framing op) (.exhausted rfl), (by decide : 2 ≤ 174080), by decide, rfl,
    ?_, ?_, by simp [opened], (by decide : 1 ≤ 10000), committed⟩
  · simp [pushed]
  · intro j member
    have eq : j = pushed := by simpa using member
    subst j
    exact minimal

private def malformed : ByteArray := ByteArray.mk #[0, 76, 1, 81]

-- The first push is valid. The final body is carried by a fully framed but
-- non-minimal PUSHDATA1, not by a truncated wire payload.
private theorem nonminimal : PQOpeningFailure malformed .minimal := by
  let first : Instruction := ⟨0, 0, 1, 1, 1⟩
  let bad : Instruction := ⟨76, 1, 4, 3, 4⟩
  refine .nonminimal (before := [first]) (bad := bad) (after := []) (by decide) (by decide)
    (.next ?_ (.next ?_ (.exhausted rfl))) ?_ (Or.inl (by decide)) (by decide)
  · exact ⟨by decide, by decide, by decide, rfl⟩
  · exact ⟨by decide, by decide, by decide, rfl⟩
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    exact ⟨Or.inl (by decide), by decide⟩

private def twoRows (p : Policy.Prepared) (build : PQ.Build) (legacy : Legacy.Transcript)
    (good bad : PQ.Job) (badBody : Option ByteArray) : Policy.Answers :=
  ⟨legacy, ⟨⟨scopeOf p, build⟩, [⟨good, some (body 81), []⟩, ⟨bad, badBody, []⟩]⟩⟩

private theorem afterTrue {m : Transparent.Meaning} {p build legacy good bad badBody remaining why}
    (preceding : LegacyPassed m.script p legacy) (supported : PQ.supported p.proposal = true)
    (jobs : PQ.jobs p.proposal = good :: bad :: remaining)
    (goodBytes : good.script = script 81) (goodCommitment : PQ.VM.bodyCommitment (body 81) = good.commitment)
    (stop : PQFailure ⟨scopeOf p, build⟩ ⟨bad, badBody, []⟩ why) :
    Refuses m p build (twoRows p build legacy good bad badBody) old
      (v7PQRule bad.occurrence bad.index why) := by
  have success : AuthorizationProgress.PQRecordSource ⟨scopeOf p, build⟩ ⟨good, some (body 81), []⟩ :=
    ⟨opened 81, 0, opening goodBytes (by decide) goodCommitment, rfl, by simp,
      by with_unfolding_all exact .done⟩
  refine .pq preceding ⟨supported, rfl, ?_, by simp [twoRows]⟩
  refine ⟨[⟨good, some (body 81), []⟩], ⟨bad, badBody, []⟩, remaining, rfl, jobs, ?_, rfl, rfl, stop⟩
  intro r member
  simp only [List.mem_singleton] at member
  subst r
  exact success

-- A second original job with a non-minimal opening is rejected after the
-- committed OP_1 job runs successfully. No PQ provider call supplies either verdict.
example {m : Transparent.Meaning} {p build legacy good bad rest old profile}
    (preceding : LegacyPassed m.script p legacy) (supported : PQ.supported p.proposal = true)
    (jobs : PQ.jobs p.proposal = good :: bad :: rest)
    (goodBytes : good.script = script 81) (goodCommitment : PQ.VM.bodyCommitment (body 81) = good.commitment)
    (badBytes : bad.script = malformed)
    (checked : Transparent.scriptCheck profile (twoRows p build legacy good bad none) old = true) :
    (Transparent.checkLocal profile p build (twoRows p build legacy good bad none) old).mapError transparentError =
      .error (.rejected (.policy (.authorization (.pqScript bad.occurrence bad.index .minimal)))) :=
  (afterTrue preceding supported jobs goodBytes goodCommitment
    (.opening (by rw [badBytes]; exact nonminimal) rfl rfl)).checkLocal checked

-- The exact same prefix stops at push count for a zero-byte opening instead.
example {m : Transparent.Meaning} {p build legacy good bad rest old profile}
    (preceding : LegacyPassed m.script p legacy) (supported : PQ.supported p.proposal = true)
    (jobs : PQ.jobs p.proposal = good :: bad :: rest)
    (goodBytes : good.script = script 81) (goodCommitment : PQ.VM.bodyCommitment (body 81) = good.commitment)
    (empty : bad.script.size = 0)
    (checked : Transparent.scriptCheck profile (twoRows p build legacy good bad none) old = true) :
    (Transparent.checkLocal profile p build (twoRows p build legacy good bad none) old).mapError transparentError =
      .error (.rejected (.policy (.authorization (.pqScript bad.occurrence bad.index .pushCount)))) :=
  (afterTrue preceding supported jobs goodBytes goodCommitment (.opening (.empty empty) rfl rfl)).checkLocal checked

-- A well-formed opening can stop at the resolved commitment without a call.
example {m : Transparent.Meaning} {p build legacy good bad rest old profile}
    (preceding : LegacyPassed m.script p legacy) (supported : PQ.supported p.proposal = true)
    (jobs : PQ.jobs p.proposal = good :: bad :: rest)
    (goodBytes : good.script = script 81) (goodCommitment : PQ.VM.bodyCommitment (body 81) = good.commitment)
    (badBytes : bad.script = script 81) (wrongCommitment : PQ.VM.bodyCommitment (body 81) ≠ bad.commitment)
    (checked : Transparent.scriptCheck profile (twoRows p build legacy good bad none) old = true) :
    (Transparent.checkLocal profile p build (twoRows p build legacy good bad none) old).mapError transparentError =
      .error (.rejected (.policy (.authorization (.pqScript bad.occurrence bad.index .commitment)))) :=
  (afterTrue preceding supported jobs goodBytes goodCommitment
    (.commitment (opened 81) (opening badBytes (by decide) rfl) wrongCommitment rfl rfl)).checkLocal checked

-- A committed OP_0 body reaches evaluation rather than an opening error.
example {m : Transparent.Meaning} {p build legacy good bad rest old profile}
    (preceding : LegacyPassed m.script p legacy) (supported : PQ.supported p.proposal = true)
    (jobs : PQ.jobs p.proposal = good :: bad :: rest)
    (goodBytes : good.script = script 81) (goodCommitment : PQ.VM.bodyCommitment (body 81) = good.commitment)
    (badBytes : bad.script = script 0) (badCommitment : PQ.VM.bodyCommitment (body 0) = bad.commitment)
    (checked : Transparent.scriptCheck profile (twoRows p build legacy good bad (some (body 0))) old = true) :
    (Transparent.checkLocal profile p build (twoRows p build legacy good bad (some (body 0))) old).mapError
      transparentError =
      .error (.rejected (.policy (.authorization (.pqScript bad.occurrence bad.index .falseTop)))) :=
  (afterTrue preceding supported jobs goodBytes goodCommitment
    (.evaluation (opened 0) (opening badBytes (by decide) badCommitment) rfl (by simp)
      (by with_unfolding_all exact .done))).checkLocal checked

-- At the limit the same associated replay is credited; adding one P2SH or
-- PQ sigop to 20,000 static legacy sigops is a selected consensus refusal.
example {m p build a} (passed : ModernPassed m p build a) (inputs : ChargeInputs p a)
    (onBoundary : (AuthorizationProgress.charges p a).total = 20000) :
    Policy.finish p build a =
      .ok ⟨p.flight.context, p.block.fingerprint, p.block.headerId, AuthorizationProgress.charges p a⟩ :=
  inputs.finish passed (Nat.le_of_eq onBoundary)

example {m p build a old profile} (passed : ModernPassed m p build a) (inputs : ChargeInputs p a)
    (legacy : Policy.staticLegacy p.flight.transactions = 20000)
    (p2sh : (p.proposal.rows.map Policy.p2shRow).sum = 1)
    (pq : (a.pq.records.map fun r => r.resource.sigops).sum = 0)
    (checked : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError =
      .error (.rejected (.policy (.resource .sigops))) := by
  have stops : SigopsFailure m p build a := ⟨passed, inputs, by
    simp [AuthorizationProgress.charges, Policy.Charges.total, legacy, p2sh, pq]⟩
  exact (Refuses.sigops stops).checkLocal checked

example {m p build a old profile} (passed : ModernPassed m p build a) (inputs : ChargeInputs p a)
    (legacy : Policy.staticLegacy p.flight.transactions = 20000)
    (p2sh : (p.proposal.rows.map Policy.p2shRow).sum = 0)
    (pq : (a.pq.records.map fun r => r.resource.sigops).sum = 1)
    (checked : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError =
      .error (.rejected (.policy (.resource .sigops))) := by
  have stops : SigopsFailure m p build a := ⟨passed, inputs, by
    simp [AuthorizationProgress.charges, Policy.Charges.total, legacy, p2sh, pq]⟩
  exact (Refuses.sigops stops).checkLocal checked

-- The fixture's CHECKSIG is inside an inactive branch. It contributes no
-- static unlock sigops and one accurately counted redeemed sigop.
example :
    let unlock := ByteArray.mk #[5, 0, 99, 172, 104, 81]
    let lock := ByteArray.mk #[169, 20, 44, 147, 73, 107, 25, 175, 158, 225, 56, 195, 138,
      26, 195, 98, 168, 222, 74, 145, 227, 86, 135]
    count .legacy unlock = 0 ∧ ((Zcash.Pools.Transparent.Script.p2sh unlock lock).map Redeem.count).getD 0 = 1 :=
  by decide

-- The inactive PQ opcode is likewise statically charged, capped by the
-- original payload span rather than the number of verify receipts (zero).
example :
    let p : PQ.Resource := ⟨1, 0, ⟨10, 7822⟩, PQ.VM.checks (ByteArray.mk #[0, 99, 186, 104, 81]), 0⟩
    let q := {p with span := ⟨10, 7821⟩}
    p.sigops = 1 ∧ q.sigops = 0 := by decide

-- V7 Script has a different rule but likewise replays the original ordered
-- attempts: a successfully authorized input is not the final failed input.
example {m : Transparent.Meaning} {p build} {a : Policy.Answers} {old profile first bad remaining}
    (scope : a.legacy.scope = scopeOf p) (rows : a.legacy.records = [first, bad])
    (jobs : Legacy.jobs p.proposal = first.input :: bad.input :: remaining)
    (passed : Legacy.Execution first (.ok ())) (stopped : Legacy.Execution bad (.error .falseTop))
    (meanings : Legacy.Truthful m.script a.legacy.records)
    (checked : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError =
      .error (v7ScriptRule bad.input.occurrence bad.input.context.inputIndex .falseTop) := by
  refine (Refuses.v7Script ⟨scope, ?_, meanings⟩).checkLocal checked
  refine ⟨[first], bad, remaining, rows, jobs, ?_, rfl, rfl, stopped⟩
  simpa using passed

-- Older transactions use their own ordered signing demands and both local
-- readbacks. Rejection at the second input leaves the remaining jobs untouched.
example {m : Transparent.Meaning} {p build a} {old : OldScript.Transcript}
    {profile prior first failed records jobs bad why}
    (policy : Policy.finish p build a = .ok prior) (scope : old.scope = scopeOf p)
    (rows : old.records = records :: [bad])
    (plan : OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows (first :: failed :: jobs))
    (passed : OldScript.InputSource Model.hash m.script first records)
    (stopped : OldScript.FailedSource Model.hash m.script failed bad why)
    (checked : Transparent.scriptCheck profile a old = true) :
    (Transparent.checkLocal profile p build a old).mapError transparentError =
      .error (oldScriptRule failed.occurrence failed.input why) := by
  apply (Refuses.oldScript (m := m) policy ?_).checkLocal checked
  refine ⟨scope, first :: failed :: jobs, plan, ?_⟩
  rw [rows]
  exact .later passed (.here stopped)

end Zcash.Experimental.NU8.Acceptance.LateTransparentCases
