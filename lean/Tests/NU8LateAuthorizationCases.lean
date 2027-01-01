module

import all Zcash.Experimental.NU8.Acceptance.LateSapling
import all Zcash.Experimental.NU8.Acceptance.LateTransparent
import all Zcash.Pools.Transparent.Script.VM.Values
import Zcash.Pools.Transparent.Script.Proofs
import Zcash.Primitives.RedJubjub.Protocol
meta import Zcash.Experimental.NU8.Authorization.PQ.VM
meta import Zcash.Types

namespace Tests.NU8LateAuthorizationCases

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script Zcash.Primitives Zcash.Validation.Historical
open Zcash.Types

private def bytes (xs : Array UInt8) : ByteArray := ⟨xs⟩

set_option maxRecDepth 4096 in
private theorem zeroProofEncoding :
    Groth16.decodeProof ⟨Array.replicate 192 0⟩ = .error .invalidG1 := rfl

-- Keep the output proof at its wire width. The spends and first output
-- independently satisfy their own equations; the second output's first
-- compressed point lacks the compression flag.
example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w}
    {good bad rest u v vs} (decoded : w.decode = .ok x)
    (spends : SaplingAuthorization.Rows (LocalSaplingCheck.SpendValid keys w.raw) w.spends x.spends)
    (wire : w.outputs = good :: bad :: rest) (inputs : x.outputs = u :: v :: vs)
    (prior : LocalSaplingCheck.OutputValid keys w.raw good u)
    (field : bad.proof.extract w.raw = ⟨Array.replicate 192 0⟩) :
    LocalSaplingCheck.check keys w = .error (.proof true 1 (.proof .invalidG1)) := by
  refine (LocalSaplingCheck.Refuses.outputs x decoded spends ?_).check
  rw [wire, inputs]
  exact .later prior (.here (.proof (.encoding .invalidG1 (field.symm ▸ zeroProofEncoding))))

-- The first SpendAuth and both spend proofs pass. The second signature
-- occupies all 64 bytes but its scalar is not reduced modulo the subgroup.
example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w}
    {good bad rest u v vs} (decoded : w.decode = .ok x)
    (wire : w.spends = good :: bad :: rest) (inputs : x.spends = u :: v :: vs)
    (prior : LocalSaplingCheck.SpendValid keys w.raw good u)
    (proof : Groth16.SaplingProofEquation (keys.get .spend) v.val (bad.proof.extract w.raw))
    (field : bad.signature.extract w.raw = ⟨Array.replicate 64 255⟩) :
    LocalSaplingCheck.check keys w = .error (.spend 1) := by
  refine (LocalSaplingCheck.Refuses.spends x decoded ?_).check
  rw [wire, inputs]
  refine .later prior (.here (.signature proof ?_))
  rw [field]
  intro valid
  have literal := (Zcash.Primitives.RedJubjub.protocolValid_iff ..).mp valid
  obtain ⟨_, _, _, scalar, _⟩ := literal
  exact (by decide : ¬ Zcash.Encoding.Fields.littleEndianValue ⟨Array.replicate 64 255⟩ 32 32 <
    Zcash.Pools.Sapling.Statement.jubjubR) scalar

private theorem unlockEmpty (ctx : VM.Context) :
    VM.ProgramRun ctx .unlock .empty [] [] (.ok []) :=
  .run (by decide) (.done rfl rfl)

private theorem scriptFalse (ctx : VM.Context) :
    VM.Evaluation ctx .empty (bytes #[0x00]) [] (.error .falseTop) := by
  let code := bytes #[0x00]
  let ins : Instruction := ⟨0,0,1,1,1⟩
  let initial : VM.State := {}
  let next := {VM.charged initial ins with stack := [code.extract 1 1]}
  have step : VM.InstructionRun ctx .lock code initial ins [] (.ok next) :=
    .effect (by decide) (by decide) (by decide) (by decide)
      (.push (by simp [VM.Reached, initial]) (by decide))
  have finished : VM.PhaseRun ctx .lock code next [] (.ok [.empty]) := .done rfl rfl
  have locked : VM.ProgramRun ctx .lock code [] [] (.ok [.empty]) :=
    .run (by decide) (.next ((step_spec code 0 ins).mp rfl) step finished)
  refine .outerFalse (unlockEmpty ctx) locked ?_
  change ¬ VM.truth .empty = true
  simp only [VM.truth, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  decide

private theorem scriptTrue (ctx : VM.Context) :
    VM.Evaluation ctx .empty (bytes #[0x51]) [] (.ok ()) := by
  let code := bytes #[0x51]
  let ins : Instruction := ⟨81,0,1,1,1⟩
  let initial : VM.State := {}
  let next := {VM.charged initial ins with stack := [VM.encodeNumber 1]}
  have step : VM.InstructionRun ctx .lock code initial ins [] (.ok next) :=
    .effect (by decide) (by decide) (by decide) (by decide)
      (.integer (by simp [VM.Reached, initial]) (by decide) (by decide))
  have finished : VM.PhaseRun ctx .lock code next [] (.ok [VM.encodeNumber 1]) := .done rfl rfl
  have locked : VM.ProgramRun ctx .lock code [] [] (.ok [VM.encodeNumber 1]) :=
    .run (by decide) (.next ((step_spec code 0 ins).mp rfl) step finished)
  refine .ordinary (unlockEmpty ctx) locked ?_ (by decide)
  change VM.truth (VM.encodeNumber 1) = true
  simp only [VM.truth, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  decide

-- The real proposed V7 job vector spends two resolved legacy outputs in
-- order. OP_1 passes, then OP_0 fails without any provider calls. No
-- hypothesis supplies a Script outcome, or a failure of transcript replay.
example {prim : VM.Primitives} {p : Policy.Prepared} {first bad : Legacy.Job} {tail}
    (order : Legacy.jobs p.proposal = first :: bad :: tail)
    (unlockFirst : first.unlock = .empty) (unlockBad : bad.unlock = .empty)
    (lockFirst : first.lock = bytes #[0x51]) (lockBad : bad.lock = bytes #[0x00]) :
    Legacy.finish p.flight.context.profile p.request p.proposal
      ⟨LateTransparent.scopeOf p, [⟨first, []⟩, ⟨bad, []⟩]⟩ =
        .error (.script bad.occurrence bad.context.inputIndex .falseTop) := by
  apply LateTransparent.V7Script.finish (prim := prim)
  refine ⟨rfl, ⟨[⟨first, []⟩], ⟨bad, []⟩, tail, rfl, order, ?_, rfl, rfl, ?_⟩, ?_⟩
  · intro row mem
    simp only [List.mem_singleton] at mem
    subst row
    exact ⟨by simpa only [unlockFirst, lockFirst] using scriptTrue first.context, by simp⟩
  · exact ⟨by simpa only [unlockBad, lockBad] using scriptFalse bad.context, by simp⟩
  · intro row mem e hit
    simp at mem
    rcases mem with rfl | rfl <;> simp at hit

-- On the legacy side use the independently covered V5/V6 source rows,
-- not V7 jobs, and extract the original field instead of replacing it
-- with an unassociated execution transcript. No signature demand is reached.
example {prim : VM.Primitives} {p : Policy.Prepared} {first bad : OldScript.Job} {tail}
    (order : OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows (first :: bad :: tail))
    (unlockFirst : first.wire.scriptSig.extract first.tx.bytes = .empty)
    (unlockBad : bad.wire.scriptSig.extract bad.tx.bytes = .empty)
    (lockFirst : first.coin.scriptPubKey = bytes #[0x51])
    (lockBad : bad.coin.scriptPubKey = bytes #[0x00]) :
    OldScript.finish Blake2b256.Model.hash p
      ⟨LateTransparent.scopeOf p, [⟨first.occurrence, first.input, []⟩, ⟨bad.occurrence, bad.input, []⟩]⟩ =
        .error (.script bad.occurrence bad.input .falseTop) := by
  apply LateTransparent.OldScriptFailure.finish (prim := prim)
  refine ⟨rfl, ⟨_, order, .later ?_ (.here ?_)⟩⟩
  · exact ⟨rfl, rfl, by simpa only [unlockFirst, lockFirst] using scriptTrue _, by simp, by simp⟩
  · exact ⟨rfl, rfl, by simpa only [unlockBad, lockBad] using scriptFalse _, by simp, by simp⟩

-- [01 51] is a minimal push of OP_1; the body itself succeeds without
-- calls. A resolved PQ coin with a different commitment stops before
-- evaluation and carries neither the body nor any primitive receipt.
private def pqScript := bytes #[1, 0x51]
private def pqInstruction : Instruction := ⟨1, 0, 2, 1, 2⟩
private def pqBody := bytes #[0x51]
private def opened : PQ.VM.Input := ⟨[], ⟨pqInstruction, pqBody⟩⟩
private def coin : Coins.Coin := ⟨⟨7, 0⟩, .pq ⟨1, 0, 1, 0⟩, 600, false, 7, none⟩

private theorem opening : AuthorizationProgress.PQOpening pqScript (PQ.VM.bodyCommitment pqBody) opened := by
  refine ⟨[pqInstruction], ⟨.next ((step_spec ..).mp rfl) (.exhausted rfl), by decide,
    by decide, rfl, ?_, ?_, by simp [opened], by decide, rfl⟩⟩
  · simp [pqInstruction]
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    rfl

private def pqJob (message : Blake2b256.Digest) : PQ.Job :=
  ⟨2, 0, ⟨18, 20⟩, pqScript, 0, 0xffffffff, coin, message⟩

example : (PQ.VM.replay (PQ.VM.execute ⟨0, 0xffffffff⟩ 2 opened) []).map (·.toOption) =
    some (some 0) := by native_decide

private theorem commitmentRefusal (session : PQ.Session) (message : Blake2b256.Digest) :
    LateTransparent.PQFailure session ⟨pqJob message, none, []⟩ .commitment := by
  refine .commitment opened opening ?_ rfl rfl
  exact (by native_decide : PQ.VM.bodyCommitment pqBody ≠ Hash32.zero.toWireBytes)

example (session : PQ.Session) (message : Blake2b256.Digest) :
    PQ.replay session ⟨pqJob message, none, []⟩ = some (.error .commitment) :=
  (commitmentRefusal session message).replay

example {meaning : Transparent.Meaning} {p : Policy.Prepared} {build message tail}
    (supported : PQ.supported p.proposal = true) (order : PQ.jobs p.proposal = pqJob message :: tail) :
    PQ.finish ⟨LateTransparent.scopeOf p, build⟩ p.proposal
      ⟨⟨LateTransparent.scopeOf p, build⟩, [⟨pqJob message, none, []⟩]⟩ =
      .error (.script 2 0 .commitment) := by
  apply LateTransparent.V7PQ.finish (m := meaning)
  refine ⟨supported, rfl, ⟨[], _, tail, rfl, order, by simp, rfl, rfl, commitmentRefusal ..⟩, ?_⟩
  intro r mem call hit
  simp only [List.mem_singleton] at mem
  subst r
  simp at hit

end Tests.NU8LateAuthorizationCases
