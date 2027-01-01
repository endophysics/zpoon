module

public import Zcash.Experimental.NU8.Acceptance.LateSapling
public import Zcash.Experimental.NU8.Acceptance.LateAction
public import Zcash.Experimental.NU8.Acceptance.LateTransparent
public import Zcash.Experimental.NU8.Acceptance.LateRecovery

namespace Zcash.Experimental.NU8.Acceptance.LateCases
open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingAuthorization (Rows)
open Zcash.Primitives

-- A malformed primitive proof is detected by its proof span, not by an
-- invalid block wire frame or an expired backend connection.
example (keys : SaplingGroth16.Keys) (kind : Zcash.Pools.Sapling.SaplingCircuitKind)
    (inputs : kind.Inputs) : keys.verify kind inputs ByteArray.empty = .error (.proof .proofLength) :=
  (LocalSaplingCheck.ProofRefusal.encoding .proofLength rfl).verify

-- The verifier selected for a represented original Sapling spend may deny
-- its canonical point triple by equation even when source decoding succeeds.
example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w} {s ss i is proof}
    (decoded : w.decode = .ok x) (spends : w.spends = s :: ss) (encoded : x.spends = i :: is)
    (valid : proof.Valid) (original : proof.encode = s.proof.extract w.raw)
    (wrong : ¬ Groth16.Groth16Equation (keys.get .spend).key
      (Groth16.saplingExplicitInputs .spend i.val) proof) :
    LocalSaplingCheck.check keys w = .error (.proof false 0 .equation) := by
  refine (LocalSaplingCheck.Refuses.spends x decoded ?_).check
  rw [spends,encoded]
  exact .here (.proof (.equation proof valid original wrong))

-- A valid first Spend authorizes its own proof and signature only. The
-- second original message fails before any output proof or Binding check.
example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w} {s t ss u v is}
    (decoded : w.decode = .ok x) (spends : w.spends = s :: t :: ss) (encoded : x.spends = u :: v :: is)
    (first : LocalSaplingCheck.SpendValid keys w.raw s u)
    (proved : Groth16.SaplingProofEquation (keys.get .spend) v.val (t.proof.extract w.raw))
    (unsigned : ¬ Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth v.val.rk t.message.val
      (t.signature.extract w.raw)) :
    LocalSaplingCheck.check keys w = .error (.spend 1) := by
  refine (LocalSaplingCheck.Refuses.spends x decoded ?_).check
  rw [spends,encoded]
  exact .later first (.here (.signature proved unsigned))

-- The Output-verifying key and role are not interchangeable with Spend.
example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w} {o os y ys e}
    (decoded : w.decode = .ok x) (spends : Rows (LocalSaplingCheck.SpendValid keys w.raw) w.spends x.spends)
    (wire : w.outputs = o :: os) (represented : x.outputs = y :: ys)
    (bad : Groth16.decodeProof (o.proof.extract w.raw) = .error e) :
    LocalSaplingCheck.check keys w = .error (.proof true 0 (.proof e)) := by
  refine (LocalSaplingCheck.Refuses.outputs x decoded spends ?_).check
  rw [wire,represented]
  exact .here (.proof (.encoding e bad))

example {keys : SaplingGroth16.Keys} {w : RedJubjub.Wire} {x : RedJubjub.Inputs w}
    (decoded : w.decode = .ok x) (spends : Rows (LocalSaplingCheck.SpendValid keys w.raw) w.spends x.spends)
    (outputs : Rows (LocalSaplingCheck.OutputValid keys w.raw) w.outputs x.outputs)
    (bad : ¬ Zcash.Primitives.RedJubjub.ProtocolValid .binding x.bindingPoint w.bindingMessage.val
      (w.binding.extract w.raw)) :
    LocalSaplingCheck.check keys w = .error .binding :=
  (LocalSaplingCheck.Refuses.binding x decoded spends outputs bad).check

-- The same invalid original proof stops either Action authorization path;
-- no post-proof signature or aggregate verdict is consulted.
example {verify accepts owner job site p}
    (selected : LocalActionCheck.select job = .ok (some site))
    (prepared : LocalActionCheck.prepare site = .ok p)
    (authority : LocalActionCheck.Decision verify accepts)
    (bad : LocalActionCheck.InvalidProof accepts p.input) :
    LocalActionCheck.run verify owner job = .error .invalidProof ∧
      LocalActionCheck.runResidual verify owner job = .error .invalidProof :=
  ⟨(LocalActionCheck.Refuses.proof bad).individual selected prepared authority,
    (LocalActionCheck.Refuses.proof bad).residual selected prepared authority⟩

-- Checking Binding is still mandatory on the residual route; passing an
-- Action aggregate cannot serve as this premise or change the result.
example {verify accepts owner job site p}
    (selected : LocalActionCheck.select job = .ok (some site))
    (prepared : LocalActionCheck.prepare site = .ok p)
    (formal : LocalActionCheck.Decision verify accepts)
    (proof : LocalActionCheck.AcceptedProof accepts p.input)
    (bad : ¬ p.wire.Bound p.bindingPoint) :
    LocalActionCheck.runResidual verify owner job = .error .binding := by
  refine (LocalActionCheck.Refuses.binding proof ?_ bad).residual selected prepared formal
  cases site <;> simp

-- A bad first per-site V7 SpendAuth uses its site's own message, not the
-- bundle Binding message; the residual route issues no such check.
example {verify accepts owner job tx p first rest}
    (selected : LocalActionCheck.select job = .ok (some (.v7 tx)))
    (prepared : LocalActionCheck.prepare (.v7 tx) = .ok p)
    (formal : LocalActionCheck.Decision verify accepts)
    (proof : LocalActionCheck.AcceptedProof accepts p.input)
    (binding : p.wire.Bound p.bindingPoint) (rows : p.wire.actions = first :: rest)
    (wrong : ¬ LocalActionCheck.Signed first) :
    LocalActionCheck.run verify owner job = .error (.spend 0) := by
  refine (LocalActionCheck.Refuses.spend rfl proof binding ?_).individual selected prepared formal
  rw [rows]
  exact .here wrong

-- A committed program can still fail after requesting a primitive. The
-- supplied evaluation is a VM trace relation, not the replay result.
example {session r opened why}
    (original : AuthorizationProgress.PQOpening r.input.script r.input.commitment opened)
    (body : r.body = some opened.body.data)
    (calls : ∀ c ∈ r.calls, c.header = PQ.header session r.input opened.body.data)
    (refused : PQ.VM.Runs (PQ.program r.input opened) r.events (.error why)) :
    PQ.replay session r = some (.error why) :=
  (LateTransparent.PQFailure.evaluation opened original body calls refused).replay

-- The coinbase negative selects a real original Action and a source-domain
-- stop; transcript corruption cannot witness the same premise.
example {q candidate action rest stop}
    (prepared : Economics.PreparedFrom Digest.sha q candidate)
    (actions : candidate.job.actions = action :: rest)
    (original : Economics.LocalRecovery.InCoinbase candidate.job action)
    (bad : Zcash.Pools.Orchard.Recovery.LocalExec.Stops Zcash.Pools.Orchard.Recovery.LocalExec.primitives
      (Zcash.Pools.Orchard.Recovery.plan (action.materialize candidate.job.source.bytes)) stop)
    (source : stop.stage ≠ .transcript) :
    Economics.LocalRecovery.collect candidate.job =
      .error (Economics.LocalRecovery.Refusal.note 0 stop).failure := by
  apply LateRecovery.Refuses.collect prepared
  exact ⟨by rw [actions]; exact .here original bad,source⟩

-- A retained required payout may fail only after recovery succeeds.
example {candidate replies} (recovered : Economics.checkRecovery candidate.job replies = .ok ())
    (unpaid : ¬ Economics.Payouts candidate.schedule.required candidate.prepared.proposal.rows) :
    Economics.finish candidate replies = .error (.rejected .payout) :=
  LateRecovery.payout recovered unpaid

end Zcash.Experimental.NU8.Acceptance.LateCases
