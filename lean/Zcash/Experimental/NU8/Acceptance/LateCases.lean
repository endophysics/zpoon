module

public import Zcash.Experimental.NU8.Acceptance.LateSapling
public import Zcash.Experimental.NU8.Acceptance.LateAction
public import Zcash.Experimental.NU8.Acceptance.LateTransparent
public import Zcash.Experimental.NU8.Acceptance.LateRecovery

namespace Zcash.Experimental.NU8.Acceptance.LateCases
open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical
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

-- A retained required payout may fail only after recovery succeeds.
example {candidate replies} (recovered : Economics.checkRecovery candidate.job replies = .ok ())
    (unpaid : ¬ Economics.Payouts candidate.schedule.required candidate.prepared.proposal.rows) :
    Economics.finish candidate replies = .error (.rejected .payout) :=
  LateRecovery.payout recovered unpaid

end Zcash.Experimental.NU8.Acceptance.LateCases
