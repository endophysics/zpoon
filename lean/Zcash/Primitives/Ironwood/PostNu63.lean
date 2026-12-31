import Zcash.Primitives.Ironwood.Invocation
import Ironwood.Snark.Fixtures.SingleAction.Honest.Fixture

/-! Concrete parameters for the NU6.3-onward Action circuit selected by the
pinned Zebra/Orchard deployment. `tools/ironwood/native/deployment.py` compares
this leaf's verifier material to proof-independent native key generation;
`Deployment.key` and `Deployment.commit` are the separate circuit-side bridge.
Only the circuit-fixed part of the capture is reused, never its proof, count,
or public instances. -/
namespace Zcash.Primitives.Ironwood

open Zcash Zcash.Snark Zcash.Pools.Orchard.Statement

/-- The SDK's default instance blind is one. The exported Lagrange prefix
covers exactly the ten rows the post-NU6.3 source adapter supplies. -/
def postNu63 : Parameters where
  circuit := Fixture.shape.toCircuitShape
  numPointSets := Fixture.shape.numPointSets
  urs := Fixture.capturedURS
  domain := rfl
  vk := Fixture.vk
  description := Fixture.capturedPinnedKeyDescription
  commit := Fixture.commitLagrange

theorem lagrangePrefix : 10 ≤ Fixture.capturedUrsGLagrange.length := by decide

theorem proofLength_eq (n : Nat) :
    proofLength (postNu63.shape n) = 2720 + 2272 * n := by
  have perms : (List.ofFn fun s : Fin (postNu63.shape n).numPermutationSets =>
      if s.val + 1 < (postNu63.shape n).numPermutationSets then (96 : Nat) else 64).sum = 256 := by
    exact (by decide : (List.ofFn fun s : Fin 3 => if s.val + 1 < 3 then (96 : Nat) else 64).sum = 256)
  unfold proofLength
  rw [perms]
  simp only [postNu63, Fixture.shape]
  ring

theorem exactLength {b : Input} (h : Supported b) :
    b.proof.size = proofLength (postNu63.shape b.actions.length) := by
  rw [proofLength_eq]
  exact h.length

/-- The actual byte reader consumes the whole source span. Expose its
roundtrip, rather than a separate length-only or prefix predicate. -/
theorem Input.Accepted.canonical {b : Input} {k : Parameters} (accepted : b.Accepted k) :
    ∃ ps, (readProof? (k.shape b.actions.length)).run b.proof.data.toList = some (ps, []) ∧
      serializeProof ps = b.proof.data.toList := by
  obtain ⟨_, _, _, _, ps, hr, hs, _⟩ := deployedAcceptsRawBytes_canonical accepted
  exact ⟨ps, hr, hs⟩

end Zcash.Primitives.Ironwood
