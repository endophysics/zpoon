import Zcash.Runtime.Ironwood.Transport

/-! Independent profiling only. The verdict never sees the length-valued
squeeze. Reuse the imported schedule, assembler and typed proof reader. -/
namespace Zcash.Runtime.Ironwood

open Lean Zcash Zcash.Snark
open Zcash.Primitives.Ironwood Zcash.Validation.Historical.Ironwood.Replay
local instance : Inhabited VestaG := ⟨0⟩

structure Work where
  actions : Nat
  proofBytes : Nat
  instanceScalars : Nat
  commitmentPoints : Nat
  challengePrefixBytes : List Nat
  finalMsmPairs : Nat
  deriving ToJson

/-- Counts of input field cells, instance points, bytes at each squeeze,
and scalar/point pairs submitted to the final Pippenger evaluation. Not
primitive operation counts, nor a bound on any adversary's running time. -/
def work (s : Source) : Option Work := do
  let b ← s.input
  let n := b.actions.length
  let k := postNu63
  let shape := k.shape n
  let valid ← validateInstances? (shape := shape) k.vk (b.columns k)
  let (ps, []) ← (readProof? shape).run b.proof.data.toList | none
  let commitments := valid.commitments k.commit
  let digest := keyDigest k.description
  let ch := deriveChallengesForStatement (shape := shape) halo2Transcript digest commitments ps
  let msm ← assemble? (shape := shape) k.vk commitments ps ch
  let sizes := deriveChallengesForStatement (shape := shape)
    ⟨fun t => ((encodeTranscript t).length : Fp)⟩ digest commitments ps
  let pre := [sizes.theta, sizes.beta, sizes.gamma, sizes.y, sizes.x, sizes.x1, sizes.x2,
    sizes.x3, sizes.x4, sizes.xi, sizes.z]
  return {
    actions := n
    proofBytes := b.proof.size
    instanceScalars := (b.actions.map (·.instanceValues.length)).sum
    commitmentPoints := n * shape.numInstanceColumns
    challengePrefixBytes := (pre ++ List.ofFn sizes.ipaRound).map (·.val)
    finalMsmPairs := 2 ^ shape.k + 2 + msm.other.length }

end Zcash.Runtime.Ironwood
