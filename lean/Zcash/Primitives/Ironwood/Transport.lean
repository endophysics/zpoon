import Zcash.Primitives.Ironwood.Invocation

namespace Zcash.Primitives.Ironwood

open Zcash Zcash.Snark Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas (toField)

/-- The used key must be precisely the canonical one transported along the
circuit-shape equality. No reliance on equality of transcript digests. -/
theorem Parameters.eq_of_fields {a b : Parameters} (circuit : a.circuit = b.circuit)
    (pointSets : a.numPointSets = b.numPointSets)
    (urs : a.urs = b.urs) (vk : (circuit ▸ a.vk) = b.vk)
    (text : a.description = b.description) (commit : a.commit = b.commit) : a = b := by
  cases a; cases b
  cases circuit; cases pointSets; cases urs; cases vk; cases text; cases commit
  rfl

/-- Different total committers may agree only on legal instance columns.
In particular the capture supplies the first ten Lagrange generators, not
an arbitrary commitment key for long columns. Include out-of-range empty
columns because the upstream commitment family is total. -/
theorem Input.Accepted.changeCommit {b : Input} {k : Parameters} (h : Supported b)
    (ok : b.Accepted k) (commit : List Fp → VestaG)
    (eq : ∀ xs, xs.length ≤ 10 → k.commit xs = commit xs) :
    b.Accepted { k with commit } := by
  obtain ⟨v, hvalid, hva⟩ := ok
  have columns : v.columns = b.columns k := by
    unfold validateInstances? at hvalid
    split at hvalid
    · split at hvalid
      · cases hvalid; rfl
      · contradiction
    · contradiction
  have same : v.commitments k.commit = v.commitments commit := by
    funext p c
    apply eq
    rw [columns]
    cases c with
    | zero =>
      change ((b.actions.get p).instanceValues.map toField).length ≤ 10
      rw [List.length_map, PublicInputs.instanceValues_length (h.domain _ (List.get_mem b.actions p))]
      exact le_rfl
    | succ c =>
      change ([((b.actions.get p).instanceValues.map toField)].getD (c+1) []).length ≤ 10
      simp
  rw [same] at hva
  exact ⟨v, hvalid, hva⟩

end Zcash.Primitives.Ironwood
