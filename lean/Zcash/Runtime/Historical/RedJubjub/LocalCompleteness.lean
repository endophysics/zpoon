import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessSequence
import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessOpening
import Zcash.Runtime.Historical.LocalSourceStartupOpening

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch
open BranchProbe
open LocalCompleteness (Host)

/-- Raw genesis establishes the first parent on the actual local startup
route. The finite prefix proof then starts at its returned world, without a
successful startup call or a supplied initial state in the premises. -/
theorem historicalCoveredLocal_from_genesis {deployment profile raw inputs s capacity}
    (genesis : RawLocalOpening.Source deployment profile raw)
    (keys : RawLocalOpening.KeySource) (opening : RawLocalOpening.ReferenceHost) (ready : opening.live 9 s)
    (host : Host) (handoff : ∀ t, opening.live 0 t → host.live t)
    (source : ∀ initial, LocalHeader.GenesisSource profile raw initial →
      ∃ child, SequentialSource deployment initial inputs child)
    (funded : ∀ p initial t (cap : RawLocalOpening.Opened opening keys deployment profile raw p initial t)
      child (edges : SequentialSource deployment initial inputs child),
      (sequentialNeed (LocalSource.StartupSelection.ofCapability cap.toCapability) edges).Covers capacity)
    (room : 1 + inputs.length ≤ HistoryStaged.jobBound) (started : Nat → Nat) :
    ∃ p initial child steps t u,
      startLocal LocalDecision.check (.local deployment) profile raw s =
        .ok (.ok (p, ⟨⟨initial, []⟩, 0⟩)) t ∧
      historicalCoveredLocalPrefix deployment keys.sapling (sequentialProofKeys deployment keys)
        started 1 initial inputs t = .ok (child, steps) u ∧
      LocalHeader.GenesisSource profile raw initial ∧ SequentialSource deployment initial inputs child ∧
      StateInvariant child ∧ SequentialInstalled deployment keys.sapling initial inputs child steps ∧
      host.live u ∧ steps.length = inputs.length ∧ ∀ step ∈ steps, step.finished.isSome = true := by
  obtain ⟨p, initial, t, opened, cap⟩ := RawLocalOpening.startLocal_complete genesis keys opening ready
  obtain ⟨child, edges⟩ := source initial cap.genesis
  obtain ⟨steps, u, ran, live, linked, length, accepted,_⟩ :=
    historicalCoveredLocalPrefix_complete (LocalSource.StartupSelection.ofCapability cap.toCapability)
      edges (funded p initial t cap child edges) room started host (handoff t cap.live)
  exact ⟨p, initial, child, steps, t, u, opened, ran, cap.genesis, edges, edges.invariant cap.invariant,
    linked, live, length, accepted⟩

end Zcash.Runtime.Historical.RedJubjub
