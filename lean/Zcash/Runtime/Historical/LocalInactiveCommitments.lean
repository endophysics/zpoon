module

public import Zcash.Runtime.Historical.LocalSourcePreparation
import Zcash.Chain.Historical.LedgerProofs

public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical Zcash.Pools.Orchard.Historical

private theorem noActions {α} {txs : List α} {bundle : α → Option Bundle}
    (empty : ∀ tx ∈ txs, bundle tx = none) : (txs.map fun tx => actionCount (bundle tx)).sum = 0 := by
  induction txs with
  | nil => rfl
  | cons tx txs ih =>
    rw [List.map_cons, List.sum_cons, empty tx List.mem_cons_self,
      ih (fun other mem => empty other (List.mem_cons_of_mem _ mem))]
    rfl

/-- The selected transaction formats prohibit both bundles before activation,
including at coinbase. Hence a dormant pool never needs a synthetic append. -/
theorem Preparation.inactiveCommitments {parent input scope} (prep : Preparation parent input scope) :
    (scope.prepared.era.hasOrchard = false → scope.prepared.orchardCommitments = 0) ∧
    (scope.prepared.era.hasIronwood = false → scope.prepared.ironwoodCommitments = 0) := by
  obtain ⟨_,_,_,_,_,_,_, _,_,_,_,_,_,_,_, _,_,_,_,_,_,_,_,_,_,_,_,_,_,orchard,ironwood⟩ := prep.fold
  have supported := prep.original.admission.supportedNext.1
  constructor
  · intro inactive
    rw [orchard]
    exact noActions (bundle := (·.orchard)) (fun tx mem =>
      noOrchard_before_nu5 inactive supported (prep.transactions tx mem))
  · intro inactive
    rw [ironwood]
    exact noActions (bundle := (·.ironwood)) (fun tx mem =>
      noIronwood_before_nu6_3 inactive supported (prep.transactions tx mem))

end Zcash.Runtime.Historical.BranchProbe.LocalSource
