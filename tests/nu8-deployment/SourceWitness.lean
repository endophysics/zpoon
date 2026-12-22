module
import Zcash.Experimental.NU8.Acceptance
import Tests.NU8WireDomain

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical Zcash.Chain.Historical
open SourceHistory

-- No input Admitted, progress, backend or supplied output equality. The
-- extra height assumption picks the independently inhabited schedule only;
-- it does not assert a concrete execution of the two source derivations.
example {m pr path build i} (o : Origin m pr path) (first next : Branch.Input)
    (cut : path.state.height = 499)
    (base : Facts m (embed path.state) 0 first i)
    (quiet : SourceReplies.Base m (scope (embed path.state) 0 first) (i.retained (embed path.state)) build)
    (firstTime : Header.Eligible (scope (embed path.state) 0 first) i.block)
    (successor : ∀ trees mmr, Canonical m (embed path.state) 0 first i trees mmr →
      let s := (i.fill trees mmr).after (embed path.state)
      ∃ j, Facts m s 1 next j ∧ SourceReplies.Active m (scope s 1 next) (j.retained s) build ∧
        Header.Eligible (scope s 1 next) j.block) :
    ∃ s x plan r, Admitted m (scope s 1 next) x plan build r ∧ r.old.records ≠ [] ∧
      s.height ≠ 600 ∧ ¬ (scope s 1 next).input.job < 1 ∧ ¬ (∀ trees : TreesAt, trees = x.trees) := by
  obtain ⟨s, tip, x, plan, r, admitted, activity, rfl, _, _, _, _, height⟩ :=
    activation_and_spend o first next base quiet firstTime successor
  change s.height + 1 = path.state.height + 2 at height
  refine ⟨s, x, plan, r, admitted, activity, by omega, Nat.lt_irrefl 1, ?_⟩
  intro collapse
  let t : TreeState := ⟨0, ByteArray.empty, 0⟩
  have bad : (⟨t,t,t⟩ : TreesAt) = ⟨{t with leafCount := 1},t,t⟩ :=
    (collapse _).trans (collapse _).symm
  have : (0 : Nat) = 1 := congrArg (fun ts => ts.sapling.leafCount) bad
  contradiction

#print axioms Tests.NU8WireDomain.equihashFamily_admissible
#print axioms SourceHistory.activation_and_spend
