module

public import Zcash.Experimental.NU8.Acceptance.Lifecycle.History

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

private theorem parent_at {m start xs s q} (trace : Chain m start xs s) {n : Nat}
    (found : (xs.map Occurrence.request)[n]? = some q) :
    ∃ e earlier, xs.drop n = e :: earlier ∧ e.request = q ∧ Chain m start earlier q.before := by
  induction trace generalizing n with
  | origin => simp at found
  | @next prior stepScope out build c w r a trees mmr trace step ih =>
    cases n with
    | zero =>
      have same : stepScope = q := Option.some.inj found
      cases same
      exact ⟨_,prior,rfl,rfl,trace⟩
    | succ n => exact ih found

/-- The selected ordinal identifies the issued request and child together.
The parent trace is the tail of that exact image, not a sibling with an
equal height, frontier or anchor. -/
theorem branchParentPaired {m : Meaning} {image : Selection.Image} {edge : RetainedCore.Edge} {xs}
    (historical : Prefix m image.past) (start : Fidelity m (embed image.past.state))
    (trace : Chain m (embed image.past.state) xs image.phase.view)
    (pairs : xs.map (fun x => (x.request,x.child)) = image.recent.map
      (fun e => (scope e.before.view e.issued e.source,e.checked.after)))
    {n : Nat} (found : image.recent[n]? = some edge) :
    ∃ recent, BranchParent m image.past recent edge.before.view ∧
      recent.map (fun x => (x.request,x.child)) = (image.recent.drop (n+1)).map
        (fun e => (scope e.before.view e.issued e.source,e.checked.after)) := by
  have requests := congrArg (List.map Prod.fst) pairs
  simp only [List.map_map,Function.comp_def] at requests
  have scopeAt : (xs.map Occurrence.request)[n]? = some (scope edge.before.view edge.issued edge.source) := by
    simp only [requests,List.getElem?_map,found,Option.map_some]
  obtain ⟨_,earlier,after,_,parent⟩ := parent_at trace scopeAt
  have tail := congrArg (List.drop (n+1)) pairs
  rw [← List.map_drop,← List.map_drop,← List.drop_drop,after] at tail
  exact ⟨earlier,⟨historical,start,parent⟩,tail⟩

end Zcash.Experimental.NU8.Acceptance.Lifecycle
