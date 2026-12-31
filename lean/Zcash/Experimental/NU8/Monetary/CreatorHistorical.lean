module

public import Zcash.Chain.Historical.Monetary.CreatorRows

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary Zcash.Chain.Historical

private theorem retained_batch {h p base notes witnesses authority path live}
    (history : CreatorInventory h p base notes witnesses authority path live)
    {i : Nat} {item : (e : Branch.Edge) × BlockOpenings e Zcash.Primitives.Pallas.group p h.blake}
    (hit : history.openingAt i = some item) :
    Installation item.1 ∧ ∀ n ∈ (openedBatch item.1 item.2.rows (fun _ _ => none)).creations,
      n ∈ live.creations := by
  induction history with
  | initial => simp [CreatorInventory.openingAt] at hit
  | @next parent before issued source result origins prior family projection installed counts ih =>
    by_cases same : i = parent.records.length
    · have eq : ⟨⟨issued,source,parent.state,result⟩,family⟩ = item := by
        simpa [CreatorInventory.openingAt, OpeningLookup.push, same] using hit
      subst item
      exact ⟨installed, fun n hn => List.mem_append_right _ hn⟩
    · have old := ih (by simpa [CreatorInventory.openingAt, OpeningLookup.push, same] using hit)
      exact ⟨old.1, fun n hn => List.mem_append_left _ (old.2 n hn)⟩

theorem retained_creator_mem {h p base notes witnesses authority path live}
    (history : CreatorInventory h p base notes witnesses authority path live)
    {n w} (selected : SelectedCreation history.openingAt n w) : n ∈ live.creations := by
  cases selected with
  | sapling atEdge creator matchOpening =>
    obtain ⟨installed, seen⟩ := retained_batch history atEdge
    cases creator with
    | sapling atTx atOutput chosen atWitness label value =>
      apply seen
      have made := BlockOpenings.saplingCreation _ installed atTx atOutput chosen atWitness (fun _ _ => none)
      rcases n with ⟨occurrence, commitment, amount⟩
      change occurrence = _ at label
      change amount = _ at value
      rwa [label, value]
  | action atEdge creator commit =>
    obtain ⟨installed, seen⟩ := retained_batch history atEdge
    cases creator with
    | action atTx present atAction word chosen atUse atWitness label value =>
      apply seen
      have made := BlockOpenings.actionCreation _ installed atTx present atAction chosen atWitness (fun _ _ => none)
      rcases n with ⟨occurrence, commitment, amount⟩
      change occurrence = _ at label
      change _ = commitment at word
      change amount = _ at value
      rwa [label, ← word, value]

end Zcash.Experimental.NU8.Monetary
