module

import Zcash.Chain.Historical.Witness.Proofs
meta import Zcash.Chain.Historical.Witness.Proofs

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Chain.Historical.Witness Zcash.Pools.Orchard
open CheckedHistory (AcceptedOccurrence)

/-- The extension is an actual source segment, not a purported replacement root. -/
example {s : NoteTree.Sinsemilla} {scope : Scope s} {i : Nat} {t : Tracked s}
    (selected : track scope i = some t) (first second : List AcceptedOccurrence) :
    (t.update first >>= fun mid => mid.update second) =
      track { scope with blocks := scope.blocks ++ (first ++ second) } i := by
  exact (update_split selected first second).trans (update_eq_track selected (first ++ second))

/-- In a checked application obtain the scope and snapshot together. -/
example {p : Zcash.Chain.Historical.Branch.Interpreters} {c : Zcash.Chain.Historical.Branch.Controller}
    {pool owner} {store : Retained p.sinsemilla pool owner c}
    (h : Zcash.Chain.Historical.Branch.Certified p c.active) (exact : Observer.Exact store)
    {k} (bound : k ≤ c.active.records.length) :
    ∃ v state, view store k = some v ∧ Accepted p v.scope state ∧ ∀ i, v.atPosition i = track v.scope i := by
  obtain ⟨v, st, read, accepted, _, _, _, _, agrees⟩ := view_at_cut h exact bound
  exact ⟨v, st, read, accepted, agrees⟩

-- A small projection model, not an accepted chain or an authorization example.
private def profile : Profile :=
  ⟨"example", "local", ⟨⟨0, 0, "", 0, .empty, 0, .empty⟩,
    ⟨some 1, some 2, some 3, some 4, some 5, none, none, none, none, none, none, none⟩,
    ⟨200, 9, 1, 17, 0, 0, 1, 1, false, none⟩,
    ⟨1, 1, 0, 1, 1, 1, false, #[], 1, #[], #[]⟩, ⟨0, none, 0, false, none⟩, none, none, none⟩, false⟩

private def model : NoteTree.Sinsemilla := fun _ bits =>
  some (Statement.baseOfNat (bits.foldl (fun n bit => (31 * n + bit.toNat) % 65521) 1))

private def block (h : Nat) (tag : UInt8) (actions : List Historical.Action) : AcceptedOccurrence :=
  let tx : Transaction := ⟨0, 6, true, 0, 0, 0, 0, [], [], by decide, [], 0, [], [], none, none,
    some ⟨false, true, 0, 0, actions, 0, false⟩, none⟩
  ⟨⟨#[tag]⟩, ⟨0, 0, 0, 4, 0, 0, 0, 0, 0, [tx]⟩, h, ⟨0, 0, 0⟩⟩

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println s!"ok: {label}"

public def main : IO Unit := do
  let first := block 1 11 [⟨10, 7⟩, ⟨11, 2⟩, ⟨12, 7⟩]
  let second := block 2 12 [⟨20, 8⟩]
  let third := block 3 13 [⟨30, 9⟩, ⟨31, 10⟩]
  let tip : Scope model := ⟨profile, .orchard, [first, second, third]⟩
  let some base := tip.select 1 | throw (IO.userError "first cut unavailable")
  let some old := track base 1 | throw (IO.userError "missing interior position")
  let some mid := old.update [second] | throw (IO.userError "missing second cut")
  let some new := mid.update [third] | throw (IO.userError "missing third cut")
  check "interior occurrence across two appends" (old.witness.event.action.nullifier == 11 &&
    old.witness.path.leaf == NoteTree.uncommitted && new.witness.path.siblings.length == 32 &&
    recheck tip 1 new.witness && decide (old.witness.event = new.witness.event))
  let some fresh := mid.added [third] 1 | throw (IO.userError "missing new leaf")
  check "new position" (fresh.witness.path.index == 5 && recheck tip 5 fresh.witness)
  let .absent left := tip.interval 0 1 40 | throw (IO.userError "unexpected first result")
  let .absent right := tip.interval 1 2 40 | throw (IO.userError "unexpected second result")
  let joined := left.join right
  let .present hit := tip.interval 1 3 31 | throw (IO.userError "missing original Action")
  check "source counterexample" (hit.blockIndex == 2 && hit.occurrence.raw == third.raw &&
    hit.event.actionIndex == 1 && hit.event.action.commitment == 10)
  check "gap refused" (recheckJoin tip.blocks ⟨.orchard, 0, 1, 40⟩ ⟨.orchard, 2, 3, 40⟩).isNone
  let fork := {tip with blocks := [first, second, block 3 14 [⟨40, 9⟩, ⟨31, 10⟩]]}
  let some common := fork.select 2 | throw (IO.userError "common cut unavailable")
  check "adjacent intervals at common cut" ((transport tip common joined).isSome &&
    (transport tip fork joined).isSome && (track common 5).isNone)
  let .absent oldSuffix := tip.interval 2 3 40 | throw (IO.userError "old suffix")
  let .present replacement := fork.interval 2 3 40 | throw (IO.userError "replacement suffix")
  check "abandoned suffix refused despite identical commitments" ((transport tip fork oldSuffix).isNone &&
    replacement.occurrence.raw != third.raw)
