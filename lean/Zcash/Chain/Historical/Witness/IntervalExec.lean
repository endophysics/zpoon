module

public import Zcash.Chain.Historical.Witness.IntervalSpec

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)
open ShieldedEvents (Event actionsFrom transactionEvents blockEventsFrom blockEvents)
open Zcash.Pools.Orchard.Historical (Action)

private def findAction (pool : Pool) (height transactionIndex : Nat) (key : Hash32) :
    Nat → List Action → Option Event
  | _, [] => none
  | index, action :: rest =>
      if action.nullifier = key then some ⟨pool, height, transactionIndex, index, action⟩
      else findAction pool height transactionIndex key (index + 1) rest

private def findTransaction (pool : Pool) (height : Nat) (key : Hash32) :
    Nat → List Transaction → Option Event
  | _, [] => none
  | index, tx :: rest =>
      match (pool.projected tx).bind (fun bundle => findAction pool height index key 0 bundle.actions) with
      | found@(some _) => found
      | none => findTransaction pool height key (index + 1) rest

private theorem findAction_eq (pool : Pool) (height transactionIndex : Nat) (key : Hash32)
    (start : Nat) (actions : List Action) :
    findAction pool height transactionIndex key start actions =
      (actionsFrom pool height transactionIndex start actions).find? (fun e => decide (e.action.nullifier = key)) := by
  induction actions generalizing start with
  | nil => rfl
  | cons action rest ih =>
      by_cases equal : action.nullifier = key <;> simp [findAction, actionsFrom, equal, ih]

private theorem findTransaction_eq (pool : Pool) (height : Nat) (key : Hash32)
    (start : Nat) (transactions : List Transaction) :
    findTransaction pool height key start transactions =
      (blockEventsFrom pool height start transactions).find? (fun e => decide (e.action.nullifier = key)) := by
  induction transactions generalizing start with
  | nil => rfl
  | cons tx rest ih =>
      simp only [findTransaction, blockEventsFrom, List.find?_append, ← ih (start + 1), transactionEvents]
      cases selected : pool.projected tx with
      | none => rfl
      | some bundle =>
          simp only [Option.bind, findAction_eq]
          cases (actionsFrom pool height start 0 bundle.actions).find? (fun e => decide (e.action.nullifier = key)) <;> rfl

private structure Hit where
  index : Nat
  occurrence : AcceptedOccurrence
  event : Event

private def scan (pool : Pool) (key : Hash32) : Nat → Nat → List AcceptedOccurrence → Option Hit
  | _, 0, _ | _, _, [] => none
  | index, fuel + 1, occurrence :: rest =>
      match findTransaction pool occurrence.height key 0 occurrence.block.transactions with
      | none => scan pool key (index + 1) fuel rest
      | some event => some ⟨index, occurrence, event⟩

private theorem scan_some {pool key start fuel blocks hit} (found : scan pool key start fuel blocks = some hit) :
    start ≤ hit.index ∧ hit.index < start + fuel ∧ blocks[hit.index - start]? = some hit.occurrence ∧
      hit.event ∈ blockEvents pool hit.occurrence.height hit.occurrence.block ∧ hit.event.action.nullifier = key := by
  induction fuel generalizing start blocks with
  | zero => simp [scan] at found
  | succ fuel ih =>
      cases blocks with
      | nil => simp [scan] at found
      | cons occurrence rest =>
          cases selected : findTransaction pool occurrence.height key 0 occurrence.block.transactions with
          | none =>
              have next := ih (by simpa only [scan, selected] using found)
              have offset : hit.index - start = (hit.index - (start + 1)) + 1 := by omega
              exact ⟨by omega, by omega, by simpa only [offset, List.getElem?_cons_succ] using next.2.2.1,
                next.2.2.2⟩
          | some event =>
              simp only [scan, selected, Option.some.injEq] at found
              subst hit
              rw [findTransaction_eq, ← blockEvents] at selected
              have keyEq : event.action.nullifier = key :=
                of_decide_eq_true (List.find?_some (p := fun (e : Event) => decide (e.action.nullifier = key)) selected)
              exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _),
                by simp, List.mem_of_find?_eq_some selected, keyEq⟩

private theorem scan_none {pool key start fuel blocks} (noHit : scan pool key start fuel blocks = none)
    {index occurrence} (within : index < fuel) (atBlock : blocks[index]? = some occurrence) :
    ∀ event ∈ blockEvents pool occurrence.height occurrence.block, event.action.nullifier ≠ key := by
  induction fuel generalizing start blocks index with
  | zero => omega
  | succ fuel ih =>
      cases blocks with
      | nil => simp at atBlock
      | cons head rest =>
          cases selected : findTransaction pool head.height key 0 head.block.transactions with
          | some event => simp [scan, selected] at noHit
          | none =>
              cases index with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at atBlock
                  subst head
                  rw [findTransaction_eq, ← blockEvents, List.find?_eq_none] at selected
                  simpa only [decide_eq_true_eq] using selected
              | succ index =>
                  exact ih (start := start + 1) (blocks := rest) (index := index)
                    (by simpa only [scan, selected] using noHit) (by omega)
                    (by simpa only [List.getElem?_cons_succ] using atBlock)

private def reachesCut : Nat → List AcceptedOccurrence → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | b + 1, _ :: rest => reachesCut b rest

private theorem reachesCut_iff (b : Nat) (blocks : List AcceptedOccurrence) :
    reachesCut b blocks = true ↔ b ≤ blocks.length := by
  induction b generalizing blocks with
  | zero => simp [reachesCut]
  | succ b ih =>
      cases blocks <;> simp [reachesCut, ih]

/-- Scan the retained source segment, stopping on the first matching Action.
Bounds validation inspects at most the first `b` list cells. Lookup skips
the prefix and walks at most `b - a` blocks without materializing a slice
or an event list. -/
@[no_expose]
def query (pool : Pool) (blocks : List AcceptedOccurrence) (a b : Nat) (key : Hash32) :
    IntervalResult pool blocks a b key :=
  if bounds : a ≤ b ∧ reachesCut b blocks = true then
    match found : scan pool key a (b - a) (blocks.drop a) with
    | none => .absent ⟨bounds.1, (reachesCut_iff b blocks).mp bounds.2, by
        intro index occurrence lower upper atBlock
        have offset : a + (index - a) = index := by omega
        exact scan_none found (index := index - a) (by omega)
          (by simpa only [List.getElem?_drop, offset] using atBlock)⟩
    | some hit =>
        let origin := scan_some found
        .present ⟨hit.index, hit.occurrence, hit.event, origin.1, by omega,
          by simpa only [List.getElem?_drop, Nat.add_sub_of_le origin.1] using origin.2.2.1,
          origin.2.2.2.1, origin.2.2.2.2⟩
  else .invalidBounds

theorem query_invalid_iff {pool blocks a b key} :
    query pool blocks a b key = .invalidBounds ↔ ¬ (a ≤ b ∧ b ≤ blocks.length) := by
  rw [← reachesCut_iff b blocks]
  unfold query
  split
  · rename_i bounds
    simp only [bounds]
    split <;> simp
  · rename_i invalid
    simp [invalid]

/-- Recheck raw request metadata against this exact retained sequence. -/
def recheckCertificate (blocks : List AcceptedOccurrence) (request : IntervalRequest) :
    Option (Certificate request.pool blocks request.a request.b request.key) :=
  match query request.pool blocks request.a request.b request.key with
  | .absent cert => some cert
  | .present _ | .invalidBounds => none

/-- Untrusted halves may be combined only when they describe adjacent ordered
intervals for the same pool and key. The joined interval is rescanned once
on the chosen source: no claims about either input history are trusted. -/
def recheckJoin (blocks : List AcceptedOccurrence) (left right : IntervalRequest) :
    Option (Certificate left.pool blocks left.a right.b left.key) :=
  if left.b = right.a ∧ left.a ≤ left.b ∧ right.a ≤ right.b ∧
      left.pool = right.pool ∧ left.key = right.key then
    recheckCertificate blocks ⟨left.pool, left.a, right.b, left.key⟩
  else none

end Zcash.Chain.Historical.Witness
