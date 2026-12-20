module

public import Zcash.Experimental.NU8.ShieldedState.EventExec
public import Zcash.Experimental.NU8.Coins.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Transaction.V7 Zcash.Pools

private theorem stream {α : Type} (xs : List α) (offset : Nat)
    (start : α → Nat) (value : α → Hash32) :
    FieldStream xs offset start value
      (xs.zipIdx.map fun (x,i) => fieldAt i (start x) offset (value x)) := by
  constructor
  · simp
  · intro i x h
    simp [List.getElem?_map, List.getElem?_zipIdx, h]

private theorem sapling_fields (s o) : SaplingReadback s o
    ⟨0,none,(saplingFields s o).1,(saplingFields s o).2⟩ := by
  exact ⟨stream s 32 _ _,stream o 32 _ _⟩

private theorem action_fields (a) : ActionReadback a
    ⟨0,none,(actionFields a).1,(actionFields a).2⟩ := by
  exact ⟨stream a 32 _ _,stream a 96 _ _⟩

theorem events_readback (r : Coins.Resolved) : EventReadback r (events r) := by
  cases h : r.frame.body with
  | old b =>
    cases b with
    | v5 b =>
      simp only [EventReadback,events,h,Coins.Frame.version,Coins.Frame.coinbase, true_and]
      constructor
      · cases hb : b.sapling.balance with
        | none => simp [oldSapling,OldSaplingReadback,hb]
        | some a =>
          cases a
          simp [oldSapling,OldSaplingReadback,hb,SaplingReadback,saplingFields,stream]
      · constructor
        · cases ht : b.orchard.tail with
          | none => simp [oldAction,OldActionReadback,ht]
          | some t => simp [oldAction,OldActionReadback,ht,ActionReadback,actionFields,stream]
        · trivial
    | v6 b =>
      simp only [EventReadback,events,h,Coins.Frame.version,Coins.Frame.coinbase, true_and]
      constructor
      · cases hb : b.sapling.balance with
        | none => simp [oldSapling,OldSaplingReadback,hb]
        | some a =>
          cases a
          simp [oldSapling,OldSaplingReadback,hb,SaplingReadback,saplingFields,stream]
      · constructor
        · cases ht : b.orchard.tail <;>
            simp [oldAction,OldActionReadback,ht,ActionReadback,actionFields,stream]
        · cases ht : b.ironwood.tail <;>
            simp [oldAction,OldActionReadback,ht,ActionReadback,actionFields,stream]
  | modern v roots =>
    simp only [EventReadback,events,h,Coins.Frame.version,Coins.Frame.coinbase, true_and]
    constructor
    · cases hs : v.shielded.sapling with
      | none => simp [modernSapling,ModernSaplingReadback,hs]
      | some s => simp [modernSapling,ModernSaplingReadback,hs,SaplingReadback,saplingFields,stream]
    · constructor
      · cases ht : v.shielded.orchard <;>
          simp [modernAction,ModernActionReadback,ht,ActionReadback,actionFields,stream]
      · cases ht : v.shielded.ironwood <;>
          simp [modernAction,ModernActionReadback,ht,ActionReadback,actionFields,stream]

theorem events_index (rs : List Coins.Resolved) {i : Nat} {r : Coins.Resolved}
    (h : rs[i]? = some r) : (rs.map events)[i]? = some (events r) ∧
      EventReadback r (events r) := by
  exact ⟨by simp [List.getElem?_map,h],events_readback r⟩

theorem events_coverage (rs : List Coins.Resolved) :
    (rs.map events).length = rs.length ∧
    ∀ (i : Nat) r, rs[i]? = some r → (rs.map events)[i]? = some (events r) ∧
      EventReadback r (events r) := by
  exact ⟨by simp,fun _ _ h => events_index rs h⟩

open Zcash.Accounting.PoolEffects

def poolDelta (p : Pool) (d : Deltas) : Int :=
  match p with
  | .sapling => d.sapling
  | .orchard => d.orchard
  | .ironwood => d.ironwood

/-- Each resolved economic row uses exactly the projected source balance. -/
theorem economic_balance {co r detail flows}
    (read : Coins.EconomicReadback co r detail flows) (p : Pool) :
    (events r).balance p = - poolDelta p flows.deltas := by
  cases body : r.frame.body with
  | old b =>
    cases detail with
    | modern => simp [Coins.EconomicReadback,body] at read
    | old l =>
      simp only [Coins.EconomicReadback,body] at read
      obtain ⟨ps,_,_,_,_,flow,eq,_⟩ := read
      rw [eq,flow]
      cases b with
      | v5 b =>
        cases hs : b.sapling.balance <;> cases ho : b.orchard.tail <;> cases p <;>
          simp [events,body,Events.balance,Events.bundle,oldSapling,oldAction,
            Fees.LegacyBody.flows,Fees.LegacyBody.sapling,Fees.LegacyBody.orchard,
            Fees.LegacyBody.ironwood,Validation.Historical.V5Projection.Body.saplingBalance,
            Validation.Historical.V5Projection.Body.orchardBundle, poolDelta,
            Contributions.deltas,Coordinates.map,Flow.ofBalance_delta,hs,ho]
      | v6 b =>
        cases hs : b.sapling.balance <;> cases ho : b.orchard.tail <;>
          cases hi : b.ironwood.tail <;> cases p <;>
          simp [events,body,Events.balance,Events.bundle,oldSapling,oldAction,
            Fees.LegacyBody.flows,Fees.LegacyBody.sapling,Fees.LegacyBody.orchard,
            Fees.LegacyBody.ironwood,Validation.Historical.V6Projection.Body.saplingBalance,
            Validation.Historical.V6Projection.Body.orchardBundle,
            Validation.Historical.V6Projection.Body.ironwoodBundle,
            Validation.Historical.V6Projection.Body.componentBundle,poolDelta,
            Contributions.deltas,Coordinates.map,Flow.ofBalance_delta,hs,ho,hi]
  | modern v roots =>
    cases detail with
    | old => simp [Coins.EconomicReadback,body] at read
    | modern e q cb =>
      simp only [Coins.EconomicReadback,body] at read
      obtain ⟨rfl,rfl,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := read
      cases hs : v.shielded.sapling <;> cases ho : v.shielded.orchard <;>
        cases hi : v.shielded.ironwood <;> cases p <;>
        simp [events,body,Events.balance,Events.bundle,modernSapling,modernAction,
          Fees.flows7,Fees.ownedBalance,poolDelta,Contributions.deltas,Coordinates.map,
          Flow.ofBalance_delta,hs,ho,hi]

/-- ZIP 219 is retained from the same economic readback, not reselected by
the event consumer. -/
theorem economic_zip219 {co r d f}
    (read : Coins.EconomicReadback co r d f) :
    match r.frame.body with
    | .old b => Zip219.Permitted true (Coins.legacyFacts b)
    | .modern v _ => Zip219.Permitted true (Fees.saplingFacts v.shielded) := by
  cases body : r.frame.body with
  | old b =>
    cases d <;> simp only [Coins.EconomicReadback,body] at read
    simpa [body] using read.choose_spec.2.2.2.2.2.2
  | modern v roots =>
    cases d <;> simp only [Coins.EconomicReadback,body] at read
    obtain ⟨_,rfl,_,_,_,_,_,_,zip,_⟩ := read
    simpa [body] using zip

theorem modern_linked_balance {co r d f v roots}
    (body : r.frame.body = .modern v roots)
    (read : Coins.EconomicReadback co r d f) :
    (events r).balance .sapling = Fees.delta v.envelope 2 ∧
    (events r).balance .orchard = Fees.delta v.envelope 3 ∧
    (events r).balance .ironwood = Fees.delta v.envelope 4 := by
  have a := economic_balance read .sapling
  have b := economic_balance read .orchard
  have c := economic_balance read .ironwood
  cases d with
  | old => simp [Coins.EconomicReadback,body] at read
  | modern e q cb =>
    simp only [Coins.EconomicReadback,body] at read
    obtain ⟨rfl,rfl,_,_,_,_,_,linked,_,_,_,_,_,_,_,rfl⟩ := read
    simp only [Fees.Linked7] at linked
    simp [poolDelta,Contributions.deltas,Coordinates.map,Fees.flows7,
      Flow.ofBalance_delta] at a b c
    exact ⟨a.trans linked.2.1,b.trans linked.2.2.1,c.trans linked.2.2.2⟩

theorem economic_event_index {co rs es} (rows : Coins.EconomicRows co rs es)
    {j : Nat} {r : Coins.Resolved} (atRow : rs[j]? = some r) :
    ∃ e, es[j]? = some e ∧ e.resolved = r ∧
      (rs.map events)[j]? = some (events r) ∧ EventReadback r (events r) ∧
      (∀ p, (events r).balance p = - poolDelta p e.flows.deltas) ∧
      (match r.frame.body with
       | .old b => Zip219.Permitted true (Coins.legacyFacts b)
       | .modern v _ => Zip219.Permitted true (Fees.saplingFacts v.shielded)) := by
  obtain ⟨e,found,same,read⟩ := rows.index atRow
  exact ⟨e,found,same,(events_index rs atRow).1,events_readback r,
    economic_balance read,economic_zip219 read⟩

/-- Each checked intermediate remains in the source range; the final equality
does not replace or weaken those per-step checks. -/
theorem economic_steps_balance {co rs es before after}
    (rows : Coins.EconomicRows co rs es)
    (steps : Coins.EconomicPoolSteps co before es after) (p : Pool) :
    poolDelta p after = poolDelta p before - ((rs.map events).map (fun e => e.balance p)).sum := by
  induction rows generalizing before after with
  | nil =>
    cases steps
    simp
  | @cons r rs x xs same read _ _ tail ih =>
    cases steps with
    | next range rest =>
      have one := economic_balance read p
      have more := ih rest
      simp only [List.map_cons, List.sum_cons]
      have add : poolDelta p (before.add x.flows.deltas) =
          poolDelta p before + poolDelta p x.flows.deltas := by
        cases p <;> rfl
      rw [add] at more
      omega

/-- Consumer signature: the exact source range stages remain available along
with the aggregate balance formula for all three pools. -/
theorem economic_steps_exact {co rs es before after}
    (rows : Coins.EconomicRows co rs es)
    (steps : Coins.EconomicPoolSteps co before es after) :
    Coins.EconomicPoolSteps co before es after ∧
      ∀ p, poolDelta p after = poolDelta p before -
        ((rs.map events).map (fun e => e.balance p)).sum :=
  ⟨steps, economic_steps_balance rows steps⟩

/-- At every original resolver occurrence, the event row is indexed at the same
position and retains the exact original-frame witness. -/
theorem original_event_index {co h src parent start seen t xs rs out}
    (walk : Coins.Walk co h src parent start seen t xs rs out)
    {j : Nat} {x : Coins.Occurrence} (found : xs[j]? = some x) :
    ∃ r, rs[j]? = some r ∧ (rs.map events)[j]? = some (events r) ∧
      x.ordinal = start + j ∧ src x r.frame ∧ EventReadback r (events r) := by
  obtain ⟨r,idx,ord,source,_⟩ := walk.coverage.2 j x found
  exact ⟨r,idx,(events_index rs idx).1,ord,source,events_readback r⟩

end Zcash.Experimental.NU8.ShieldedState
