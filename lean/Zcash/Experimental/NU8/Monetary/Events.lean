module

public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Chain.Historical.Monetary.Shielded
import Zcash.Transaction.Supported.LocalityProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Experimental.NU8.Acceptance (State Scope Transition)
open Zcash.Experimental.NU8.ShieldedState (Events Bundle Field Site)

def statePool : ShieldedPool → ShieldedState.Pool
  | .sapling => .sapling
  | .orchard => .orchard
  | .ironwood => .ironwood

def notePool (p : ShieldedPool) (s : State) : Zcash.Validation.Historical.NotePoolState :=
  (statePool p).parent s.asState

def poolBalance (p : ShieldedPool) (s : State) : Int := (notePool p s).valueBalance

def leafCount (p : ShieldedPool) (s : State) : Nat := (notePool p s).current.leafCount

def nullifiers (p : ShieldedPool) (s : State) := (notePool p s).nullifiers

def inputWords (p : ShieldedPool) (e : Events) : List Hash32 :=
  ((e.bundle (statePool p)).toList.flatMap Bundle.nullifiers).map Field.value

def outputWords (p : ShieldedPool) (e : Events) : List Hash32 :=
  ((e.bundle (statePool p)).toList.flatMap Bundle.commitments).map Field.value

theorem inputWords_stream (p : ShieldedPool) (es : List Events) :
    es.flatMap (inputWords p) = ShieldedState.Inventory.keys (statePool p) es := by
  unfold inputWords
  simp [ShieldedState.Inventory.keys, ShieldedState.nullifiers, ShieldedState.sites,
    List.map_flatMap, List.map_map, Function.comp_def]

theorem outputWords_stream (p : ShieldedPool) (es : List Events) :
    es.flatMap (outputWords p) = (ShieldedState.commitments (statePool p) es).map (·.field.value) := by
  unfold outputWords
  simp [ShieldedState.commitments, ShieldedState.sites, List.map_flatMap, List.map_map, Function.comp_def]

def eventValues (p : ShieldedPool) (e : Events) (spent made : List Nat) : PoolValues :=
  ⟨(inputWords p e).zip spent, (outputWords p e).zip made⟩

theorem eventValues_readback {p e spent made}
    (spends : (inputWords p e).length = spent.length)
    (outputs : (outputWords p e).length = made.length)
    (net : e.balance (statePool p) = (spent.map Int.ofNat).sum - (made.map Int.ofNat).sum) :
    (eventValues p e spent made).Readback (inputWords p e) (outputWords p e) (e.balance (statePool p)) := by
  refine ⟨(exactZip spends).1, (exactZip outputs).1, ?_⟩
  simpa only [eventValues, PoolValues.net, PoolValues.spendValue, PoolValues.outputValue,
    exactZip_values spends, exactZip_values outputs] using net

theorem fieldStream_at {α : Type} {xs : List α} {offset start value fields}
    (read : ShieldedState.FieldStream xs offset start value fields)
    {i : Nat} {f : Field} (hit : fields[i]? = some f) :
    ∃ x, xs[i]? = some x ∧ f = ShieldedState.fieldAt i (start x) offset (value x) := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  rw [read.1] at within
  let x := xs[i]
  have atX : xs[i]? = some x := List.getElem?_eq_getElem within
  exact ⟨x, atX, Option.some.inj (hit.symm.trans (read.2 i x atX))⟩

theorem absent_readback {p e} (noneAt : e.bundle (statePool p) = none) :
    PoolValues.empty.Readback (inputWords p e) (outputWords p e) (e.balance (statePool p)) := by
  simpa [inputWords, outputWords, Events.balance, noneAt] using
    (show PoolValues.empty.Readback [] [] 0 from ⟨rfl, rfl, rfl⟩)

/-- Aggregate the original event rows by their transaction indices. -/
def valuesFrom (f : Nat → PoolValues) (i : Nat) : List Events → List PoolValues
  | [] => []
  | _ :: es => f i :: valuesFrom f (i + 1) es

theorem valuesFrom_readback {p f es i}
    (read : ∀ j e, es[j]? = some e →
      (f (i + j)).Readback (inputWords p e) (outputWords p e) (e.balance (statePool p))) :
    (PoolValues.concat (valuesFrom f i es)).Readback (es.flatMap (inputWords p))
      (es.flatMap (outputWords p)) (es.map (·.balance (statePool p))).sum := by
  apply PoolValues.concat_readback
  induction es generalizing i with
  | nil => exact .nil
  | cons e es ih =>
    refine .cons (by simpa using read 0 e rfl) (ih ?_)
    intro j e atE
    simpa only [show i + 1 + j = i + (j + 1) by omega] using read (j + 1) e atE

/-- Existing historical accounting resources; creation positions are assigned
from the installed parent, not from either proof provider. -/
def batch (s : State) (creator : Hash32) (rows : ShieldedPool → PoolValues)
    (origins : ShieldedPool → Hash32 → Option Occurrence) : Batch :=
  let part := fun p => (rows p).batch p creator (leafCount p s) (origins p)
  (part .sapling).append ((part .orchard).append (part .ironwood))

private theorem spends_sum (xs : List (Hash32 × Nat)) (p k : ShieldedPool) (origin : Hash32 → Option Occurrence) :
    ((xs.map (fun x => (⟨p, x.1, x.2, if x.2 = 0 then none else origin x.1⟩ : Spend).amount k)).sum : Int) =
      if p = k then (xs.map (fun x => (x.2 : Int))).sum else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases same : p = k <;> simp [same, Spend.amount, Function.comp_def]

private theorem outputs_sum (xs : List (Hash32 × Nat)) (p k : ShieldedPool) (creator : Hash32) (start : Nat) :
    ((((xs.mapIdx fun i x => (⟨⟨p, creator, start + i⟩, x.1, x.2⟩ : Note)).map (Note.amount k)).sum : Nat) : Int) =
      if p = k then (xs.map (fun x => (x.2 : Int))).sum else 0 := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    have shift : (fun i (x : Hash32 × Nat) => (⟨⟨p, creator, start + (i + 1)⟩, x.1, x.2⟩ : Note)) =
        fun i x => ⟨⟨p, creator, (start + 1) + i⟩, x.1, x.2⟩ := by
      funext i x; congr 2; omega
    simp only [List.mapIdx_cons, Nat.add_zero, shift, List.map_cons, List.sum_cons, Int.natCast_add, ih]
    by_cases same : p = k <;> simp [Note.amount, same]

theorem batch_delta (s : State) (creator : Hash32) (rows : ShieldedPool → PoolValues)
    (origins : ShieldedPool → Hash32 → Option Occurrence) (p : ShieldedPool) :
    (batch s creator rows origins).delta p = -(rows p).net := by
  unfold batch Batch.append Batch.delta PoolValues.batch
  simp only [List.map_append, List.sum_append, Int.natCast_add, List.map_map, Function.comp_def]
  simp only [spends_sum, outputs_sum]
  cases p <;> simp [PoolValues.net, PoolValues.outputValue, PoolValues.spendValue]

theorem installed_balance {m q after build c w r a trees mmr}
    (step : Transition m q after build c w r a trees mmr) (p : ShieldedPool) :
    poolBalance p after = poolBalance p q.before - (w.effects.rows.map (·.balance (statePool p))).sum := by
  cases p
  · exact step.writes.pools.balances .sapling
  · exact step.writes.pools.balances .orchard
  · exact step.writes.pools.balances .ironwood

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical

/-- The legacy effects selected by the enclosing block decoder. Narrowing its
source window for coin resolution changes no shielded effect, flag or span. -/
def legacyBody : ActionAuthorization.TxView → Fees.LegacyBody
  | .v5 v => .v5 (V5Projection.fields v)
  | .v6 v => .v6 (V6Projection.fields (v.replaceSource (Block.Wire.Tx.old (.v6 v)).source))

theorem old_frame_body {params i} {v : ActionAuthorization.TxView} {f : Coins.Frame} {b : Fees.LegacyBody}
    (wire : v.Wire) (src : Coins.Original params ⟨i,(Block.Wire.Tx.old v.supported).source,.all⟩ f)
    (body : f.body = .old b) : b = legacyBody v := by
  rcases src with old | ⟨_,_,_,rfl⟩
  · cases v with
    | v5 v =>
      have wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next := wire
      have advance := wire.advances
      have frame : v.cursor.Replacement v.next {v.cursor with limit := v.next.position} :=
        ⟨⟨advance.position_le,Nat.le_trans advance.2.2.2.2 advance.1.2⟩,rfl,Nat.le_refl _,fun _ _ _ => rfl⟩
      let cursor := (Block.Wire.Tx.old (.v5 v)).source
      have cursorEq : cursor = {v.cursor with limit := v.next.position} := by
        change Cursor.mk v.cursor.bytes v.span.start v.span.stop = _
        rw [wire.2.1]
        rfl
      have bounded : Zcash.Transaction.V5.ViewWireSpec cursor (v.replaceSource cursor)
          {cursor with position := cursor.limit} := by
        rw [cursorEq]
        exact wire.replace_source frame
      cases old with
      | v5 other _ _ _ _ _ _ source =>
        cases (Zcash.Transaction.V5.ViewWireSpec.unique bounded source.1).1
        exact (Coins.Body.old.inj body).symm
      | v6 _ _ _ _ _ _ _ earlier _ => exact (earlier ⟨_,bounded⟩).elim
    | v6 v =>
      have wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next := wire
      have advance := wire.advances
      have frame : v.cursor.Replacement v.next {v.cursor with limit := v.next.position} :=
        ⟨⟨advance.position_le,Nat.le_trans advance.2.2.2.2 advance.1.2⟩,rfl,Nat.le_refl _,fun _ _ _ => rfl⟩
      let cursor := (Block.Wire.Tx.old (.v6 v)).source
      have cursorEq : cursor = {v.cursor with limit := v.next.position} := by
        change Cursor.mk v.cursor.bytes v.span.start v.span.stop = _
        rw [wire.2.1]
        rfl
      have bounded : Zcash.Transaction.V6.ViewWireSpec cursor (v.replaceSource cursor)
          {cursor with position := cursor.limit} := by
        rw [cursorEq]
        exact wire.replace_source frame
      cases old with
      | v5 other _ _ _ _ _ _ source =>
        have five := (Zcash.Transaction.Supported.decodePrefix_view_iff cursor (.v5 other) _).mpr source.1
        have six := (Zcash.Transaction.Supported.decodePrefix_view_iff cursor (.v6 (v.replaceSource cursor)) _).mpr bounded
        cases Except.ok.inj (five.symm.trans six)
      | v6 other _ _ _ _ _ _ _ source =>
        cases (Zcash.Transaction.V6.ViewWireSpec.unique bounded source.1).1
        exact (Coins.Body.old.inj body).symm
  · cases body

theorem legacy_frame_of_transition {m q after build c w r a trees mmr} {i : Nat}
    {v : ActionAuthorization.TxView} {resolved : Coins.Resolved} {b : Fees.LegacyBody}
    (step : Transition m q after build c w r a trees mmr)
    (hit : c.prepared.block.view.transactions[i]? = some (Block.Wire.Tx.old v.supported))
    (atRow : c.prepared.proposal.rows[i]? = some resolved) (body : resolved.frame.body = .old b) :
    b = legacyBody v := by
  obtain ⟨br, actual, _, _, _, found, _, _, ordinal, source, _, _, original, _, _⟩ :=
    step.shielded.original i (.old v.supported) hit
  cases Option.some.inj (found.symm.trans atRow)
  have origin : Coins.Original c.prepared.request.parameters ⟨i,(Block.Wire.Tx.old v.supported).source,.all⟩
      resolved.frame := by
    simpa [Block.Resolver.occurrence, ordinal, source] using original
  exact old_frame_body (Acceptance.MixedShielded.original_old_wire step.economic.ready.policy hit) origin body

end Zcash.Experimental.NU8.Monetary
