module

public import Zcash.Experimental.NU8.Monetary.Events
public import Zcash.Experimental.NU8.Acceptance.SaplingInputsCircuit
public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Coverage
public import Zcash.Chain.Historical.Monetary.OpeningMatch

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Validation.Historical.SaplingAuthorization (Witnesses)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs PublicInputs ActionRelation)
open Acceptance (Transition)
open ShieldedState (Bundle Field Events)

/-- The selected witness values are always paired with their original wire
fields. This relation includes output-only and disabled bundles. -/
structure SaplingOpened (b : Bundle) (ws : Witnesses) : Prop where
  spendCount : b.nullifiers.length = ws.spends.length
  outputCount : b.commitments.length = ws.outputs.length
  spends : ∀ {i : Nat} {f : Field}, b.nullifiers[i]? = some f →
    ∃ (input : Zcash.Pools.Sapling.Statement.SpendInputs) (w : Zcash.Pools.Sapling.Statement.SpendWitness),
      ws.spends[i]? = some w ∧
      Zcash.Pools.Sapling.Statement.SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group
        Zcash.Pools.Sapling.Statement.Concrete.primitives input w ∧
      (b.anchor.bind (Zcash.Pools.Sapling.Statement.decodeBase ∘ Prod.fst)) = some input.anchor ∧
      f.value = (Zcash.Pools.Sapling.Statement.Concrete.derive w).nullifier
  outputs : ∀ {i : Nat} {f : Field}, b.commitments[i]? = some f →
    ∃ (input : Zcash.Pools.Sapling.Statement.OutputInputs) (w : Zcash.Pools.Sapling.Statement.OutputWitness),
      ws.outputs[i]? = some w ∧
      Zcash.Pools.Sapling.Statement.OutputMeaning Zcash.Pools.Sapling.Statement.Coordinates.group
        Zcash.Pools.Sapling.Statement.Concrete.primitives input w ∧
      Zcash.Pools.Sapling.Statement.decodeBase f.value = some input.cmu
  net : b.balance = ws.net

/-- Full physical Action effects and the three effective control bits of
their accepted public-input rows. Disabled effects still occupy a slot. -/
structure ActionWire where
  actions : List Zcash.Pools.Orchard.WireV5.Action.View
  spend : Bool
  output : Bool
  restricted : Bool

def ActionWire.old (ironwood : Bool) (v : Zcash.Pools.Orchard.WireV5.View) : Option ActionWire :=
  v.tail.map fun t =>
    ⟨v.actions, Zcash.Validation.Historical.V6Projection.Body.enableSpends t.flags,
      Zcash.Validation.Historical.V6Projection.Body.enableOutputs t.flags,
      if ironwood then !Zcash.Validation.Historical.V6Projection.Body.enableCrossAddress t.flags else true⟩

def ActionWire.modern (pool : Zcash.Transaction.V7.Shielded.Pool)
    (v : Option (Zcash.Transaction.V7.Shielded.Owned Zcash.Transaction.V7.Shielded.Protocol.View)) : Option ActionWire :=
  v.bind fun s => s.body.effects.flags.map fun flags =>
    ⟨s.body.effects.actions, Zcash.Transaction.V7.Shielded.Protocol.enableSpends flags,
      Zcash.Transaction.V7.Shielded.Protocol.enableOutputs flags,
      Authorization.Shielded.Ironwood.restriction pool flags⟩

def actionWire (r : Coins.Resolved) (ironwood : Bool) : Option ActionWire :=
  match r.frame.body with
  | .old (.v5 b) => if ironwood then none else ActionWire.old false b.orchard
  | .old (.v6 b) => if ironwood then ActionWire.old true b.ironwood else ActionWire.old false b.orchard
  | .modern v _ => if ironwood then ActionWire.modern .ironwood v.shielded.ironwood
    else ActionWire.modern .orchard v.shielded.orchard

/-- One revision-selected auxiliary witness per Action. The full logical
public row (including cv, rk and all control flags) is the very row of the
accepted aggregate, not a row reconstructed from nullifier/cmx alone. -/
structure ActionOpened (p : Primitives) (b : Bundle) (wire : ActionWire) (ws : List AuxiliaryInputs) : Prop where
  spendCount : b.nullifiers.length = ws.length
  outputCount : b.commitments.length = ws.length
  selected : ∃ inputs, Zcash.Pools.Orchard.Statement.OrderedActions
      (ActionRelation Zcash.Primitives.Pallas.group p .postNu63) inputs ws ∧
    ∀ {i : Nat} {f : Field}, b.nullifiers[i]? = some f →
      ∃ (output : Field) (effect : Zcash.Pools.Orchard.WireV5.Action.View) (input : PublicInputs) (w : AuxiliaryInputs),
        b.commitments[i]? = some output ∧ wire.actions[i]? = some effect ∧ inputs[i]? = some input ∧ ws[i]? = some w ∧
        ActionRelation Zcash.Primitives.Pallas.group p .postNu63 input w ∧
        (b.anchor.bind (Zcash.Pools.Orchard.Statement.decodeBase ∘ Prod.fst)) = some input.anchor ∧
        Zcash.Pools.Orchard.Statement.decodeBase f.value = some input.nullifier ∧
        Zcash.Pools.Orchard.Statement.decodeBase output.value = some input.cmx ∧
        Zcash.Pools.Orchard.Statement.Point.Decodes effect.cv input.cv ∧
        Zcash.Pools.Orchard.Statement.Point.Decodes effect.rk input.rk ∧
        input.enableSpends = wire.spend ∧ input.enableOutputs = wire.output ∧
        input.disableCrossAddress = some wire.restricted
  net : b.balance = Zcash.Pools.Orchard.Statement.totalNet ws

theorem ActionOpened.disabled {p b wire ws} (opened : ActionOpened p b wire ws)
    {i : Nat} {f : Field} (hit : b.nullifiers[i]? = some f) :
    ∃ aux, ws[i]? = some aux ∧
      (wire.spend = false → aux.oldValue = 0) ∧ (wire.output = false → aux.newValue = 0) := by
  obtain ⟨_, _, atRow⟩ := opened.selected
  obtain ⟨_, _, _, aux, _, _, _, atWitness, relation, _, _, _, _, _, spend, output, _⟩ := atRow hit
  exact ⟨aux, atWitness, fun disabled => relation.oldValue_of_disabled (spend.trans disabled),
    fun disabled => relation.newValue_of_disabled (output.trans disabled)⟩

/-- Raw choices can be fixed on all original keys, including absent proof
jobs. Certification is required only when that original edge is accepted. -/
structure ChosenOpenings where
  sapling : Option Witnesses
  orchard : Option (List AuxiliaryInputs)
  ironwood : Option (List AuxiliaryInputs)

/-- A certified selection for one original resolved transaction. -/
structure TxOpening (r : Coins.Resolved) (p : Primitives) extends ChosenOpenings where
  saplingValid : match (ShieldedState.events r).sapling, sapling with
    | none, none => True
    | some b, some ws => SaplingOpened b ws
    | _, _ => False
  orchardValid : match (ShieldedState.events r).orchard, orchard with
    | none, none => True
    | some b, some ws => ∃ wire, actionWire r false = some wire ∧ ActionOpened p b wire ws
    | _, _ => False
  ironwoodValid : match (ShieldedState.events r).ironwood, ironwood with
    | none, none => True
    | some b, some ws => ∃ wire, actionWire r true = some wire ∧ ActionOpened p b wire ws
    | _, _ => False

structure OpeningFamily (p : Primitives) (rows : List Coins.Resolved) where
  selected : ∀ (i : Nat), (r : Coins.Resolved) → rows[i]? = some r → TxOpening r p

private theorem action_net (ws : List AuxiliaryInputs) : Zcash.Pools.Orchard.Statement.totalNet ws =
    (ws.map fun x => (x.oldValue.toNat : Int)).sum - (ws.map fun x => (x.newValue.toNat : Int)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (w.oldValue.toNat : Int) - w.newValue.toNat + Zcash.Pools.Orchard.Statement.totalNet ws = _
    simp only [List.map_cons, List.sum_cons, ih]
    omega

def ChosenOpenings.values (opening : ChosenOpenings) (e : Events) : ShieldedPool → PoolValues
  | .sapling => opening.sapling.elim PoolValues.empty fun ws => eventValues .sapling e
      (ws.spends.map (·.value.toNat)) (ws.outputs.map (·.value.toNat))
  | .orchard => opening.orchard.elim PoolValues.empty fun ws => eventValues .orchard e
      (ws.map (·.oldValue.toNat)) (ws.map (·.newValue.toNat))
  | .ironwood => opening.ironwood.elim PoolValues.empty fun ws => eventValues .ironwood e
      (ws.map (·.oldValue.toNat)) (ws.map (·.newValue.toNat))

def TxOpening.values {r p} (opening : TxOpening r p) (pool : ShieldedPool) : PoolValues :=
  opening.toChosenOpenings.values (ShieldedState.events r) pool

theorem TxOpening.readback {r p} (opening : TxOpening r p) (pool : ShieldedPool) :
    (opening.values pool).Readback (inputWords pool (ShieldedState.events r))
      (outputWords pool (ShieldedState.events r)) ((ShieldedState.events r).balance (statePool pool)) := by
  cases pool with
  | sapling =>
    have checked := opening.saplingValid
    cases a : (ShieldedState.events r).sapling <;> cases b : opening.sapling <;> simp only [a,b] at checked
    · simpa only [values,ChosenOpenings.values,b,Option.elim_none] using absent_readback (p := .sapling) a
    · simp only [values,ChosenOpenings.values,b,Option.elim_some]
      apply eventValues_readback
      · simpa [inputWords,statePool,Events.bundle,a] using checked.spendCount
      · simpa [outputWords,statePool,Events.bundle,a] using checked.outputCount
      · simpa [Events.balance,statePool,Events.bundle,a,Witnesses.net,
          Zcash.Pools.Sapling.Statement.totalNet, Zcash.Pools.Sapling.Statement.spendValues,
          Zcash.Pools.Sapling.Statement.outputValues, List.map_map, Function.comp_def] using checked.net
  | orchard =>
    have checked := opening.orchardValid
    cases a : (ShieldedState.events r).orchard <;> cases b : opening.orchard <;> simp only [a,b] at checked
    · simpa only [values,ChosenOpenings.values,b,Option.elim_none] using absent_readback (p := .orchard) a
    · obtain ⟨_, _, checked⟩ := checked
      simp only [values,ChosenOpenings.values,b,Option.elim_some]
      apply eventValues_readback
      · simpa [inputWords,statePool,Events.bundle,a] using checked.spendCount
      · simpa [outputWords,statePool,Events.bundle,a] using checked.outputCount
      · simpa [Events.balance,statePool,Events.bundle,a,action_net,List.map_map,Function.comp_def] using checked.net
  | ironwood =>
    have checked := opening.ironwoodValid
    cases a : (ShieldedState.events r).ironwood <;> cases b : opening.ironwood <;> simp only [a,b] at checked
    · simpa only [values,ChosenOpenings.values,b,Option.elim_none] using absent_readback (p := .ironwood) a
    · obtain ⟨_, _, checked⟩ := checked
      simp only [values,ChosenOpenings.values,b,Option.elim_some]
      apply eventValues_readback
      · simpa [inputWords,statePool,Events.bundle,a] using checked.spendCount
      · simpa [outputWords,statePool,Events.bundle,a] using checked.outputCount
      · simpa [Events.balance,statePool,Events.bundle,a,action_net,List.map_map,Function.comp_def] using checked.net

def OpeningFamily.values {p rs} (f : OpeningFamily p rs) (pool : ShieldedPool) (i : Nat) : PoolValues :=
  match h : rs[i]? with
  | none => .empty
  | some r => (f.selected i r h).values pool

def OpeningFamily.rows {p rs} (f : OpeningFamily p rs) (pool : ShieldedPool) : PoolValues :=
  PoolValues.concat (valuesFrom (f.values pool) 0 (rs.map ShieldedState.events))

theorem OpeningFamily.readback {p rs} (family : OpeningFamily p rs) (pool : ShieldedPool) :
    (family.rows pool).Readback ((rs.map ShieldedState.events).flatMap (inputWords pool))
      ((rs.map ShieldedState.events).flatMap (outputWords pool))
      ((rs.map ShieldedState.events).map (·.balance (statePool pool))).sum := by
  apply valuesFrom_readback
  intro i e found
  rw [List.getElem?_map] at found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  simp only [Nat.zero_add]
  unfold values
  split
  · rename_i absent
    rw [hr] at absent
    contradiction
  · rename_i actual atActual
    cases Option.some.inj (atActual.symm.trans hr)
    exact (family.selected i r hr).readback pool

theorem OpeningFamily.values_at {p rs} (f : OpeningFamily p rs) (pool : ShieldedPool)
    {i : Nat} {r : Coins.Resolved} (hit : rs[i]? = some r) :
    f.values pool i = (f.selected i r hit).values pool := by
  unfold values
  split
  · rename_i absent
    rw [hit] at absent
    contradiction
  · rename_i actual atActual
    cases Option.some.inj (atActual.symm.trans hit)
    rfl

theorem zip_at {α β} {xs : List α} {ys : List β} {i : Nat} {x : α} {y : β}
    (atX : xs[i]? = some x) (atY : ys[i]? = some y) : (xs.zip ys)[i]? = some (x,y) := by
  obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.mp atX
  obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.mp atY
  exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp⟩

private theorem concat_output_at {select : Nat → PoolValues} {keys : Events → List Hash32}
    {start : Nat} {es : List Events} {i j : Nat} {e : Events} {x : Hash32 × Nat}
    (sizes : ∀ k t, es[k]? = some t → (select (start + k)).outputs.length = (keys t).length)
    (atE : es[i]? = some e) (item : (select (start + i)).outputs[j]? = some x) :
    (PoolValues.concat (valuesFrom select start es)).outputs[((es.take i).flatMap keys).length + j]? = some x := by
  induction es generalizing start i with
  | nil => simp at atE
  | cons first tail ih =>
    cases i with
    | zero =>
      have hit : (select start).outputs[j]? = some x := by simpa using item
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add]
      change ((select start).outputs ++ (PoolValues.concat (valuesFrom select (start + 1) tail)).outputs)[j]? = some x
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    | succ i =>
      have eq : start + 1 + i = start + (i + 1) := by omega
      have tailHit := ih (start := start + 1) (i := i) (fun k t found => by
        simpa only [show start + 1 + k = start + (k + 1) by omega] using sizes (k + 1) t found)
        atE (eq.symm ▸ item)
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      change ((select start).outputs ++ (PoolValues.concat (valuesFrom select (start + 1) tail)).outputs)[(keys first).length +
        (((tail.take i).flatMap keys).length + j)]? = some x
      have headLen : (select start).outputs.length = (keys first).length := by simpa using sizes 0 first rfl
      rw [← headLen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact tailHit

theorem OpeningFamily.output_at {p rs} (f : OpeningFamily p rs) (pool : ShieldedPool)
    {i j : Nat} {r : Coins.Resolved} {x : Hash32 × Nat} (hit : rs[i]? = some r)
    (row : ((f.selected i r hit).values pool).outputs[j]? = some x) :
    (f.rows pool).outputs[(ShieldedState.commitments (statePool pool)
      ((rs.map ShieldedState.events).take i)).length + j]? = some x := by
  have indexed := concat_output_at (select := f.values pool) (keys := outputWords pool) (start := 0)
    (es := rs.map ShieldedState.events) (i := i) (j := j) (e := ShieldedState.events r)
    (fun k e atEvent => by
      rw [List.getElem?_map] at atEvent
      obtain ⟨actual, found, rfl⟩ := Option.map_eq_some_iff.mp atEvent
      rw [Nat.zero_add, f.values_at pool found]
      have exact := ((f.selected k actual found).readback pool).commitments_eq
      simpa only [List.length_map] using congrArg List.length exact)
    (ShieldedState.events_index rs hit).1 (by simpa only [Nat.zero_add, f.values_at pool hit] using row)
  rw [outputWords_stream, List.length_map] at indexed
  exact indexed

end Zcash.Experimental.NU8.Monetary
