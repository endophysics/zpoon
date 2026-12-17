module

public import Zcash.Validation.Historical.ActionAuthorizationSpec
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical.ShieldedEvents

open Zcash.Types Zcash.Primitives.Historical
open ActionAuthorization (Pool TxView)
open Zcash.Pools.Orchard.Historical (Action Bundle)

/-- Height identifies a positive-height block occurrence within the certified
prefix. The other coordinates are the original transaction and Action
ordinals, not identifiers derived from their payloads. -/
structure Event where
  pool : Pool
  height : Nat
  transactionIndex : Nat
  actionIndex : Nat
  action : Action
  deriving DecidableEq

def actionsFrom (pool : Pool) (height transactionIndex : Nat) : Nat → List Action → List Event
  | _, [] => []
  | index, action :: rest =>
      ⟨pool, height, transactionIndex, index, action⟩ ::
        actionsFrom pool height transactionIndex (index + 1) rest

def transactionEvents (pool : Pool) (height transactionIndex : Nat) (tx : Transaction) : List Event :=
  match pool.projected tx with
  | none => []
  | some bundle => actionsFrom pool height transactionIndex 0 bundle.actions

/-- Includes transaction zero. Neither flags, value balance, nor an MMR window
can filter this stream. -/
def blockEventsFrom (pool : Pool) (height : Nat) : Nat → List Transaction → List Event
  | _, [] => []
  | index, tx :: rest =>
      transactionEvents pool height index tx ++ blockEventsFrom pool height (index + 1) rest

def blockEvents (pool : Pool) (height : Nat) (block : Block) : List Event :=
  blockEventsFrom pool height 0 block.transactions

@[simp] theorem map_actionsFrom {α : Type} (f : Action → α) (pool : Pool)
    (height transactionIndex start : Nat) (actions : List Action) :
    (actionsFrom pool height transactionIndex start actions).map (fun event => f event.action) =
      actions.map f := by
  induction actions generalizing start with
  | nil => rfl
  | cons action rest ih => simp [actionsFrom, ih]

theorem map_blockEventsFrom {α : Type} (f : Action → α) (pool : Pool)
    (height start : Nat) (transactions : List Transaction) :
    (blockEventsFrom pool height start transactions).map (fun event => f event.action) =
      transactions.flatMap (fun tx => (pool.projected tx).elim [] (fun bundle => bundle.actions.map f)) := by
  induction transactions generalizing start with
  | nil => rfl
  | cons tx rest ih =>
      cases bundle : pool.projected tx <;> simp [blockEventsFrom, transactionEvents, bundle, ih]

theorem blockEvents_nullifiers (pool : Pool) (height : Nat) (block : Block) :
    (blockEvents pool height block).map (fun event => event.action.nullifier) =
      block.transactions.flatMap (fun tx => SourceOrchardNullifiers (pool.projected tx)) := by
  rw [blockEvents, map_blockEventsFrom]
  congr 1
  funext tx
  cases pool.projected tx <;> rfl

/-- The source capacity guard counts exactly the events of this pool. -/
theorem blockEventsFrom_count (pool : Pool) (height start initial : Nat)
    (transactions : List Transaction) :
    transactions.foldl (fun n tx => n + Zcash.Pools.Orchard.Historical.actionCount (pool.projected tx)) initial =
      initial + (blockEventsFrom pool height start transactions).length := by
  induction transactions generalizing start initial with
  | nil => simp [blockEventsFrom]
  | cons tx rest ih =>
      have count : (transactionEvents pool height start tx).length =
          Zcash.Pools.Orchard.Historical.actionCount (pool.projected tx) := by
        cases selected : pool.projected tx with
        | none => simp [transactionEvents, selected, Zcash.Pools.Orchard.Historical.actionCount]
        | some bundle =>
            have mapped := congrArg List.length (map_actionsFrom id pool height start 0 bundle.actions)
            simpa [transactionEvents, selected, Zcash.Pools.Orchard.Historical.actionCount] using mapped
      rw [List.foldl_cons, ih (start + 1), blockEventsFrom, List.length_append, count, Nat.add_assoc]

theorem blockEventsFrom_append (pool : Pool) (height start : Nat) (left right : List Transaction) :
    blockEventsFrom pool height start (left ++ right) =
      blockEventsFrom pool height start left ++ blockEventsFrom pool height (start + left.length) right := by
  induction left generalizing start with
  | nil => simp [blockEventsFrom]
  | cons tx rest ih =>
      simp only [List.cons_append, blockEventsFrom, ih, List.length_cons, List.append_assoc]
      rw [show start + 1 + rest.length = start + (rest.length + 1) by omega]

theorem actionsFrom_at (pool : Pool) (height transactionIndex start : Nat) (actions : List Action)
    (index : Nat) : (actionsFrom pool height transactionIndex start actions)[index]? =
      actions[index]?.map (fun action => ⟨pool, height, transactionIndex, start + index, action⟩) := by
  induction actions generalizing index start with
  | nil => simp [actionsFrom]
  | cons action rest ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [actionsFrom, List.getElem?_cons_succ, ih]
          rw [show start + 1 + index = start + (index + 1) by omega]

/-- The selected Action follows exactly those from the preceding transactions
in its own pool. Equality of commitment payloads does not identify positions. -/
theorem blockEventsFrom_selected (pool : Pool) (height start : Nat) (prior subsequent : List Transaction)
    {tx : Transaction} {bundle : Bundle} {index : Nat} {action : Action}
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    (blockEventsFrom pool height start (prior ++ tx :: subsequent))[
      (blockEventsFrom pool height start prior).length + index]? =
      some ⟨pool, height, start + prior.length, index, action⟩ := by
  rw [blockEventsFrom_append, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, blockEventsFrom, transactionEvents, selected]
  have within : index < (actionsFrom pool height (start + prior.length) 0 bundle.actions).length := by
    have atEvent := actionsFrom_at pool height (start + prior.length) 0 bundle.actions index
    rw [atAction] at atEvent
    exact (List.getElem?_eq_some_iff.mp atEvent).1
  rw [List.getElem?_append_left within, actionsFrom_at, atAction]
  simp

/-- Local position for the original transaction and Action ordinals. -/
theorem blockEvents_at (pool : Pool) (height : Nat) (block : Block)
    {transactionIndex index : Nat} {tx : Transaction} {bundle : Bundle} {action : Action}
    (atTx : block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    (blockEvents pool height block)[
      (blockEventsFrom pool height 0 (block.transactions.take transactionIndex)).length + index]? =
      some ⟨pool, height, transactionIndex, index, action⟩ := by
  obtain ⟨within, atTx⟩ := List.getElem?_eq_some_iff.mp atTx
  have split : block.transactions.take transactionIndex ++ tx ::
      block.transactions.drop (transactionIndex + 1) = block.transactions := by
    rw [← atTx, ← List.drop_eq_getElem_cons within, List.take_append_drop]
  have found := blockEventsFrom_selected pool height 0 (block.transactions.take transactionIndex)
    (block.transactions.drop (transactionIndex + 1)) selected atAction
  simpa [blockEvents, split, List.length_take, Nat.min_eq_left (Nat.le_of_lt within)] using found

abbrev ComponentView := Zcash.Pools.Orchard.WireV5.View

/-- Source format selects the physically owning component, including absence
of Ironwood in V5 and both components in pre-V5 formats. -/
def component (plan : MixedBlockProjection.PlannedTransaction) (pool : Pool) : Option ComponentView :=
  match plan with
  | .preV5 .. => none
  | .v5 view _ => (TxView.v5 view).region pool
  | .v6 view _ => (TxView.v6 view).region pool

theorem component_of_view (plan : MixedBlockProjection.PlannedTransaction) (view : TxView) (pool : Pool)
    (same : plan.view = view.supported) : component plan pool = view.region pool := by
  cases plan with
  | preV5 legacy domain _ =>
      cases view <;> change legacy = _ at same <;> subst legacy <;> exact False.elim domain
  | v5 _ _ =>
      cases view <;> cases same <;> rfl
  | v6 _ _ =>
      cases view <;> cases same <;> rfl

def wireFields (view : ComponentView) : Option (List Action × Hash32) :=
  view.tail.map fun tail => (view.actions.map fun a => ⟨a.nullifier, a.cmx⟩, tail.anchor)

private theorem legacyProjected (pool : Pool) (sha : Zcash.Primitives.Sha256.Interpretation)
    (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    pool.projected (SupportedProjection.fields (Zcash.Transaction.Identity.PreV5.identify sha)
      (SupportedBlockProjection.restrictedCursor view) view domain bounded) = none := by
  cases view <;> cases pool <;> first | rfl | exact False.elim domain

/-- Unlike a balance/count-only projection, this reads both fields from each
of the same source Action views, in source order, and the same bundle anchor. -/
theorem sourceFields {sha hash ordinal plan tx}
    (source : MixedBlockProjection.TransactionSource sha hash ordinal [plan] [tx]) (pool : Pool) :
    (pool.projected tx).map (fun bundle => (bundle.actions, bundle.anchor)) =
      (component plan pool).bind wireFields := by
  cases source with
  | preV5 _ fields _ =>
      simp only [fields, legacyProjected, component, Option.bind, Option.map_none]
  | v5 _ _ fields _ =>
      rw [fields]
      cases pool with
      | ironwood => rfl
      | orchard =>
          simp only [component, TxView.region, ActionAuthorization.Pool.projected,
            V5ComputedProjection.assemble, V5Projection.Body.orchardBundle, V5Projection.fields,
            Option.bind, wireFields, Option.map_map, Function.comp_def]
  | v6 fields _ =>
      cases pool <;> simp only [ActionAuthorization.Pool.projected, fields.orchard, fields.ironwood,
        component, TxView.region, Option.bind, V6Projection.sourceComponentBundle,
        wireFields, Option.map_map, Function.comp_def]


/-- Read the original Action view at the same ordinal, together with the
source anchor of its owning component. No decoded-field premise is needed. -/
theorem sourceActionAt {sha hash ordinal plan tx}
    (source : MixedBlockProjection.TransactionSource sha hash ordinal [plan] [tx]) (pool : Pool)
    {bundle : Bundle} {index : Nat} {action : Action}
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    ∃ view tail row, component plan pool = some view ∧ view.tail = some tail ∧
      view.actions[index]? = some row ∧ action.nullifier = row.nullifier ∧
      action.commitment = row.cmx ∧ bundle.anchor = tail.anchor := by
  have fields := sourceFields source pool
  rw [selected] at fields
  cases viewAt : component plan pool with
  | none => simp [viewAt] at fields
  | some view =>
      cases tailAt : view.tail with
      | none => simp [viewAt, wireFields, tailAt] at fields
      | some tail =>
          simp only [viewAt, wireFields, tailAt, Option.map_some, Option.bind, Option.some.injEq,
            Prod.mk.injEq] at fields
          rw [fields.1, List.getElem?_map] at atAction
          cases rowAt : view.actions[index]? with
          | none => simp [rowAt] at atAction
          | some row =>
              have equal : (⟨row.nullifier, row.cmx⟩ : Action) = action := by simpa [rowAt] using atAction
              exact ⟨view, tail, row, rfl, tailAt, rowAt, congrArg Action.nullifier equal.symm,
                congrArg Action.commitment equal.symm, fields.2⟩
end Zcash.Validation.Historical.ShieldedEvents
