module

public import Zcash.Chain.Historical.Monetary.Witness
public import Zcash.Chain.Historical.Monetary.Sprout
public import Zcash.Chain.Historical.Lifecycle.Origin

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Action Bundle)
open ActionAuthorization UtxoProvenance ShieldedEvents

/-- The selected aggregate's one ordered witness list. The accepted-route
constructors below derive this from actual proof and signature verification;
this statement does not substitute a native receipt for local verification. -/
structure ActionOpened (g : GroupOps) (p : Primitives) (hash : Blake2b256.Interpretation)
    (edge : Branch.Edge) (pool : Pool) (ordinal : Nat) (tx : Transaction) (bundle : Bundle)
    (source : ActionAuthorization.Occurrence) (plan : Plan) (ws : List AuxiliaryInputs) : Prop where
  atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx
  present : pool.projected tx = some bundle
  pool_eq : source.pool = pool
  ordinal_eq : source.job.txIndex = ordinal
  original : source.Original edge.result.prepared edge.result.commitments.projection edge.source.raw
  inputs : SourcePlan g hash source plan
  ordered : OrderedActions (ActionRelation g p source.revision) (plan.actions.map ActionUse.inputs) ws
  balance : bundle.valueBalance = totalNet ws

variable {g : GroupOps} {p : Primitives} {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {edge : Branch.Edge} {pool : Pool} {ordinal index : Nat} {tx : Transaction} {bundle : Bundle}
  {source : ActionAuthorization.Occurrence} {plan : Plan} {ws : List AuxiliaryInputs}

private theorem serialized (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws) :
    bundle.actions.length = source.component.actions.length := by
  obtain ⟨actualTx, actualBundle, hit, present, _, size, _⟩ := opened.original.projected
  rw [← opened.original.block, opened.ordinal_eq, opened.atTx] at hit
  cases Option.some.inj hit
  rw [opened.pool_eq, opened.present] at present
  cases Option.some.inj present
  exact size

theorem ActionOpened.length (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws) :
    bundle.actions.length = ws.length := by
  rw [serialized opened, ← opened.inputs.actionCount, ← List.length_map (f := ActionUse.inputs)]
  exact opened.ordered.length_eq

theorem ActionOpened.revision (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws)
    (era : ActionEra edge.result.prepared) : source.revision = .postNu63 :=
  Option.some.inj ((opened.pool_eq ▸ opened.original.selected.revision).symm.trans (era.revision pool))

/-- Select the old and new opening from exactly the slot that contributes to
`balance`. Keep the physical flags and the original nullifier and commitment
encodings even when the value is zero. -/
theorem ActionOpened.row (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws)
    (projection : MixedBlockProjection.Source sha hash ⟨edge.source.raw, 0, edge.source.raw.size⟩
      edge.result.commitments.projection) {action : Action} (atAction : bundle.actions[index]? = some action) :
    ∃ use w, plan.actions[index]? = some use ∧ ws[index]? = some w ∧
      ActionRelation g p source.revision use.inputs w ∧
      decodeBase action.nullifier = some use.inputs.nullifier ∧ decodeBase action.commitment = some use.inputs.cmx ∧
      decodeBase bundle.anchor = some use.inputs.anchor ∧
      (use.inputs.enableSpends = false → w.oldValue = 0) ∧
      (use.inputs.enableOutputs = false → w.newValue = 0) := by
  obtain ⟨projected, tx', planned, selected, fields⟩ := projection.transaction_at_role opened.original.original
  rw [opened.ordinal_eq, opened.atTx] at selected
  cases Option.some.inj selected
  obtain ⟨component, tail, row, atComponent, atTail, atRow, nf, cmx, anchor⟩ :=
    sourceActionAt fields pool opened.present atAction
  have actualComponent := (component_of_view projected source.transaction source.pool planned).trans
    opened.original.selected.region
  rw [opened.pool_eq] at actualComponent
  cases Option.some.inj (atComponent.symm.trans actualComponent)
  cases Option.some.inj (atTail.symm.trans opened.original.selected.tail)
  have i : index < plan.actions.length := opened.inputs.actionCount.symm ▸ (List.getElem?_eq_some_iff.mp atRow).1
  have atUse := List.getElem?_eq_getElem i
  obtain ⟨physicalRow, _, atPhysical, _, fields, _⟩ := opened.inputs.actionAt atUse
  cases Option.some.inj (atPhysical.symm.trans atRow)
  obtain ⟨w, atWitness, relation⟩ := ordered_action_at opened.ordered atUse
  exact ⟨_, w, atUse, atWitness, relation, nf ▸ fields.nullifier, cmx ▸ fields.cmx,
    by rw [anchor, fields.anchor]; exact opened.inputs.anchor,
    relation.oldValue_of_disabled, relation.newValue_of_disabled⟩

/-- The selected wire flags, not an accounting filter, force zero value in
disabled roles. The serialized Action still contributes both structural rows. -/
theorem ActionOpened.disabledWire (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws)
    {use : ActionUse} {w : AuxiliaryInputs}
    (used : plan.actions[index]? = some use) (chosen : ws[index]? = some w) :
    (V6Projection.Body.enableSpends source.tail.flags = false → w.oldValue = 0) ∧
    (V6Projection.Body.enableOutputs source.tail.flags = false → w.newValue = 0) := by
  obtain ⟨_, _, _, _, fields, _⟩ := opened.inputs.actionAt used
  obtain ⟨other, hit, relation⟩ := ordered_action_at opened.ordered used
  cases Option.some.inj (hit.symm.trans chosen)
  exact ⟨fun h => relation.oldValue_of_disabled (fields.spend.trans h),
    fun h => relation.newValue_of_disabled (fields.output.trans h)⟩

/-- Old and new amounts are from the same Action and their corresponding
wire keys are retained in order independently of whether a flag is enabled. -/
def actionValues (bundle : Bundle) (rows : List AuxiliaryInputs) : PoolValues :=
  ⟨List.zip (bundle.actions.map Action.nullifier) (rows.map (·.oldValue.toNat)),
    List.zip (bundle.actions.map Action.commitment) (rows.map (·.newValue.toNat))⟩

private theorem action_net (ws : List AuxiliaryInputs) : totalNet ws =
    (ws.map fun w => (w.oldValue.toNat : Int)).sum - (ws.map fun w => (w.newValue.toNat : Int)).sum := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    change (w.oldValue.toNat : Int) - w.newValue.toNat + totalNet tail =
      ((w.oldValue.toNat : Int) + (tail.map fun a => (a.oldValue.toNat : Int)).sum) -
      ((w.newValue.toNat : Int) + (tail.map fun a => (a.newValue.toNat : Int)).sum)
    rw [ih]
    omega

theorem ActionOpened.values (opened : ActionOpened g p hash edge pool ordinal tx bundle source plan ws) :
    (actionValues bundle ws).Readback (bundle.actions.map Action.nullifier)
      (bundle.actions.map Action.commitment) bundle.valueBalance := by
  have oldSize : (bundle.actions.map Action.nullifier).length = (ws.map (·.oldValue.toNat)).length := by
    simpa only [List.length_map] using opened.length
  have newSize : (bundle.actions.map Action.commitment).length = (ws.map (·.newValue.toNat)).length := by
    simpa only [List.length_map] using opened.length
  refine ⟨(exactZip oldSize).1, (exactZip newSize).1, ?_⟩
  rw [opened.balance, PoolValues.net, PoolValues.spendValue, PoolValues.outputValue, actionValues]
  dsimp only
  rw [exactZip_values oldSize, exactZip_values newSize, action_net]
  simp only [List.map_map, Function.comp_def] <;> rfl

/-- The native adapter derives a normalized opening from the original
installed job and its finite extraction, keeping the checked plan and
witnesses available for the creator lookup. -/
theorem actionOpened_of_native {decoder : PointDecoder} {alg : Algorithms} {native : HistoricalPrimitives} {T : Type}
    (observed : MixedStepObservation sha hash edge.before edge.source.raw edge.source.receivedAt edge.result)
    (parent : AcceptedHistory edge.before)
    (provider : HistoricalProviderContract native edge.source.raw edge.before edge.result.commitments.projection.block
      edge.result.prepared edge.result.receipts)
    (adapter : AdapterMeaning g decoder hash alg native edge.before edge.source.raw edge.result.prepared
      edge.result.commitments.projection) (laws : GroupLaws g)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (extract : ∀ source plan, source.pool = pool → source.job.txIndex = ordinal →
      AcceptedUse g decoder hash alg source edge.result.prepared edge.result.commitments.projection
        edge.source.raw edge.result.receipts plan →
      ∃ (t : T), Nonempty (FiniteExtraction g p alg source plan t)) :
    ∃ source plan ws, ActionOpened g p hash edge pool ordinal tx bundle source plan ws := by
  obtain ⟨src, plan, exactPool, exactIndex, balance, _, accepted⟩ :=
    observed.actionAuthorization parent provider adapter atTx present
  obtain ⟨_, ⟨extraction⟩⟩ := extract src plan exactPool exactIndex accepted
  obtain ⟨witnesses, ordered, hidden⟩ := accepted.hiddenBalance laws extraction
  exact ⟨src, plan, witnesses, atTx, present, exactPool, exactIndex, accepted.original, accepted.inputs,
    ordered, balance.trans hidden⟩

end Zcash.Chain.Historical.Monetary
