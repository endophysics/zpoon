module

public import Zcash.Chain.Historical.Lifecycle
public import Zcash.Validation.Historical.RedPallas
public import Zcash.Validation.Historical.Ironwood.Selected

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical Zcash.Pools.Orchard.Statement
open ActionAuthorization UtxoProvenance ShieldedEvents
open Zcash.Validation.Historical.RedPallas (Aggregate)

variable {h : Branch.Interpreters} {e : Branch.Edge} {pool : Pool} {m : Model} {c : Call} {s : Site e pool}

/-- Enter from the post-NU6.3 bridge's successful *ordered inventory* branch.
`SelectedUse.finiteExtraction` names exactly this list. Compatibility, extraction
and classified failure alternatives remain upstream of that branch. -/
theorem postNu63 (auth : Authorized h m s c)
    (policy : c.source.pool.revision e.result.prepared.era = some .postNu63)
    (bases : m.primitives.ProtocolBases m.group) {rows : List AuxiliaryInputs}
    (ordered : OrderedActions (ActionRelation m.group m.primitives .postNu63)
      (Zcash.Validation.Historical.Ironwood.input c.source c.plan).actions rows)
    {T : Type} {t : T} (residual : Zcash.Validation.Historical.Ironwood.ResidualConditions
      m.group m.algorithms c.source c.plan t rows) : Returned m c rows := by
  have selected : Zcash.Validation.Historical.Ironwood.SelectedUse m.group m.decoder h.blake m.algorithms
      c.source e.result.prepared e.result.commitments.projection e.source.raw e.result.receipts c.plan :=
    ⟨auth.accepted, policy⟩
  refine ⟨T, t, selected.finiteExtraction bases ordered residual, rfl, ?_⟩
  rw [show c.source.revision = .postNu63 from selected.revision]
  exact ordered

def localModel (p : Primitives) (proof : Aggregate) : Model :=
  ⟨Zcash.Primitives.Pallas.group, p, Pallas.decoder, RedPallas.algorithms proof⟩

/-- Read the original SpendAuth bytes and common signing message. Neither
secret-key knowledge nor proof extraction follows from this theorem. -/
theorem redPallas {p proof} (auth : Authorized h (localModel p proof) s c) :
    c.source.transaction.CommonMessage h.blake c.source.job.previousOutputs c.plan.message ∧
    c.source.component.actions[s.index]? = some c.use.action ∧
    c.source.tail.actionSigs[s.index]? = some c.use.signature ∧
    RedPallas.SignatureSpan e.source.raw c.source.tail.span c.use.signature ∧
    Zcash.Primitives.RedPallas.Valid .spendAuth c.use.action.rk.toWireBytes c.plan.message.val
      (c.use.signature.extract e.source.raw) ∧
    Zcash.Primitives.RedPallas.Valid .binding c.plan.bindingKey.representation.toWireBytes c.plan.message.val
      c.source.bindingSignature := by
  obtain ⟨_, message, row, sig, fields, spend⟩ := auth.signature
  have original := auth.accepted.original
  have span := RedPallas.spendSpan original.wire original.selected.region original.selected.tail sig
  rw [original.bytes] at span
  have key : c.use.inputs.rk.representation = c.use.action.rk := fields.rk
  exact ⟨message, row, sig, span, by rw [← key]; exact spend, auth.accepted.verifies.binding⟩

/-- The locally checked validation route needs only the residual meaning of the
aggregate, not a provider signature oracle. Recover the selected typed Action
by the original transaction and local ordinal, never by matching its key. -/
theorem localAuthorization {p : Primitives} {proof : Aggregate} {reports xs}
    (sha : h.sha = Zcash.Primitives.Sha256.hash) (hash : h.blake = Zcash.Primitives.Blake2b256.hash)
    (history : MixedExecutionHistory h.sha h.blake xs e.before)
    (installed : RedPallas.Installed e.before e.source.raw e.source.receivedAt reports e.result)
    (aggregate : RedPallas.AggregateMeaning proof reports e.result) (s : Site e pool) :
    ∃ c, Authorized h (localModel p proof) s c := by
  rw [sha, hash] at history
  obtain ⟨source, plan, owner, ordinal, value, _, localOk⟩ :=
    installed.localAuthorization history.poolHistory.1 s.atTx s.selected
  have accepted := localOk.acceptedUse aggregate
  obtain ⟨⟨view, projected, component, tail, row, atTx, same, _, region, endView, atRow, nf, cmx, anchor⟩, _⟩ :=
    installed.step.shieldedActionAt history pool s.atTx s.selected s.atAction
  have original := accepted.original.original
  rw [ordinal] at original
  have identity := same.trans (Option.some.inj (atTx.symm.trans original))
  have componentAt := accepted.original.selected.region
  rw [owner] at componentAt
  have eq := Option.some.inj (region.symm.trans
    ((component_of_view projected source.transaction pool identity).trans componentAt))
  subst component
  have eqTail := Option.some.inj (endView.symm.trans accepted.original.selected.tail)
  subst tail
  have bound : s.index < plan.actions.length := by
    rw [accepted.inputs.actionCount]; exact (List.getElem?_eq_some_iff.mp atRow).1
  have selected := List.getElem?_eq_getElem bound
  obtain ⟨action, _, atAction, _, fields, _⟩ := accepted.verifiedActionAt selected
  have eqRow := Option.some.inj (atRow.symm.trans atAction)
  subst row
  refine ⟨⟨source, plan, plan.actions[s.index]⟩, owner, ordinal, value, ?_, selected, ?_, ?_, ?_⟩
  · rw [hash]; exact accepted
  · rw [nf]; exact fields.nullifier
  · rw [cmx]; exact fields.cmx
  · change decodeBase s.bundle.anchor = some (plan.actions[s.index].inputs.anchor)
    rw [anchor, fields.anchor]; exact accepted.inputs.anchor

end Zcash.Chain.Historical.Lifecycle
