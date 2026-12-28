module

public import Zcash.Experimental.NU8.Acceptance.ScriptLocalMeaning

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ScriptLocal

open Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Transaction.Digest.V7
open Zcash.Validation.Historical

private theorem projected_coin {row : Coins.Resolved} {i : Nat} {coin : LegacySpentCoin}
    (hit : (Coins.signingCoins row).legacy[i]? = some coin) :
    ∃ spent ∈ row.spent, spent.point = coin.outpoint ∧ spent.payload = .legacy coin.output := by
  have member : coin ∈ row.spent.filterMap (fun c => match c.payload with
    | .legacy o => some ⟨c.point, o⟩
    | .pq _ => none) := List.mem_of_getElem? hit
  obtain ⟨c, hc, hp⟩ := List.mem_filterMap.mp member
  cases h : c.payload with
  | pq p => simp [h] at hp
  | legacy o =>
    simp only [h, Option.some.injEq] at hp
    subst coin
    exact ⟨c, hc, rfl, h⟩

/-- Availability/provenance of the very coin consumed by the installed
transition. No promise about validation on a different parent follows. -/
def SpentFrom (q : Scope) (c : Economics.Candidate) (row : Coins.Resolved) (coin : Coins.Coin) : Prop :=
  (coin.point, coin) ∈ q.before.entries ∨
    Coins.Earlier (q.before.height + 1) (Coins.Original c.prepared.request.parameters)
      (Block.Resolver.manifest c.prepared.block) c.prepared.proposal.rows row coin

/-- Select the original V7 envelope, resolved row and legacy input ordinal
in the accepted transition. The resolver is not run a second time. -/
theorem v7_input {mode : Mode} {m q after build c w r a trees mmr}
    (step : Transition (meaning mode m) q after build c w r a trees mmr)
    {j i : Nat} {tx row view roots bundle input}
    (atTx : c.prepared.block.view.transactions[j]? = some (.v7 tx))
    (atRow : c.prepared.proposal.rows[j]? = some row) (body : row.frame.body = .modern view roots)
    (present : view.transparent = some bundle) (atInput : bundle.body.effects.inputs[i]? = some input) :
    ∃ x s record coin spent,
      x.source = (Block.Wire.Tx.v7 tx).source ∧
      Authorization.Bound c.prepared.flight.context.profile c.prepared.request c.prepared.proposal j x row view roots s ∧
      r.scripts.legacy.records[Legacy.offset c.prepared.proposal j + i]? = some record ∧
      V7Input (mode.primitives m.transparent.script) j i x row s view bundle input record (.ok ()) ∧
      (Coins.signingCoins row).legacy[i]? = some coin ∧ spent ∈ row.spent ∧
      spent.point = coin.outpoint ∧ spent.payload = .legacy coin.output ∧ SpentFrom q c row spent := by
  obtain ⟨_,_,blockRow,_,_,_,_,_,blockAt,_,_,source,_,_,_,_,_⟩ :=
    step.transparent.prepared.original atTx
  have manifest := step.transparent.prepared.bindings.2.2.2.2.2.2.1
  have hit : c.prepared.request.transactions[j]? = some (Block.Resolver.occurrence blockRow) := by
    rw [manifest]
    simp [Block.Resolver.manifest, blockAt]
  have checked := (Legacy.check_iff ..).mpr step.transparent.legacy
  obtain ⟨s,_,bound,_,_,each⟩ := Legacy.every_input checked hit atRow body present
  obtain ⟨record, index, origin, execution⟩ := each i input atInput
  have inputSource : V7Input (mode.primitives m.transparent.script) j i _ row s view bundle input record (.ok ()) :=
    ⟨origin,execution,step.transparent.legacyMeaning record (List.mem_of_getElem? index)⟩
  obtain ⟨coin,atCoin,_,_⟩ := inputSource.spent
  obtain ⟨spent, member, point, payload⟩ := projected_coin atCoin
  exact ⟨_,s,record,coin,spent,source,bound,index,inputSource,atCoin,member,point,payload,
    step.spent row (List.mem_of_getElem? atRow) spent member⟩

/-- Older rows stay attached to their own exact bounded original source,
the complete ordered resolved coin vector, and their actual dynamic trials. -/
theorem old_input {mode : Mode} {m q after build c w r a trees mmr}
    (step : Transition (meaning mode m) q after build c w r a trees mmr)
    {j i : Nat} {raw row d wire}
    (atTx : c.prepared.block.view.transactions[j]? = some (.old raw))
    (atRow : c.prepared.proposal.rows[j]? = some row)
    (decoded : OldScript.decode row = .ok (some d)) (ordinary : d.coinbase = false)
    (atInput : d.tx.supported.inputs[i]? = some wire) :
    ∃ before previous spent output record,
      row.frame.request = ⟨j, (Block.Wire.Tx.old raw).source, .all⟩ ∧
      OldScript.RowsCoverage c.prepared.request.parameters.epoch (c.prepared.proposal.rows.take j) before ∧
      OldScript.outputs j row.spent = .ok previous ∧ row.spent[i]? = some spent ∧
      previous[i]? = some output ∧ wire.previousOutput = spent.point ∧
      (∃ o, spent.payload = .legacy o ∧ output = (⟨o.value, o.scriptPubKey⟩ : Output)) ∧
      r.old.records[before.length + i]? = some record ∧
      OldInput (mode.primitives m.transparent.script) ⟨j, d.tx, previous, i, wire, output⟩ record (.ok ()) ∧
      SpentFrom q c row spent := by
  obtain ⟨_,_,_,row',_,_,_,_,_,atRow',_,_,request,_,_,_,_⟩ := step.transparent.prepared.original atTx
  have eq := Option.some.inj (atRow'.symm.trans atRow)
  subst row'
  obtain ⟨before, previous, spent, output, record, front, projected, atCoin, atOutput, point, payload,
    atRecord, executed⟩ := old_input_at step.transparent.old atRow decoded ordinary atInput
  have ordinal := congrArg Coins.Occurrence.ordinal request
  rw [ordinal] at projected executed
  exact ⟨before,previous,spent,output,record,request,front,projected,atCoin,atOutput,point,payload,atRecord,
    executed,step.spent row (List.mem_of_getElem? atRow) spent (List.mem_of_getElem? atCoin)⟩

end Zcash.Experimental.NU8.Acceptance.ScriptLocal
