module

public import Zcash.Chain.Historical.Lifecycle.Identity

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Action Bundle)
open ActionAuthorization UtxoProvenance ShieldedHistory ShieldedEvents PoolLedger
open Zcash.Accounting.PoolEffects

/-- The projections select an original Action. No hidden information is an
argument of the historical validator or of this selection. -/
structure Site (e : Branch.Edge) (pool : Pool) where
  txIndex : Nat
  index : Nat
  tx : Transaction
  bundle : Bundle
  action : Action
  atTx : e.result.commitments.projection.block.transactions[txIndex]? = some tx
  selected : pool.projected tx = some bundle
  atAction : bundle.actions[index]? = some action

structure Model where
  group : GroupOps
  primitives : Primitives
  decoder : PointDecoder
  algorithms : Algorithms

/-- An assignment is by checked edge (including parent, raw input and receipts),
pool and transaction ordinal. The Action ordinal is an index *within* its list. -/
abbrev Assignment := Branch.Edge → Pool → Nat → List AuxiliaryInputs

structure Call where
  source : Occurrence
  plan : Plan
  use : ActionUse

variable {h : Branch.Interpreters} {e : Branch.Edge} {pool : Pool} {m : Model}
  {site : Site e pool} {call : Call} {assign : Assignment} {w : AuxiliaryInputs}

def Site.event (s : Site e pool) : ShieldedEvents.Event := ⟨pool, e.before.height + 1, s.txIndex, s.index, s.action⟩

def Site.rows (s : Site e pool) (a : Assignment) := a e pool s.txIndex

def Site.position (s : Site e pool) (parent : Branch.Path) :=
  (events pool (Branch.occurrences parent)).length + Witness.candidatePosition pool (e.before.height + 1)
    e.result.commitments.projection.block s.txIndex s.index

/-- Only the meanings of the selected job and the original plan adapter are
needed by the ordinary receipt route. Local signature checking is an alternative. -/
structure Meanings (h : Branch.Interpreters) (m : Model) {e pool} (s : Site e pool)
    (native : HistoricalPrimitives) : Prop where
  job : SelectedVerifierMeaning native e.before e.source.raw e.result pool s.txIndex
  adapter : AdapterMeaning m.group m.decoder h.blake m.algorithms native e.before e.source.raw
    e.result.prepared e.result.commitments.projection

structure Authorized (h : Branch.Interpreters) (m : Model) {e pool} (s : Site e pool) (c : Call) : Prop where
  owner : c.source.pool = pool
  ordinal : c.source.job.txIndex = s.txIndex
  balance : s.bundle.valueBalance = c.source.tail.balance
  accepted : AcceptedUse m.group m.decoder h.blake m.algorithms c.source e.result.prepared
    e.result.commitments.projection e.source.raw e.result.receipts c.plan
  selected : c.plan.actions[s.index]? = some c.use
  key : decodeBase s.action.nullifier = some c.use.inputs.nullifier
  commitment : decodeBase s.action.commitment = some c.use.inputs.cmx
  anchor : decodeBase s.bundle.anchor = some c.use.inputs.anchor

theorem authorize {xs native} (history : MixedExecutionHistory h.sha h.blake xs e.before)
    (observed : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen e)
    (meaning : Meanings h m site native) : ∃ c, Authorized h m site c := by
  obtain ⟨_, src, plan, use, owner, ordinal, value, accepted, selected, key, cmx, anchor⟩ :=
    observed.note.observation.verifiedShieldedActionAt history pool site.atTx site.selected site.atAction
      meaning.job meaning.adapter
  exact ⟨⟨src, plan, use⟩, owner, ordinal, value, accepted, selected, key, cmx, anchor⟩

/-- Contains original flags and an actual SpendAuth obligation, including
for dummy Actions. There is no signing-key knowledge premise or conclusion. -/
theorem Authorized.signature (auth : Authorized h m site call) :
    pool.revision e.result.prepared.era = some call.source.revision ∧
    call.source.transaction.CommonMessage h.blake call.source.job.previousOutputs call.plan.message ∧
    call.source.component.actions[site.index]? = some call.use.action ∧
    call.source.tail.actionSigs[site.index]? = some call.use.signature ∧
    SourceAction call.plan.anchor call.source.tail.flags
      (pool.crossAddress call.source.revision call.source.tail.flags) call.use.action call.use.signature call.use ∧
    m.algorithms.spendSignature call.use.inputs.rk call.plan.message (call.use.signature.extract e.source.raw) := by
  obtain ⟨action, span, atAction, atSignature, row, _, valid⟩ := auth.accepted.verifiedActionAt auth.selected
  have revision := auth.accepted.original.selected.revision
  rw [auth.owner] at revision row
  rw [row.actionAt, row.signatureAt]
  exact ⟨revision, auth.accepted.inputs.message, atAction, atSignature, row, valid⟩

/-- The exact returned list and its ordered relations, before deriving any
balance, path, note identity or nullifier claim. -/
def Returned (m : Model) (c : Call) (rows : List AuxiliaryInputs) : Prop :=
  ∃ (T : Type) (t : T) (x : FiniteExtraction m.group m.primitives m.algorithms c.source c.plan t),
    x.actionReturned rows ∧ OrderedActions (ActionRelation m.group m.primitives c.source.revision)
      (c.plan.actions.map ActionUse.inputs) rows

theorem Authorized.extract (auth : Authorized h m site call) {T : Type} {t : T}
    (x : FiniteExtraction m.group m.primitives m.algorithms call.source call.plan t) :
    ∃ rows, Returned m call rows := by
  obtain ⟨ws, hit, order⟩ := x.actionProof auth.accepted.verifies.aggregate
  exact ⟨ws, T, t, x, hit, order⟩

theorem Returned.supported {rows} (returned : Returned m call rows) : KnowledgeRevision call.source.revision := by
  obtain ⟨_, _, x, _⟩ := returned
  exact x.supported

/-- Use the landed residual theorem on the returned list itself. An existential
balance result with the list forgotten cannot justify this substitution. -/
theorem Authorized.returnedBalance (auth : Authorized h m site call) (laws : GroupLaws m.group)
    {rows} (returned : Returned m call rows) : call.source.tail.balance = totalNet rows := by
  obtain ⟨_, t, extraction, returned, ordered⟩ := returned
  obtain ⟨zero, bound⟩ := extraction.bindingSignature auth.accepted.verifies.binding
  have openings : BundleOpenings m.group call.plan.commitments rows := by
    simpa [Plan.commitments, List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  have count : call.plan.commitments.length < 2 ^ 16 := by
    simpa [Plan.commitments, auth.accepted.inputs.actionCount] using auth.accepted.original.selected.size.2
  let message := Hash32.ofWireBytes32 call.plan.message.val call.plan.message.property
  have reduce (key : Point) (eq : key = m.group.bindingKey call.plan.commitments call.source.tail.balance)
      (opening : ZeroOpening m.group key)
      (pair : extraction.paired t key message (residualOpening rows call.source.tail.balance) opening.opening)
      (secure : TranscriptNoEquivocation m.group extraction.paired t key message) :
      call.source.tail.balance = totalNet rows := by
    subst key
    exact conditionalBalance laws openings _ count auth.accepted.original.signed_and_signatures.1 opening pair secure
  exact reduce _ auth.accepted.inputs.bindingKey zero (extraction.associate rows zero returned bound)
    extraction.commitmentSecurity

def publicNet (pool : Pool) (tx : Transaction) : Int := Zcash.Pools.Orchard.Historical.balance (pool.projected tx)

/-- The installed equation substitutes just this transaction, keeping public
values for every other transaction in order, including coinbase. -/
def Installed (e : Branch.Edge) (pool : Pool) (index : Nat) (net : Int) : Prop :=
  let txs := e.result.commitments.projection.block.transactions
  (poolState pool e.after).valueBalance = (poolState pool e.before).valueBalance -
    ((txs.take index).map (publicNet pool)).sum - net - ((txs.drop (index + 1)).map (publicNet pool)).sum

theorem installed_public (observed : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen e)
    (parent : AcceptedHistory e.before) (s : Site e pool) :
    SourceMixedPoolComposition h.sha h.blake e.before e.source.raw e.source.receivedAt e.result ∧
    SourceLedgerDelta e.before e.result.commitments.projection.block e.result.prepared.feeTotal e.after ∧
    Installed e pool s.txIndex (publicNet pool s.tx) := by
  obtain ⟨composition, ledger⟩ := observed.note.observation.poolComposition parent
  refine ⟨composition, ledger, ?_⟩
  obtain ⟨orchard, ironwood⟩ := prepared_modern_deltas composition.composition.ordered.source
  have installed : (poolState pool e.after).valueBalance = (poolState pool e.before).valueBalance -
      (e.result.commitments.projection.block.transactions.map (publicNet pool)).sum := by
    cases pool with
    | orchard =>
      rw [poolState, Branch.Edge.after, composition.composition.installed.orchard, orchard]
      exact Int.sub_eq_add_neg.symm
    | ironwood =>
      rw [poolState, Branch.Edge.after, composition.composition.installed.ironwood, ironwood]
      exact Int.sub_eq_add_neg.symm
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp s.atTx
  have split := List.take_append_drop s.txIndex e.result.commitments.projection.block.transactions
  rw [List.drop_eq_getElem_cons bound, atIndex] at split
  rw [← split, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at installed
  unfold Installed
  dsimp only
  omega

structure Accounted (h : Branch.Interpreters) (m : Model) (a : Assignment) {e pool}
    (s : Site e pool) (c : Call) (w : AuxiliaryInputs) : Prop where
  auth : Authorized h m s c
  returned : Returned m c (s.rows a)
  atRow : (s.rows a)[s.index]? = some w
  relation : ActionRelation m.group m.primitives c.source.revision c.use.inputs w
  net : PoolNet m.group m.primitives pool s.tx (totalNet (s.rows a))
  contribution : (pool.flow (PoolEffects.sourceContributions s.tx c.source.job.previousOutputs)).delta =
    -totalNet (s.rows a)
  installed : Installed e pool s.txIndex (totalNet (s.rows a))
  ledger : SourceLedgerDelta e.before e.result.commitments.projection.block e.result.prepared.feeTotal e.after

theorem account (observed : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen e)
    (parent : AcceptedHistory e.before) (auth : Authorized h m site call) (laws : GroupLaws m.group)
    (returned : Returned m call (site.rows assign)) : ∃ w, Accounted h m assign site call w := by
  obtain ⟨_, ledger, installed⟩ := installed_public (h := h) observed parent site
  have balance := auth.returnedBalance laws returned
  obtain ⟨_, _, _, _, ordered⟩ := id returned
  obtain ⟨aux, atRow, relation⟩ := ordered_action_at ordered auth.selected
  have net := PoolNet.present site.selected auth.owner auth.balance ordered balance
  have same : publicNet pool site.tx = totalNet (site.rows assign) := net.publicBalance
  rw [same] at installed
  exact ⟨aux, auth, returned, atRow, relation, net, net.publicDelta PoolEffects.sourceContributions_sound,
    installed, ledger⟩

end Zcash.Chain.Historical.Lifecycle
