module

public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Validation.Historical.NoteTreeOccurrences
public import Zcash.Validation.Historical.PoolStateEffectsSpec

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeOccurrences

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Pools.Orchard
open Zcash.Types (Hash32)

private theorem fromActions_order (pool : Pool) (tx : Nat) (flags : UInt8)
    (index position : Nat) (actions : List WireV5.Action.View) (rest : List Occurrence) :
    fromActions pool tx flags index position actions rest =
      place position (actionSites pool tx flags actions index) ++ rest := by
  induction actions generalizing index position with
  | nil => rfl
  | cons action actions ih =>
      simp [fromActions, place, actionSites,
        ih (index + 1) (position + 1)]

private theorem fromViews_order (pool : Pool) (tx position : Nat)
    (views : List Zcash.Transaction.Supported.View) :
    fromViews pool tx position views = place position (sourceSites pool tx views) := by
  induction views generalizing tx position with
  | nil => rfl
  | cons view views ih =>
      cases picked : selected pool view with
      | none =>
          simpa [fromViews, sourceSites, picked] using ih (tx + 1) position
      | some pair =>
          obtain ⟨bundle, tail⟩ := pair
          simp only [fromViews, picked, fromActions_order, ih, sourceSites, List.zipIdx_cons,
            List.flatMap_cons, place, List.zipIdx_append, List.map_append]
          simp [actionSites]

/-- Exact list equality, not just set equality: order, repeated values and
the number of times each original site appears are all retained. -/
theorem fromOriginal_ordered (pool : Pool) (parentCount : Nat)
    (projection : MixedBlockProjection.Projection) :
    fromOriginal pool parentCount projection = orderedSource pool parentCount projection.view :=
  fromViews_order pool 0 parentCount _

private theorem mem_sourceSites {pool : Pool} {view : Zcash.Block.Supported.View}
    {make : Nat → Occurrence} :
    make ∈ sourceSites pool 0 view.transactions ↔
      ∃ tx index tail action, OriginalSite pool view tx index tail action ∧
        make = fun position => entry pool tx index position tail.flags action := by
  simp only [sourceSites, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨transaction, tx⟩, txAt, member⟩
    cases picked : selected pool transaction with
    | none => simp [picked] at member
    | some pair =>
        obtain ⟨bundle, tail⟩ := pair
        simp only [picked, actionSites, List.mem_map, List.mem_zipIdx_iff_getElem?] at member
        obtain ⟨⟨action, index⟩, atAction, rfl⟩ := member
        exact ⟨tx, index, tail, action, ⟨transaction, bundle, txAt, picked, atAction⟩, rfl⟩
  · rintro ⟨tx, index, tail, action, ⟨transaction, bundle, txAt, picked, atAction⟩, rfl⟩
    exact ⟨(transaction, tx), txAt, by
      simp only [picked, actionSites, List.mem_map, List.mem_zipIdx_iff_getElem?]
      exact ⟨(action, index), atAction, rfl⟩⟩

/-- The flattened index determines the final position and reads exactly one
original transaction and Action, with their owning pool and all flag bits. -/
theorem fromOriginal_at {pool : Pool} {parentCount localIndex : Nat}
    {projection : MixedBlockProjection.Projection} {occurrence : Occurrence}
    (found : (fromOriginal pool parentCount projection)[localIndex]? = some occurrence) :
    ∃ tail action,
      OriginalSite pool projection.view occurrence.transactionIndex occurrence.actionIndex tail action ∧
      occurrence.pool = pool ∧ occurrence.position = parentCount + localIndex ∧
      occurrence.cmxSpan = cmxSpan action ∧ occurrence.value = action.cmx ∧
      occurrence.flags = tail.flags := by
  rw [fromOriginal_ordered, orderedSource, place, List.getElem?_map, List.getElem?_zipIdx] at found
  cases site : (sourceSites pool 0 projection.view.transactions)[localIndex]? with
  | none => simp [site] at found
  | some make =>
      obtain ⟨tx, index, tail, action, original, rfl⟩ :=
        mem_sourceSites.mp (List.mem_of_getElem? site)
      simp only [site, Option.map_some, Option.some.injEq] at found
      subst occurrence
      exact ⟨tail, action, original, rfl, rfl, rfl, rfl, rfl⟩

/-- Every original site is read, even when its value is identical to
another site's value. The list equality gives the exact multiplicity. -/
theorem fromOriginal_complete {pool : Pool} (parentCount : Nat)
    {projection : MixedBlockProjection.Projection} {tx index : Nat}
    {tail : WireV5.Tail.View} {action : WireV5.Action.View}
    (site : OriginalSite pool projection.view tx index tail action) :
    ∃ (localIndex : Nat) (occurrence : Occurrence),
      (fromOriginal pool parentCount projection)[localIndex]? = some occurrence ∧
      occurrence.transactionIndex = tx ∧ occurrence.actionIndex = index ∧
      occurrence.cmxSpan = cmxSpan action ∧ occurrence.value = action.cmx ∧
      occurrence.flags = tail.flags := by
  let make := fun position => entry pool tx index position tail.flags action
  have member : make ∈ sourceSites pool 0 projection.view.transactions :=
    mem_sourceSites.mpr ⟨tx, index, tail, action, site, rfl⟩
  obtain ⟨localIndex, found⟩ := List.getElem?_of_mem member
  refine ⟨localIndex, make (parentCount + localIndex), ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [fromOriginal_ordered, orderedSource, place, List.getElem?_zipIdx, found]

def wireCommitments (pool : Pool) (view : Zcash.Transaction.Supported.View) : List Hash32 :=
  match selected pool view with
  | none => []
  | some (bundle, _) => bundle.actions.map WireV5.Action.View.cmx

def transactionBundle (pool : Pool) (tx : Transaction) : Option Historical.Bundle :=
  match pool with
  | .orchard => tx.orchard
  | .ironwood => tx.ironwood

def bundleCommitments (bundle : Option Historical.Bundle) : List Hash32 :=
  match bundle with
  | none => []
  | some bundle => bundle.actions.map Historical.Action.commitment

/-- Commitment readback of a historical DTO, not by itself a raw-wire binding. -/
def transactionCommitments (pool : Pool) (tx : Transaction) : List Hash32 :=
  bundleCommitments (transactionBundle pool tx)

/-- The owning commitment coordinate of the established event readback. -/
def eventCommitments (pool : Pool) (events : PoolStateEffects.SourcePoolOccurrenceEvents) :
    List Hash32 :=
  match pool with
  | .orchard => events.orchardCommitments
  | .ironwood => events.ironwoodCommitments

private theorem fromActions_values (pool : Pool) (tx : Nat) (flags : UInt8)
    (index position : Nat) (actions : List WireV5.Action.View) (rest : List Occurrence) :
    (fromActions pool tx flags index position actions rest).map Occurrence.value =
      actions.map WireV5.Action.View.cmx ++ rest.map Occurrence.value := by
  induction actions generalizing index position with
  | nil => rfl
  | cons action actions ih => simp [fromActions, entry, ih]

private theorem fromViews_values (pool : Pool) (tx position : Nat)
    (views : List Zcash.Transaction.Supported.View) :
    (fromViews pool tx position views).map Occurrence.value =
      views.flatMap (wireCommitments pool) := by
  induction views generalizing tx position with
  | nil => rfl
  | cons view views ih =>
      cases picked : selected pool view with
      | none => simp [fromViews, wireCommitments, picked, ih]
      | some pair =>
          obtain ⟨bundle, tail⟩ := pair
          simp [fromViews, wireCommitments, picked, fromActions_values, ih]

private theorem legacy_commitments (pool : Pool)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    wireCommitments pool view = transactionCommitments pool
      (SupportedProjection.fields (Zcash.Transaction.Identity.PreV5.identify sha)
        (SupportedBlockProjection.restrictedCursor view) view domain bounded) := by
  cases view <;> cases pool <;> first | contradiction | rfl

private theorem v5_commitments (pool : Pool) (index : Nat) (view : Zcash.Transaction.V5.View)
    (admission : V5Projection.DTOAdmission (V5Projection.fields view))
    (id : Zcash.Transaction.Identity.V5.TxId)
    (auth : Zcash.Transaction.AuthorizationCommitment.V5.Commitment) :
    wireCommitments pool (.v5 view) =
      transactionCommitments pool (V5ComputedProjection.assemble
        (V5Projection.Scope.ofView index view) (V5Projection.fields view) admission id auth
          ⟨rfl, rfl, rfl⟩) := by
  cases pool with
  | ironwood => rfl
  | orchard =>
      cases present : view.orchard.tail <;>
        simp [wireCommitments, selected, component, transactionCommitments, transactionBundle,
          bundleCommitments, V5ComputedProjection.assemble, V5Projection.Body.orchardBundle,
          V5Projection.fields, present, List.map_map, Function.comp_def]

private theorem component_commitments (pool : Pool) (view : Zcash.Transaction.V6.View)
    (bundle : WireV5.View)
    (chosen : component pool (.v6 view) = some bundle) :
    wireCommitments pool (.v6 view) =
      bundleCommitments (V6Projection.sourceComponentBundle bundle) := by
  cases present : bundle.tail <;>
    simp [wireCommitments, selected, chosen, bundleCommitments,
      V6Projection.sourceComponentBundle, present, List.map_map, Function.comp_def]

/-- Preserve the exact commitment sequences when mapping full original
transaction roles to historical transactions; a transparent-only relation
would not give the V5/V6 bundle equations used in this induction. -/
theorem transactionSource_commitments {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List MixedBlockProjection.PlannedTransaction} {transactions : List Transaction}
    (pool : Pool) (source : MixedBlockProjection.TransactionSource sha hash index plans transactions) :
    (plans.map MixedBlockProjection.PlannedTransaction.view).flatMap (wireCommitments pool) =
      transactions.flatMap (transactionCommitments pool) := by
  induction source with
  | nil => rfl
  | @preV5 index view domain bounded tx plans txs _ eq _ ih =>
      subst tx
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih,
        legacy_commitments pool sha view domain bounded]
  | @v5 index view admission id auth tx plans txs _ _ eq _ ih =>
      subst tx
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih,
        v5_commitments pool index view admission id auth]
  | @v6 index view admission tx plans txs record _ ih =>
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih]
      cases pool with
      | orchard =>
          rw [component_commitments .orchard view view.orchard rfl]
          simp only [transactionCommitments, transactionBundle, record.orchard]
      | ironwood =>
          rw [component_commitments .ironwood view view.ironwood rfl]
          simp only [transactionCommitments, transactionBundle, record.ironwood]

/-- The values selected from the original spans match the whole DTO stream
position for position, under the full original block projection. -/
theorem fromOriginal_commitments {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection}
    (pool : Pool) (parentCount : Nat) (source : MixedBlockProjection.Source sha hash cursor projection) :
    (fromOriginal pool parentCount projection).map Occurrence.value =
      projection.block.transactions.flatMap (transactionCommitments pool) := by
  obtain ⟨plan, transactions, _, framed, roles, assembled⟩ := source
  subst projection
  change (fromViews pool 0 parentCount plan.view.transactions).map Occurrence.value =
    transactions.flatMap (transactionCommitments pool)
  rw [fromViews_values, ← framed]
  exact transactionSource_commitments pool roles

private theorem event_values (pool : Pool) (start : Nat) (transactions : List Transaction) :
    (PoolStateEffects.sourcePoolOccurrences start transactions).flatMap (eventCommitments pool) =
      transactions.flatMap (transactionCommitments pool) := by
  induction transactions generalizing start with
  | nil => rfl
  | cons tx rest ih =>
      cases pool <;>
        simp [PoolStateEffects.sourcePoolOccurrences, eventCommitments,
          transactionCommitments, transactionBundle, bundleCommitments, ih] <;> rfl

/-- Bind the original stream to the established prepared occurrence readback
without using a narrower activity- or header-only check. -/
theorem fromOriginal_readback {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {events : List PoolStateEffects.SourcePoolOccurrenceEvents}
    (pool : Pool) (parentCount : Nat) (source : MixedBlockProjection.Source sha hash cursor projection)
    (binding : prepared.block = projection.block)
    (readback : PoolStateEffects.SourcePoolEventReadback prepared events) :
    (fromOriginal pool parentCount projection).map Occurrence.value =
      events.flatMap (eventCommitments pool) := by
  rw [show events = _ from readback, event_values, binding]
  exact fromOriginal_commitments pool parentCount source

private theorem commitments_length (pool : Pool) (transactions : List Transaction) :
    (transactions.flatMap (transactionCommitments pool)).length =
      (transactions.map fun tx => Historical.actionCount (transactionBundle pool tx)).sum := by
  induction transactions with
  | nil => rfl
  | cons tx rest ih =>
      cases bundle : transactionBundle pool tx <;>
        simp [transactionCommitments, bundleCommitments, Historical.actionCount, bundle, ih]

/-- Count agreement with the same checked preparation, independent of whether
some commitments are equal, or whether the output flag was disabled. -/
theorem fromOriginal_count {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    (pool : Pool) (parentCount : Nat) (source : MixedBlockProjection.Source sha hash cursor projection)
    (binding : prepared.block = projection.block)
    (preparedFold : SourcePreparedFold prepared.before prepared.block prepared) :
    (fromOriginal pool parentCount projection).length =
      match pool with
      | .orchard => prepared.orchardCommitments
      | .ironwood => prepared.ironwoodCommitments := by
  have size := congrArg List.length (fromOriginal_commitments pool parentCount source)
  rw [List.length_map, commitments_length, ← binding] at size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, orchard, ironwood⟩ :=
    preparedFold
  cases pool with
  | orchard => exact size.trans orchard.symm
  | ironwood => exact size.trans ironwood.symm

private theorem component_source {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {pool : Pool} {tx : Nat} {transaction : Zcash.Transaction.Supported.View}
    {bundle : WireV5.View} (wire : Zcash.Block.Supported.ViewWireSpec cursor block next)
    (txAt : block.transactions[tx]? = some transaction)
    (chosen : component pool transaction = some bundle) :
    ∃ first last, WireV5.ViewWireSpec first bundle last ∧ first.bytes = cursor.bytes := by
  cases transaction with
  | legacy | v3 | v4 => simp [component] at chosen
  | v5 view =>
      cases pool with
      | ironwood => simp [component] at chosen
      | orchard =>
          simp only [component, Option.some.injEq] at chosen
          subst bundle
          obtain ⟨source, bytes, _, _⟩ := wire.v5_transaction_at txAt
          obtain ⟨origin, start, stop, envelopeEnd, envelope, _, body⟩ := source
          have front : Zcash.Transaction.V5.FrontWireSpec view.cursor view view.next :=
            ⟨origin, start, stop, envelopeEnd, envelope, body⟩
          obtain ⟨first, source, same, _⟩ := front.orchard_source
          exact ⟨first, view.next, source, same.trans bytes⟩
  | v6 view =>
      obtain ⟨source, bytes, _, _⟩ := wire.v6_transaction_at txAt
      obtain ⟨middle, front, ironwood⟩ := source.pool_source
      cases pool with
      | orchard =>
          simp only [component, Option.some.injEq] at chosen
          subst bundle
          obtain ⟨first, orchard, same, _⟩ := front.orchard_source
          exact ⟨first, middle, orchard, same.trans bytes⟩
      | ironwood =>
          simp only [component, Option.some.injEq] at chosen
          subst bundle
          exact ⟨middle, view.next, ironwood, front.advances.2.1.trans bytes⟩

private theorem selected_eq_some {pool : Pool} {transaction : Zcash.Transaction.Supported.View}
    {bundle : WireV5.View} {tail : WireV5.Tail.View}
    (picked : selected pool transaction = some (bundle, tail)) :
    component pool transaction = some bundle ∧ bundle.tail = some tail := by
  unfold selected at picked
  cases chosen : component pool transaction with
  | none => simp [chosen] at picked
  | some source =>
      cases present : source.tail with
      | none => simp [chosen, present] at picked
      | some flags =>
          simp [chosen, present] at picked
          obtain ⟨rfl, rfl⟩ := picked
          exact ⟨rfl, present⟩

/-- Every indexed Action in an actual serialized component has a selected
tail. The extractor cannot lose a real Action through the absent-tail case. -/
theorem originalSite_of_actionAt {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {pool : Pool} {tx index : Nat} {transaction : Zcash.Transaction.Supported.View}
    {bundle : WireV5.View} {action : WireV5.Action.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor block next)
    (txAt : block.transactions[tx]? = some transaction)
    (chosen : component pool transaction = some bundle)
    (actionAt : bundle.actions[index]? = some action) :
    ∃ tail, OriginalSite pool block tx index tail action := by
  obtain ⟨_, _, source, _⟩ := component_source wire txAt chosen
  obtain ⟨_, _, _, _, tails⟩ := source
  cases actions : bundle.actions with
  | nil => simp [actions] at actionAt
  | cons first rest =>
      cases present : bundle.tail with
      | none => simp [actions, present] at tails
      | some tail =>
          exact ⟨tail, transaction, bundle, txAt, by simp [selected, chosen, present], actionAt⟩

private theorem action_cmx_source {first last : Cursor} {action : WireV5.Action.View}
    (wire : WireV5.Action.ViewWireSpec first action last) :
    (cmxSpan action).ValidFor first.bytes ∧
      (cmxSpan action).extract first.bytes = action.cmx.toWireBytes := by
  obtain ⟨start, _, afterCv, afterNullifier, afterRk, afterCmx, _, _, cv, nf, rk, cmx, _⟩ := wire
  obtain ⟨_, cvLE, _⟩ := cv
  obtain ⟨_, nfLE, _⟩ := nf
  obtain ⟨_, rkLE, _⟩ := rk
  have leading := (cvLE.1.compose nfLE.1).compose rkLE.1
  have raw := cmx.source_extract_eq_toWireBytes
  obtain ⟨_, cmxLE, _⟩ := cmx
  have bytes := leading.bytes_eq
  have left := leading.position_eq
  have right := cmxLE.1.position_eq
  have valid := cmxLE.1.nextValid
  have fits := valid.2
  rw [cmxLE.1.bytes_eq, bytes] at fits
  constructor
  · simp only [Span.ValidFor, cmxSpan]
    have stopLe := valid.1
    omega
  · simpa only [cmxSpan, Span.extract, start, left, right, bytes, Nat.add_assoc] using raw

/-- An indexed Action's `cmx` is the exact little-endian wire field at its
32-byte span in the original backing block. No curve-field bound is inferred. -/
theorem OriginalSite.readback {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {pool : Pool} {tx index : Nat} {tail : WireV5.Tail.View} {action : WireV5.Action.View}
    (site : OriginalSite pool block tx index tail action)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor block next) :
    (cmxSpan action).ValidFor cursor.bytes ∧
      (cmxSpan action).extract cursor.bytes = action.cmx.toWireBytes := by
  obtain ⟨transaction, bundle, atTx, picked, atAction⟩ := site
  obtain ⟨first, _, source, bytes⟩ :=
    component_source wire atTx (selected_eq_some picked).1
  obtain ⟨_, _, _, actions, _⟩ := source
  obtain ⟨actionStart, _, actionWire, same, _, _, _⟩ :=
    actions.at_index WireV5.Action.elementMinimum atAction
  simpa only [same, bytes] using action_cmx_source actionWire

/-- The exact mixed block source rules out fabricated wire values and spans
on every emitted occurrence, not merely on the projected commitment list. -/
theorem fromOriginal_wire {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection}
    {pool : Pool} {parentCount localIndex : Nat} {occurrence : Occurrence}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (found : (fromOriginal pool parentCount projection)[localIndex]? = some occurrence) :
    occurrence.cmxSpan.ValidFor cursor.bytes ∧
      occurrence.cmxSpan.extract cursor.bytes = occurrence.value.toWireBytes := by
  obtain ⟨_, _, site, _, _, span, value, _⟩ := fromOriginal_at found
  obtain ⟨plan, transactions, wire, _, _, assembled⟩ := source
  subst projection
  rw [span, value]
  exact site.readback wire

/-- Match one original Action ordinal to the same ordinal in a prepared
event, using the singleton full-transaction role of that exact occurrence. -/
theorem OriginalSite.event_at {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {block : Zcash.Block.Supported.View}
    {pool : Pool} {tx index : Nat} {tail : WireV5.Tail.View} {action : WireV5.Action.View}
    {planned : MixedBlockProjection.PlannedTransaction} {transaction : Transaction}
    {event : PoolStateEffects.SourcePoolOccurrenceEvents}
    (site : OriginalSite pool block tx index tail action)
    (indexed : block.transactions[tx]? = some planned.view)
    (roles : MixedBlockProjection.TransactionSource sha hash tx [planned] [transaction])
    (atEvent : (PoolStateEffects.sourcePoolOccurrences tx [transaction]).head? = some event) :
    (eventCommitments pool event)[index]? = some action.cmx := by
  have singleton : PoolStateEffects.sourcePoolOccurrences tx [transaction] = [event] := by
    simp only [PoolStateEffects.sourcePoolOccurrences, List.head?_cons, Option.some.injEq] at atEvent ⊢
    rw [atEvent]
  have values := event_values pool tx [transaction]
  rw [singleton] at values
  obtain ⟨view, bundle, atTx, picked, atAction⟩ := site
  have same := Option.some.inj (atTx.symm.trans indexed)
  subst view
  have wireValues := transactionSource_commitments pool roles
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    at values wireValues
  rw [values, ← wireValues, wireCommitments, picked, List.getElem?_map, atAction]
  rfl

end Zcash.Validation.Historical.NoteTreeOccurrences
