module

public import Zcash.Chain.Historical.SaplingLifecycle.Consumption
public import Zcash.Chain.Historical.SaplingLifecycle.Repeat
public import Zcash.Chain.Historical.SaplingLifecycle.V4Accepted
public import Zcash.Chain.Historical.SelectionProofs
public import Zcash.Chain.Historical.BranchSourceProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization (Algorithms BalanceModel Witnesses)
open ActionAuthorization (TxView)

/-- The selected original edge and its original parent are taken from one
particular certified chronological path, not identified by a matching root. -/
structure RetainedSaplingLifecycle (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (path : Branch.Path) (heightIndex : Nat) (edge : Branch.Edge)
    (ordinal index : Nat) (tx : Transaction) (transaction : TxView) (spend : Zcash.Pools.Sapling.Spend)
    (call : SaplingSpendCall) (model : BalanceModel) (assignment : Witnesses) (w : SpendWitness) : Prop where
  history : Branch.BranchHistory sha hash sinsemilla tree path
  owned : path.records.reverse[heightIndex]? = some edge
  accepted : AcceptedSaplingLifecycle sha hash ((Branch.occurrences path).take heightIndex)
    edge.before edge.source.raw edge.source.receivedAt edge.result ordinal index tx transaction spend call model assignment w

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {sinsemilla : Sinsemilla}
  {path : Branch.Path} {edge : Branch.Edge} {heightIndex ordinal index : Nat}
  {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {call : SaplingSpendCall} {model : BalanceModel} {assignment : Witnesses} {w : SpendWitness}

private theorem retainedObservation (history : Branch.BranchHistory sha hash sinsemilla tree path)
    (owned : path.records.reverse[heightIndex]? = some edge) :
    FixedSaplingHistory sha hash tree ((Branch.occurrences path).take heightIndex) edge.before ∧
      FixedSaplingStep sha hash tree edge.before edge.source.raw edge.source.receivedAt edge.result := by
  induction history with
  | genesis _ => simp at owned
  | @step parent issued input result prior seen ih =>
    simp only [List.reverse_cons] at owned
    by_cases earlier : heightIndex < parent.records.reverse.length
    · rw [List.getElem?_append_left earlier] at owned
      have fits : heightIndex ≤ (parent.records.reverse.map Branch.occurrence).length := by simpa using earlier.le
      simp only [Branch.occurrences, List.reverse_cons, List.map_append, List.take_append_of_le_length fits]
      exact ih owned
    · have last : heightIndex = parent.records.reverse.length := by
        have lt := (List.getElem?_eq_some_iff.mp owned).1
        simp only [List.length_append, List.length_singleton] at lt
        omega
      subst heightIndex
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at owned
      subst edge
      have size : parent.records.reverse.length = (parent.records.reverse.map Branch.occurrence).length := by simp
      simp only [Branch.occurrences, List.reverse_cons, List.map_append]
      rw [List.take_append_of_le_length size.le, List.take_of_length_le size.ge]
      exact ⟨prior.sapling, seen.sapling⟩

/-- Select the actual original Spend in a retained edge. The history used
for its anchor and accounting is the edge's prefix, not the later tip. -/
theorem retainedSaplingLifecycle (history : Branch.BranchHistory sha hash sinsemilla tree path)
    (owned : path.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : edge.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (atRow : tx.saplingSpends[index]? = some spend)
    (concrete : model.primitives = Concrete.primitives) (protocol : model.Protocol Coordinates.group)
    (events : SaplingEventsAt model hash edge.result edge.source.raw ordinal) :
    ∃ call assignment w,
      RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model assignment w := by
  obtain ⟨prior, observed⟩ := retainedObservation history owned
  obtain ⟨call, assignment, w, accepted⟩ := observed.lifecycle prior initial atTx indexed atRow concrete protocol events
  exact ⟨call, assignment, w, history, owned, accepted⟩

/-- Select an occurrence in the certified path returned by this successful
publication. In particular the premise cannot select an abandoned suffix
by equality of state heights, roots, or source transaction IDs. -/
theorem publishedSaplingLifecycle {p : Branch.Interpreters} {root : Branch.Path} {s : Selection.Book}
    {check : Branch.Checker Id} {key : Selection.Ticket}
    (managed : Selection.Managed p root s) (sound : Branch.Refines p check)
    (fixed : p.pedersen = tree) (success : (Selection.publish check s key).status = .published)
    (owned : (Selection.publish check s key).book.current.active.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : edge.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (atRow : tx.saplingSpends[index]? = some spend)
    (concrete : model.primitives = Concrete.primitives) (protocol : model.Protocol Coordinates.group)
    (events : SaplingEventsAt model p.blake edge.result edge.source.raw ordinal) :
    ∃ call assignment w, RetainedSaplingLifecycle p.sha p.blake p.sinsemilla
      (Selection.publish check s key).book.current.active heightIndex edge ordinal index tx transaction spend
        call model assignment w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Selection.publication managed sound success
  have history : Branch.BranchHistory p.sha p.blake p.sinsemilla tree (Selection.publish check s key).book.current.active :=
    fixed ▸ checked
  exact retainedSaplingLifecycle history owned initial atTx indexed atRow concrete protocol events

private theorem forwardPrefix {base tip : Branch.Path} {suffix : List Branch.Edge}
    (extension : Branch.Forward sha hash sinsemilla tree base suffix tip)
    (within : heightIndex < base.records.length) :
    tip.records.reverse[heightIndex]? = base.records.reverse[heightIndex]? ∧
      (Branch.occurrences tip).take heightIndex = (Branch.occurrences base).take heightIndex := by
  have records : tip.records.reverse = base.records.reverse ++ suffix := by
    simp [extension.records, List.reverse_append]
  have lt : heightIndex < base.records.reverse.length := by simpa using within
  have le : heightIndex ≤ (base.records.reverse.map Branch.occurrence).length := by simpa using within.le
  exact ⟨by rw [records, List.getElem?_append_left lt],
    by simp only [Branch.occurrences, records, List.map_append, List.take_append_of_le_length le]⟩

private theorem cutHistory {base suffix tip}
    (retained : Branch.Suffix base suffix tip) (history : Branch.BranchHistory sha hash sinsemilla tree tip) :
    Branch.BranchHistory sha hash sinsemilla tree base := by
  induction retained with
  | here => exact history
  | @next earlier parent issued source result _ ih =>
    apply ih
    generalize same : (⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ : Branch.Path) =
      tip at history
    cases history with
    | genesis _ => simpa using congrArg Branch.Path.records same
    | @step previous _ _ _ prior _ =>
      have records := List.cons.inj (congrArg Branch.Path.records same)
      have state := congrArg Branch.Edge.before records.1
      have parents : parent = previous := by
        cases parent
        cases previous
        simp_all
      exact parents.symm ▸ prior

namespace RetainedSaplingLifecycle

variable (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction
  spend call model assignment w)
include selected

theorem insertion : SaplingRepeat.Insertion (Branch.occurrences path) ⟨heightIndex, ordinal, index⟩ spend := by
  refine ⟨Branch.occurrence edge, tx, ?_, selected.accepted.atTx, selected.accepted.atRow⟩
  simp only [Branch.occurrences, List.getElem?_map, selected.owned, Option.map_some]

/-- Keep the same indexed call, assignment and witness along a connected
checked extension, without extracting anything again. -/
theorem extend {suffix tip} (extension : Branch.Forward sha hash sinsemilla tree path suffix tip) :
    RetainedSaplingLifecycle sha hash sinsemilla tip heightIndex edge ordinal index tx transaction
      spend call model assignment w := by
  have within : heightIndex < path.records.length := by
    simpa using (List.getElem?_eq_some_iff.mp selected.owned).1
  obtain ⟨owned, prior⟩ := forwardPrefix extension within
  exact ⟨extension.history selected.history, owned.trans selected.owned, prior.symm ▸ selected.accepted⟩

/-- Reuse the complete certificate on a retained cut of this path, provided
its chronological records still include the spending edge. -/
theorem cut {base suffix} (retained : Branch.Forward sha hash sinsemilla tree base suffix path)
    (within : heightIndex < base.records.length) :
    RetainedSaplingLifecycle sha hash sinsemilla base heightIndex edge ordinal index tx transaction
      spend call model assignment w := by
  obtain ⟨owned, prior⟩ := forwardPrefix retained within
  exact ⟨cutHistory retained.suffix selected.history, owned.symm.trans selected.owned, prior ▸ selected.accepted⟩

/-- Connected extension, including any intervening MMR epoch change, retains
this exact original coordinate and its concrete nullifier in the current inventory. -/
theorem persists {suffix tip} (extension : Branch.Forward sha hash sinsemilla tree path suffix tip) :
    SaplingRepeat.Insertion (Branch.occurrences tip) ⟨heightIndex, ordinal, index⟩ spend ∧
      tip.state.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier := by
  have extended := selected.extend extension
  have inserted := extended.insertion
  refine ⟨inserted, ?_⟩
  rw [← extended.accepted.nullifier]
  have inv := extended.history.inventories.1
  apply (inv.nullifiers.contains_iff _).mpr
  obtain ⟨block, row, atBlock, atTx, atSpend⟩ := inserted
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨block, List.mem_of_getElem? atBlock,
    List.mem_flatMap.mpr ⟨row, List.mem_of_getElem? atTx, List.mem_of_getElem? atSpend⟩⟩)

/-- The comparison is scoped to two retained insertions in this same
certified path. The current inventory, not either anchor's, is decisive. -/
theorem excludesRepeat {j edge' ord' i' tx' view' spend' call' model' ws' w'}
    (other : RetainedSaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model' ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage w' :=
  SaplingRepeat.excludesRepeat selected.history.inventories.1 selected.insertion other.insertion distinct
    selected.accepted.nullifier other.accepted.nullifier

/-- Conditional same-note exclusion using a single actual creator opening at
its exact position. `KeyConsistent` is not implied by either signature. -/
theorem excludesSameNote {j edge' ord' i' tx' view' spend' call' model' ws' w'}
    (other : RetainedSaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model' ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩)
    {creator : OutputWitness} {notePosition : Nat}
    (opening : SaplingOpening.Agrees creator w) (otherOpening : SaplingOpening.Agrees creator w')
    (atPosition : w.path.position.toNat = notePosition) (otherAtPosition : w'.path.position.toNat = notePosition)
    (keys : SaplingNullifier.KeyConsistent w w') : False :=
  selected.excludesRepeat other distinct
    (SaplingNullifier.sameNotePreimage opening otherOpening atPosition otherAtPosition keys)

/-- Two verified uses of the same original creator call get the same indexed
opening from the same extractor. Its creator position is inherited from the
shared chronological path even if the Spends chose different anchor cuts. -/
theorem excludesVerifiedSameNote {j edge' ord' i' tx' view' spend' call' ws' w'}
    (other : RetainedSaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩)
    {n n' : Nat} {site : SaplingOutputCoordinate} {creator : SaplingCreatorCall} {a b : Witnesses}
    {first second : OutputWitness} {v4 : SaplingV4.ProofModel}
    (creation : VerifiedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n)
      w.path.position.toNat w.oldCommitment.u site creator (model.creatorModel v4) a first)
    (otherCreation : VerifiedSaplingCreator sha hash (((Branch.occurrences path).take j).take n')
      w'.path.position.toNat w'.oldCommitment.u site creator (model.creatorModel v4) b second)
    (opening : SaplingOpening.Agrees first w) (otherOpening : SaplingOpening.Agrees second w')
    (keys : SaplingNullifier.KeyConsistent w w') : False := by
  have sameAssignment := Option.some.inj (creation.returned.symm.trans otherCreation.returned)
  have atSecond := otherCreation.opening.atWitness
  rw [← sameAssignment] at atSecond
  have sameOpening := Option.some.inj (creation.opening.atWitness.symm.trans atSecond)
  have liftPosition {m k : Nat} {pos : Nat} {leaf : BaseField}
      (origin : SaplingOutputAt sha hash (((Branch.occurrences path).take m).take k) pos leaf site) :
      saplingPosition ((Branch.occurrences path).take site.blockIndex) site.block.block site.ordinal site.index = pos := by
    have fits := (List.getElem?_eq_some_iff.mp origin.atBlock).1
    simp only [List.length_take] at fits
    have leK : site.blockIndex ≤ k := by omega
    have leM : site.blockIndex ≤ m := by omega
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_min.mpr ⟨leK, leM⟩)] using origin.positionEq
  have samePosition := (liftPosition otherCreation.origin).symm.trans (liftPosition creation.origin)
  exact selected.excludesSameNote other distinct opening (sameOpening.symm ▸ otherOpening) rfl samePosition keys

end RetainedSaplingLifecycle

/-- An original V4 Spend in exactly this chronological branch and governed by
its own retained parent, even when a sibling repeats its anchor or amount. -/
structure RetainedV4SaplingLifecycle (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (path : Branch.Path) (heightIndex : Nat) (edge : Branch.Edge)
    (ordinal index : Nat) (tx : Transaction) (view : Zcash.Transaction.V4.View) (spend : Zcash.Pools.Sapling.Spend)
    (call : V4SaplingSpendCall) (model : SaplingV4.BalanceModel) (alg : Algorithms) (red : RedJubjubPrimitives)
    (assignment : Witnesses) (w : SpendWitness) : Prop where
  history : Branch.BranchHistory sha hash sinsemilla tree path
  owned : path.records.reverse[heightIndex]? = some edge
  accepted : AcceptedV4SaplingLifecycle sha hash ((Branch.occurrences path).take heightIndex)
    edge.before edge.source.raw edge.source.receivedAt edge.result ordinal index tx view spend call model alg red assignment w

section V4

variable {view : Zcash.Transaction.V4.View} {v4Call : V4SaplingSpendCall}
  {v4Model : SaplingV4.BalanceModel} {alg : Algorithms} {red : RedJubjubPrimitives}

theorem retainedV4SaplingLifecycle (history : Branch.BranchHistory sha hash sinsemilla tree path)
    (owned : path.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : edge.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (atRow : tx.saplingSpends[index]? = some spend)
    (events : SaplingV4EventsAt v4Model alg red sha hash edge.before edge.source.raw edge.source.receivedAt edge.result ordinal tx view) :
    ∃ call ws w,
      RetainedV4SaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx view spend call v4Model alg red ws w := by
  obtain ⟨prior, observed⟩ := retainedObservation history owned
  obtain ⟨call, ws, w, accepted⟩ := observed.lifecycleV4 prior initial atTx indexed atRow events
  exact ⟨call, ws, w, history, owned, accepted⟩

theorem publishedV4SaplingLifecycle {p : Branch.Interpreters} {root : Branch.Path} {s : Selection.Book}
    {check : Branch.Checker Id} {key : Selection.Ticket}
    (managed : Selection.Managed p root s) (sound : Branch.Refines p check)
    (fixed : p.pedersen = tree) (success : (Selection.publish check s key).status = .published)
    (owned : (Selection.publish check s key).book.current.active.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : edge.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (atRow : tx.saplingSpends[index]? = some spend)
    (events : SaplingV4EventsAt v4Model alg red p.sha p.blake edge.before edge.source.raw edge.source.receivedAt edge.result ordinal tx view) :
    ∃ call ws w, RetainedV4SaplingLifecycle p.sha p.blake p.sinsemilla
      (Selection.publish check s key).book.current.active heightIndex edge ordinal index tx view spend call v4Model alg red ws w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Selection.publication managed sound success
  have history : Branch.BranchHistory p.sha p.blake p.sinsemilla tree (Selection.publish check s key).book.current.active :=
    fixed ▸ checked
  exact retainedV4SaplingLifecycle history owned initial atTx indexed atRow events

namespace RetainedV4SaplingLifecycle

variable (selected : RetainedV4SaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx view
  spend v4Call v4Model alg red assignment w)
include selected

theorem insertion : SaplingRepeat.Insertion (Branch.occurrences path) ⟨heightIndex, ordinal, index⟩ spend := by
  refine ⟨Branch.occurrence edge, tx, ?_, selected.accepted.use.atTx, selected.accepted.atRow⟩
  simp only [Branch.occurrences, List.getElem?_map, selected.owned, Option.map_some]

theorem extend {suffix tip} (extension : Branch.Forward sha hash sinsemilla tree path suffix tip) :
    RetainedV4SaplingLifecycle sha hash sinsemilla tip heightIndex edge ordinal index tx view
      spend v4Call v4Model alg red assignment w := by
  have within : heightIndex < path.records.length := by
    simpa using (List.getElem?_eq_some_iff.mp selected.owned).1
  obtain ⟨owned, prior⟩ := forwardPrefix extension within
  exact ⟨extension.history selected.history, owned.trans selected.owned, prior.symm ▸ selected.accepted⟩

theorem cut {base suffix} (retained : Branch.Forward sha hash sinsemilla tree base suffix path)
    (within : heightIndex < base.records.length) :
    RetainedV4SaplingLifecycle sha hash sinsemilla base heightIndex edge ordinal index tx view
      spend v4Call v4Model alg red assignment w := by
  obtain ⟨owned, prior⟩ := forwardPrefix retained within
  exact ⟨cutHistory retained.suffix selected.history, owned.symm.trans selected.owned, prior ▸ selected.accepted⟩

/-- Repeat exclusion is a property of the installed history even across
formats. Compare against an already selected modern Spend, not another
extractor return for either transcript. -/
theorem excludesModernRepeat {j edge' ord' i' tx' view' spend' call' model' ws' w'}
    (other : RetainedSaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model' ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage w' :=
  SaplingRepeat.excludesRepeat selected.history.inventories.1 selected.insertion other.insertion distinct
    selected.accepted.nullifier other.accepted.nullifier

theorem excludesRepeat {j edge' ord' i' tx' view' spend' call' model' alg' red' ws' w'}
    (other : RetainedV4SaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model' alg' red' ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage w' :=
  SaplingRepeat.excludesRepeat selected.history.inventories.1 selected.insertion other.insertion distinct
    selected.accepted.nullifier other.accepted.nullifier

end RetainedV4SaplingLifecycle

end V4

/-- The selected original creator survives publication only when that exact
historical record occurs in the resulting active path. -/
theorem publishedSaplingCreator {p : Branch.Interpreters} {root : Branch.Path} {s : Selection.Book}
    {check : Branch.Checker Id} {key : Selection.Ticket} {position leaf site}
    (managed : Selection.Managed p root s) (sound : Branch.Refines p check)
    (fixed : p.pedersen = tree) (success : (Selection.publish check s key).status = .published)
    (initial : InitialRootAgreement tree (Selection.publish check s key).book.current.active.state.profile)
    (origin : SaplingOutputAt p.sha p.blake (Branch.occurrences (Selection.publish check s key).book.current.active)
      position leaf site) :
    ∃ call, SelectedSaplingCreator p.sha p.blake
      (Branch.occurrences (Selection.publish check s key).book.current.active) site call := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Selection.publication managed sound success
  have history : Branch.BranchHistory p.sha p.blake p.sinsemilla tree (Selection.publish check s key).book.current.active :=
    fixed ▸ checked
  exact origin.selectCreator history.sapling initial

end Zcash.Validation.Historical.UtxoProvenance
