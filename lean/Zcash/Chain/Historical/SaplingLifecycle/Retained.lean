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
open CheckedHistory (AcceptedOccurrence)

/-- The creator of an indexed Output in a prefix of a retained path. A
matching projection is insufficient: this call uses the original bytes,
parent, receipt time and complete accepted result of the indexed edge. -/
structure RetainedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (path : Branch.Path) (blocks : List AcceptedOccurrence) (site : SaplingOutputCoordinate)
    (edge : Branch.Edge) (call : SaplingCreatorCall) : Prop where
  withinPath : blocks <+: Branch.occurrences path
  owned : path.records.reverse[site.blockIndex]? = some edge
  parent : call.parent = edge.before
  raw : site.block.raw = edge.source.raw
  time : call.time = edge.source.receivedAt
  result : call.result = edge.result
  projected : SelectedSaplingCreator sha hash blocks site call

/-- Identify the V4 creator directly from the retained edge's own view. -/
theorem RetainedSaplingCreator.v4 {sha hash path blocks site edge call view}
    (selected : RetainedSaplingCreator sha hash path blocks site edge call)
    (indexed : edge.result.commitments.projection.view.transactions[site.ordinal]? = some (.v4 view)) :
    ∃ source receipt plan, call.verification = .v4 source receipt plan ∧ source.transaction = view :=
  selected.projected.v4 selected.projected.observed.observation.source.1.1.commitments.projection
    (selected.result.symm ▸ indexed)

structure VerifiedRetainedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (path : Branch.Path) (blocks : List AcceptedOccurrence) (position : Nat) (leaf : BaseField)
    (site : SaplingOutputCoordinate) (edge : Branch.Edge) (call : SaplingCreatorCall)
    (model : SaplingCreatorModel) (assignment : Witnesses) (w : OutputWitness) : Prop where
  callAt : RetainedSaplingCreator sha hash path blocks site edge call
  verified : VerifiedSaplingCreator sha hash blocks position leaf site call model assignment w

theorem RetainedSaplingCreator.verify {sha hash path blocks position leaf site edge call model}
    (selected : RetainedSaplingCreator sha hash path blocks site edge call)
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (events : SaplingCreatorEvents model call) :
    ∃ assignment w, VerifiedRetainedSaplingCreator sha hash path blocks position leaf site edge call model assignment w := by
  obtain ⟨assignment, w, verified⟩ := origin.verifyCreator selected.projected events
  exact ⟨assignment, w, selected, verified⟩

theorem VerifiedRetainedSaplingCreator.openingOrFailure {sha hash path blocks site edge call model assignment opening}
    {inputs : SpendInputs} {w : SpendWitness}
    (creator : VerifiedRetainedSaplingCreator sha hash path blocks w.path.position.toNat w.oldCommitment.u
      site edge call model assignment opening)
    (spend : SpendMeaning Coordinates.group Concrete.primitives inputs w) :
    SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨
      SaplingOpening.BindingFailure opening w := by
  have leaf := (decodeBase_encodeBase w.oldCommitment.u).trans (congrArg some creator.verified.commitment.symm)
  rw [← creator.verified.origin.encoded] at leaf
  exact SaplingOpening.openingOrFailure creator.verified.meaning spend leaf creator.verified.origin.encoded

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
      FixedSaplingStep sha hash tree edge.before edge.source.raw edge.source.receivedAt edge.result ∧
      edge.before.profile = path.state.profile := by
  induction history with
  | genesis _ => simp at owned
  | @step parent issued input result prior seen ih =>
    simp only [List.reverse_cons] at owned
    by_cases earlier : heightIndex < parent.records.reverse.length
    · rw [List.getElem?_append_left earlier] at owned
      have fits : heightIndex ≤ (parent.records.reverse.map Branch.occurrence).length := by simpa using earlier.le
      simp only [Branch.occurrences, List.reverse_cons, List.map_append, List.take_append_of_le_length fits]
      obtain ⟨history, observed, profile⟩ := ih owned
      exact ⟨history, observed, profile.trans seen.sapling.frame.1.symm⟩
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
      exact ⟨prior.sapling, seen.sapling, seen.sapling.frame.1.symm⟩

/-- A prefix can restrict eligible Output coordinates but cannot change which
full edge is retained at one of those coordinates. -/
theorem SaplingOutputAt.selectRetainedCreator {blocks position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (history : Branch.BranchHistory sha hash sinsemilla tree path)
    (withinPath : blocks <+: Branch.occurrences path)
    (initial : InitialRootAgreement tree path.state.profile) :
    ∃ edge call, RetainedSaplingCreator sha hash path blocks site edge call := by
  have within := (List.getElem?_eq_some_iff.mp origin.atBlock).1
  obtain ⟨suffix, same⟩ := withinPath
  have atBlock : (Branch.occurrences path)[site.blockIndex]? = some site.block := by
    rw [← same, List.getElem?_append_left within]
    exact origin.atBlock
  have take : (Branch.occurrences path).take site.blockIndex = blocks.take site.blockIndex := by
    rw [← same, List.take_append_of_le_length within.le]
  simp only [Branch.occurrences, List.getElem?_map] at atBlock
  cases owned : path.records.reverse[site.blockIndex]? with
  | none => simp [owned] at atBlock
  | some edge =>
    have occurrence : Branch.occurrence edge = site.block := by simpa only [owned, Option.map_some, Option.some.injEq] using atBlock
    have raw : site.block.raw = edge.source.raw := congrArg AcceptedOccurrence.raw occurrence.symm
    obtain ⟨prior, observed, profile⟩ := retainedObservation history owned
    have owner : saplingRecord edge.before site.block.raw edge.result = site.block := by
      rw [raw]
      exact occurrence
    obtain ⟨call, parent, time, result, selected⟩ :=
      origin.selectCreatorAtStep (take ▸ prior) (raw.symm ▸ observed) owner (profile.symm ▸ initial)
    exact ⟨edge, call, ⟨suffix, same⟩, owned, parent, raw, time, result, selected⟩

/-- Select an Output in the actual retained path, without a Spend or a
publication premise. -/
theorem retainedSaplingCreator {position leaf site}
    (history : Branch.BranchHistory sha hash sinsemilla tree path)
    (initial : InitialRootAgreement tree path.state.profile)
    (origin : SaplingOutputAt sha hash (Branch.occurrences path) position leaf site) :
    ∃ edge call, RetainedSaplingCreator sha hash path (Branch.occurrences path) site edge call :=
  origin.selectRetainedCreator history ⟨[], List.append_nil _⟩ initial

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
  obtain ⟨prior, observed, _⟩ := retainedObservation history owned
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

/-- At the Spend's chosen historical registration, obtain the creator's
original verification transcript and opening without assuming events for
any other execution with the same projected block. -/
theorem matchCreator {n cut} {v4 : SaplingV4.ProofModel}
    (atCut : RetainedSaplingAnchor sha hash ((Branch.occurrences path).take heightIndex) edge.before
      spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree edge.before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    (events : ∀ site creatorEdge creator,
      SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site →
      RetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n) site creatorEdge creator →
      SaplingCreatorEvents (model.creatorModel v4) creator) :
    ∃ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator (model.creatorModel v4) ws opening ∧
      (SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨ SaplingOpening.BindingFailure opening w) := by
  obtain ⟨site, origin⟩ := (selected.accepted.originOrCollision atCut positive).resolve_right noCollision
  have profile := (retainedObservation selected.history selected.owned).2.2
  obtain ⟨creatorEdge, creator, chosen⟩ :=
    origin.selectRetainedCreator selected.history ((List.take_prefix _ _).trans (List.take_prefix _ _)) (profile ▸ initial)
  obtain ⟨ws, opening, verified⟩ := chosen.verify origin (events site creatorEdge creator origin chosen)
  exact ⟨site, creatorEdge, creator, ws, opening, verified, verified.openingOrFailure selected.accepted.meaning⟩

/-- Ordinary opening and accounting use the same selected Spend assignment,
with verification premises scoped to its actual retained creator. -/
theorem consume {n cut} {v4 : SaplingV4.ProofModel}
    (atCut : RetainedSaplingAnchor sha hash ((Branch.occurrences path).take heightIndex) edge.before
      spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree edge.before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    (events : ∀ site creatorEdge creator,
      SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site →
      RetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n) site creatorEdge creator →
      SaplingCreatorEvents (model.creatorModel v4) creator)
    (unambiguous : ∀ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator (model.creatorModel v4) ws opening →
      ¬ SaplingOpening.ExtractionAmbiguity opening w)
    (binding : ∀ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator (model.creatorModel v4) ws opening →
      ¬ SaplingOpening.BindingFailure opening w) :
    ∃ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator (model.creatorModel v4) ws opening ∧
      SaplingOpening.Agrees opening w ∧ edge.before.sapling.nullifiers[spend.nullifier]? = none ∧
      Concrete.SpendEquations call.inputs w ∧ spend.nullifier = (Concrete.derive w).nullifier ∧
      RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message (call.signature.extract edge.source.raw) ∧
      AccountedSaplingUse sha hash ((Branch.occurrences path).take heightIndex) edge.before edge.source.raw
        edge.source.receivedAt edge.result ordinal tx transaction call.source call.receipt call.plan ∧
      tx.saplingBalance = assignment.net ∧
      let txs := edge.result.commitments.projection.block.transactions
      edge.after.sapling.valueBalance = edge.before.sapling.valueBalance -
        ((txs.take ordinal).map Transaction.saplingBalance).sum - assignment.net -
        ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨site, creatorEdge, creator, ws, opening, verified, outcome⟩ :=
    selected.matchCreator atCut initial positive noCollision events
  have agree := outcome.resolve_right fun failure =>
    failure.elim (unambiguous _ _ _ _ _ verified) (binding _ _ _ _ _ verified)
  have accepted := selected.accepted
  exact ⟨site, creatorEdge, creator, ws, opening, verified, agree, accepted.freshParent, accepted.equations,
    accepted.nullifier, accepted.signatureValid, accepted.selected.accounting, accepted.transactionAccounting.1,
    accepted.installedBalance⟩

/-- Two verified uses of the same original creator call get the same indexed
opening from the same extractor. Its creator position is inherited from the
shared chronological path even if the Spends chose different anchor cuts. -/
theorem excludesVerifiedSameNote {j edge' ord' i' tx' view' spend' call' ws' w'}
    (other : RetainedSaplingLifecycle sha hash sinsemilla path j edge' ord' i' tx' view' spend' call' model ws' w')
    (distinct : (⟨heightIndex, ordinal, index⟩ : SaplingRepeat.Coordinate) ≠ ⟨j, ord', i'⟩)
    {n n' : Nat} {site : SaplingOutputCoordinate} {creatorEdge : Branch.Edge} {creator : SaplingCreatorCall} {a b : Witnesses}
    {first second : OutputWitness} {v4 : SaplingV4.ProofModel}
    (creation : VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
      w.path.position.toNat w.oldCommitment.u site creatorEdge creator (model.creatorModel v4) a first)
    (otherCreation : VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take j).take n')
      w'.path.position.toNat w'.oldCommitment.u site creatorEdge creator (model.creatorModel v4) b second)
    (opening : SaplingOpening.Agrees first w) (otherOpening : SaplingOpening.Agrees second w')
    (keys : SaplingNullifier.KeyConsistent w w') : False := by
  have sameAssignment := Option.some.inj (creation.verified.returned.symm.trans otherCreation.verified.returned)
  have atSecond := otherCreation.verified.opening.atWitness
  rw [← sameAssignment] at atSecond
  have sameOpening := Option.some.inj (creation.verified.opening.atWitness.symm.trans atSecond)
  have liftPosition {m k : Nat} {pos : Nat} {leaf : BaseField}
      (origin : SaplingOutputAt sha hash (((Branch.occurrences path).take m).take k) pos leaf site) :
      saplingPosition ((Branch.occurrences path).take site.blockIndex) site.block.block site.ordinal site.index = pos := by
    have fits := (List.getElem?_eq_some_iff.mp origin.atBlock).1
    simp only [List.length_take] at fits
    have leK : site.blockIndex ≤ k := by omega
    have leM : site.blockIndex ≤ m := by omega
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_min.mpr ⟨leK, leM⟩)] using origin.positionEq
  have samePosition := (liftPosition otherCreation.verified.origin).symm.trans (liftPosition creation.verified.origin)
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
  obtain ⟨prior, observed, _⟩ := retainedObservation history owned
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

/-- Select and verify the actual creator for this V4 Spend's own anchor.
The creator proof assumptions concern only its exact retained call. -/
theorem matchCreator {n cut} {creatorModel : SaplingCreatorModel}
    (atCut : RetainedSaplingAnchor sha hash ((Branch.occurrences path).take heightIndex) edge.before
      spend.anchor v4Call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree edge.before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    (events : ∀ site creatorEdge creator,
      SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site →
      RetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n) site creatorEdge creator →
      SaplingCreatorEvents creatorModel creator) :
    ∃ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator creatorModel ws opening ∧
      (SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨ SaplingOpening.BindingFailure opening w) := by
  obtain ⟨site, origin⟩ := (selected.accepted.originOrCollision atCut positive).resolve_right noCollision
  have profile := (retainedObservation selected.history selected.owned).2.2
  obtain ⟨creatorEdge, creator, chosen⟩ :=
    origin.selectRetainedCreator selected.history ((List.take_prefix _ _).trans (List.take_prefix _ _)) (profile ▸ initial)
  obtain ⟨ws, opening, verified⟩ := chosen.verify origin (events site creatorEdge creator origin chosen)
  exact ⟨site, creatorEdge, creator, ws, opening, verified, verified.openingOrFailure selected.accepted.meaning⟩

/-- The ordinary V4 case reads the selected creator opening, and accounts
for the same witness assignment that supplied the retained Spend. -/
theorem consume {n cut} {creatorModel : SaplingCreatorModel}
    (atCut : RetainedSaplingAnchor sha hash ((Branch.occurrences path).take heightIndex) edge.before
      spend.anchor v4Call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree edge.before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    (events : ∀ site creatorEdge creator,
      SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site →
      RetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n) site creatorEdge creator →
      SaplingCreatorEvents creatorModel creator)
    (unambiguous : ∀ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator creatorModel ws opening →
      ¬ SaplingOpening.ExtractionAmbiguity opening w)
    (binding : ∀ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator creatorModel ws opening →
      ¬ SaplingOpening.BindingFailure opening w) :
    ∃ site creatorEdge creator ws opening,
      VerifiedRetainedSaplingCreator sha hash path (((Branch.occurrences path).take heightIndex).take n)
        w.path.position.toNat w.oldCommitment.u site creatorEdge creator creatorModel ws opening ∧
      SaplingOpening.Agrees opening w ∧ edge.before.sapling.nullifiers[spend.nullifier]? = none ∧
      Concrete.SpendEquations v4Call.inputs w ∧ spend.nullifier = (Concrete.derive w).nullifier ∧
      SaplingV4.SpendValid v4Call.transcript.source.policy Coordinates.group red v4Call.inputs.rk
        v4Call.transcript.plan.message (v4Call.row.spendAuthSigSpan.extract edge.source.raw) ∧
      (∀ previous, (PoolEffects.sourceContributions tx previous).sapling.delta = -assignment.net) ∧
      let txs := edge.result.commitments.projection.block.transactions
      edge.after.sapling.valueBalance = edge.before.sapling.valueBalance -
        ((txs.take ordinal).map Transaction.saplingBalance).sum - assignment.net -
        ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨site, creatorEdge, creator, ws, opening, verified, outcome⟩ :=
    selected.matchCreator atCut initial positive noCollision events
  have agree := outcome.resolve_right fun failure =>
    failure.elim (unambiguous _ _ _ _ _ verified) (binding _ _ _ _ _ verified)
  have accepted := selected.accepted
  exact ⟨site, creatorEdge, creator, ws, opening, verified, agree, accepted.freshParent, accepted.equations,
    accepted.nullifier, accepted.signatureValid, accepted.transactionAccounting.2, accepted.installedBalance⟩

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
    let path := (Selection.publish check s key).book.current.active
    ∃ edge call, RetainedSaplingCreator p.sha p.blake path (Branch.occurrences path) site edge call := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Selection.publication managed sound success
  have history : Branch.BranchHistory p.sha p.blake p.sinsemilla tree (Selection.publish check s key).book.current.active :=
    fixed ▸ checked
  exact retainedSaplingCreator history initial origin

end Zcash.Validation.Historical.UtxoProvenance
