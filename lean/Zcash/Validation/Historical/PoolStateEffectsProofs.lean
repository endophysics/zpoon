module

public import Zcash.Validation.Historical.PoolReceiptOwnership
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Chain.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical.PoolStateEffects

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical

/-- Fresh insertion composes in source order. -/
theorem SourceFreshEntries.append {table middle after : HashSet} {first second : List Hash32}
    (left : SourceFreshEntries table first middle)
    (right : SourceFreshEntries middle second after) :
    SourceFreshEntries table (first ++ second) after := by
  induction left with
  | empty => simpa using right
  | add present _ tail =>
      simp only [List.cons_append]
      exact .add present (tail right)

private theorem SourceOrdinaries.orchardFresh {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    SourceFreshEntries before.orchardNullifiers
      (transactions.flatMap fun transaction => SourceOrchardNullifiers transaction.orchard)
      after.orchardNullifiers := by
  induction source with
  | empty => exact .empty _
  | append step _ tail =>
      simpa using SourceFreshEntries.append step.orchardFresh tail

private theorem SourceOrdinaries.ironwoodFresh {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    SourceFreshEntries before.ironwoodNullifiers
      (transactions.flatMap fun transaction => SourceOrchardNullifiers transaction.ironwood)
      after.ironwoodNullifiers := by
  induction source with
  | empty => exact .empty _
  | append step _ tail =>
      simpa using SourceFreshEntries.append step.ironwoodFresh tail

private theorem SourceOrdinaries.orchardParentAnchors {state : State} {height : Nat}
    {before after : Fold} {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    ∀ transaction ∈ transactions, SourceOrchardBundleAnchor state transaction.orchard := by
  induction source with
  | empty => simp
  | append step _ tail =>
      intro transaction member
      rcases List.mem_cons.mp member with rfl | member
      · exact step.knownOrchard
      · exact tail transaction member

private theorem SourceOrdinaries.ironwoodParentAnchors {state : State} {height : Nat}
    {before after : Fold} {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    ∀ transaction ∈ transactions, SourceIronwoodBundleAnchor state transaction.ironwood := by
  induction source with
  | empty => simp
  | append step _ tail =>
      intro transaction member
      rcases List.mem_cons.mp member with rfl | member
      · exact step.knownIronwood
      · exact tail transaction member

private theorem SourcePreparedFold.orchardFresh {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    SourceFreshEntries prepared.before.orchard.nullifiers
      (prepared.block.transactions.flatMap fun transaction => SourceOrchardNullifiers transaction.orchard)
      prepared.candidateOrchardNullifiers := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  rw [transactions, candidateOrchard]
  exact SourceFreshEntries.append orchardFresh (SourceOrdinaries.orchardFresh ordinaries)

private theorem SourcePreparedFold.ironwoodFresh {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    SourceFreshEntries prepared.before.ironwood.nullifiers
      (prepared.block.transactions.flatMap fun transaction => SourceOrchardNullifiers transaction.ironwood)
      prepared.candidateIronwoodNullifiers := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  rw [transactions, candidateIronwood]
  exact SourceFreshEntries.append ironwoodFresh (SourceOrdinaries.ironwoodFresh ordinaries)

private theorem SourcePreparedFold.orchardParentAnchors {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    SourceOrchardParentAnchors prepared := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  intro transaction member
  rw [transactions] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact orchardAnchor
  · exact SourceOrdinaries.orchardParentAnchors ordinaries _ member

private theorem SourcePreparedFold.ironwoodParentAnchors {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    SourceIronwoodParentAnchors prepared := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  intro transaction member
  rw [transactions] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact ironwoodAnchor
  · exact SourceOrdinaries.ironwoodParentAnchors ordinaries _ member

private theorem orchardCommitmentLength (transactions : List Transaction) :
    (transactions.flatMap fun transaction =>
      match transaction.orchard with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment).length =
    (transactions.map fun transaction =>
      Zcash.Pools.Orchard.Historical.actionCount transaction.orchard).sum := by
  induction transactions with
  | nil => simp
  | cons transaction transactions tail =>
      cases orchard : transaction.orchard <;>
        simp [orchard, Zcash.Pools.Orchard.Historical.actionCount, tail]

private theorem ironwoodCommitmentLength (transactions : List Transaction) :
    (transactions.flatMap fun transaction =>
      match transaction.ironwood with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment).length =
    (transactions.map fun transaction =>
      Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood).sum := by
  induction transactions with
  | nil => simp
  | cons transaction transactions tail =>
      cases ironwood : transaction.ironwood <;>
        simp [ironwood, Zcash.Pools.Orchard.Historical.actionCount, tail]

private theorem SourcePreparedFold.orchardCommitmentCount {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    (prepared.block.transactions.flatMap fun transaction =>
      match transaction.orchard with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment).length =
      prepared.orchardCommitments := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  calc
    _ = (prepared.block.transactions.map fun transaction =>
      Zcash.Pools.Orchard.Historical.actionCount transaction.orchard).sum := by
        rw [transactions]
        exact orchardCommitmentLength _
    _ = prepared.orchardCommitments := orchardCommitments.symm

private theorem SourcePreparedFold.ironwoodCommitmentCount {prepared : Prepared}
    (source : SourcePreparedFold prepared.before prepared.block prepared) :
    (prepared.block.transactions.flatMap fun transaction =>
      match transaction.ironwood with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment).length =
      prepared.ironwoodCommitments := by
  rcases source with ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchard,
    coinbaseIronwood, folded, transactions, outputs, orchardAnchor, orchardFresh, ironwoodAnchor,
    ironwoodFresh, _, ordinaries, candidateUtxos, candidateSprout, candidateSapling,
    candidateOrchard, candidateIronwood, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩
  calc
    _ = (prepared.block.transactions.map fun transaction =>
      Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood).sum := by
        rw [transactions]
        exact ironwoodCommitmentLength _
    _ = prepared.ironwoodCommitments := ironwoodCommitments.symm

private theorem flatMap_empty_of {α β : Type} {entries : List α} {events : α → List β}
    (empty : ∀ entry ∈ entries, events entry = []) : entries.flatMap events = [] := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.flatMap_cons, empty head (by simp), ih (fun entry member => empty entry (by simp [member])),
        List.nil_append]

private theorem fresh_empty_eq {before after : HashSet} {events : List Hash32}
    (fresh : SourceFreshEntries before events after) (empty : events = []) : after = before := by
  subst events
  cases fresh
  rfl

theorem SourceOrchardInstalledSlice.noBundles {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceOrchardInstalledSlice prepared completion receipts after events)
    (absent : ∀ tx ∈ prepared.block.transactions, tx.orchard = none) :
    events.commitments = [] ∧ events.nullifiers = [] ∧
      prepared.candidateOrchardNullifiers = prepared.before.orchard.nullifiers := by
  have noCommitments : events.commitments = [] := source.readback.2.trans <|
    flatMap_empty_of (fun tx member => by simp [absent tx member])
  have noNullifiers : events.nullifiers = [] := source.readback.1.trans <|
    flatMap_empty_of (fun tx member => by simp [absent tx member, SourceOrchardNullifiers])
  exact ⟨noCommitments, noNullifiers, fresh_empty_eq source.fresh noNullifiers⟩

theorem SourceIronwoodInstalledSlice.noBundles {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceIronwoodInstalledSlice prepared completion receipts after events)
    (absent : ∀ tx ∈ prepared.block.transactions, tx.ironwood = none) :
    events.commitments = [] ∧ events.nullifiers = [] ∧
      prepared.candidateIronwoodNullifiers = prepared.before.ironwood.nullifiers := by
  have noCommitments : events.commitments = [] := source.readback.2.trans <|
    flatMap_empty_of (fun tx member => by simp [absent tx member])
  have noNullifiers : events.nullifiers = [] := source.readback.1.trans <|
    flatMap_empty_of (fun tx member => by simp [absent tx member, SourceOrchardNullifiers])
  exact ⟨noCommitments, noNullifiers, fresh_empty_eq source.fresh noNullifiers⟩

/-- The independent prepared-step relation supplies the exact pool-local event
and installation contract for the same prepared candidate and receipt order. -/
theorem sourceInstalledPoolEffects_of_source (prepared : Prepared) (receipts : List Receipt)
    (after : State) (binding : PreparationBinding prepared.before prepared.block prepared)
    (fold : SourcePreparedFold prepared.before prepared.block prepared)
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    (completion : Completion) (receiptCompletion : SourceReceiptCompletion prepared prepared.jobs receipts 0 completion)
    (rules : SourceCompletionRules prepared completion after) :
    SourceInstalledPoolEffects prepared receipts after := by
  rcases rules with ⟨sigops, sprout, sapling, header, history, canopy, recovered, funding, turnstile,
    completionEffects, orchardEffects, orchardMoney, deferredMoney, installedAmounts, orchardRecovered,
    orchardEpoch, ironwoodEffects, ironwoodMoney, ironwoodRecovered, nsmMoney⟩
  let orchardEvents : SourcePoolEvents := {
    nullifiers := prepared.block.transactions.flatMap
      (fun transaction => SourceOrchardNullifiers transaction.orchard)
    commitments := prepared.block.transactions.flatMap (fun transaction =>
      match transaction.orchard with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment) }
  let ironwoodEvents : SourcePoolEvents := {
    nullifiers := prepared.block.transactions.flatMap
      (fun transaction => SourceOrchardNullifiers transaction.ironwood)
    commitments := prepared.block.transactions.flatMap (fun transaction =>
      match transaction.ironwood with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment) }
  refine ⟨completion, sourcePoolOccurrences 0 prepared.block.transactions, orchardEvents, ironwoodEvents,
    rfl, receiptCompletion, shapes, fold,
    ⟨sigops, sprout, sapling, header, history, canopy, recovered, funding, turnstile, completionEffects,
      orchardEffects, orchardMoney, deferredMoney, installedAmounts, orchardRecovered, orchardEpoch,
      ironwoodEffects, ironwoodMoney, ironwoodRecovered, nsmMoney⟩, ?_, ?_,
    ⟨completionEffects, sprout, sapling, history, canopy, orchardEpoch⟩⟩
  · refine ⟨?_, ?_, SourcePreparedFold.orchardParentAnchors fold, ?_, ?_, orchardEffects⟩
    · exact ⟨rfl, rfl⟩
    · exact SourcePreparedFold.orchardFresh fold
    · exact fun active => orchard_append_readback binding.2.2.2 active receiptCompletion
    · rw [show orchardEvents.commitments = prepared.block.transactions.flatMap (fun transaction =>
        match transaction.orchard with
        | none => []
        | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment) from rfl,
        SourcePreparedFold.orchardCommitmentCount fold]
      exact orchardEffects.1
  · refine ⟨?_, ?_, SourcePreparedFold.ironwoodParentAnchors fold, ?_, ?_, ironwoodEffects⟩
    · exact ⟨rfl, rfl⟩
    · exact SourcePreparedFold.ironwoodFresh fold
    · exact fun active => ironwood_append_readback binding.2.2.2 active receiptCompletion
    · rw [show ironwoodEvents.commitments = prepared.block.transactions.flatMap (fun transaction =>
        match transaction.ironwood with
        | none => []
        | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment) from rfl,
        SourcePreparedFold.ironwoodCommitmentCount fold]
      exact ironwoodEffects.1

/-- Dormant Orchard retains the complete existing slice, rather than merely a
root or balance. -/
theorem SourceOrchardInstalledSlice.dormant {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceOrchardInstalledSlice prepared completion receipts after events)
    (inactive : prepared.era.hasOrchard = false) : after.orchard = prepared.before.orchard := by
  simpa [SourceOrchardEffects, inactive] using source.installed.2.2

/-- A live empty Orchard append retains its tree but still has the exact active
flag and anchor insertion; it intentionally does not claim anchor-map equality. -/
theorem SourceOrchardInstalledSlice.activeEmpty {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceOrchardInstalledSlice prepared completion receipts after events)
    (active : prepared.era.hasOrchard = true) (empty : events.commitments = []) :
    after.orchard.active = true ∧ after.orchard.current = prepared.before.orchard.current ∧
      after.orchard.anchors = prepared.before.orchard.anchors.insert
        prepared.before.orchard.current.root prepared.before.orchard.current.root ∧
      after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
        after.orchard.valueBalance = prepared.before.orchard.valueBalance + prepared.orchardDelta := by
  have tree := source.treeCount
  rw [empty] at tree
  simp at tree
  have installedCount := source.installed.1
  have commitments : prepared.orchardCommitments = 0 := by omega
  have current : completion.orchard = prepared.before.orchard.current :=
    source.installed.2.1 commitments
  simpa [SourceOrchardEffects, active, current] using source.installed.2.2

/-- A zero Orchard delta preserves only its monetary coordinate.  Its ordered
serialized events remain part of the relation and are not treated as absence. -/
theorem SourceOrchardInstalledSlice.zeroDeltaBalance {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceOrchardInstalledSlice prepared completion receipts after events)
    (active : prepared.era.hasOrchard = true) (zero : prepared.orchardDelta = 0) :
    after.orchard.valueBalance = prepared.before.orchard.valueBalance := by
  have installed : after.orchard.active = true ∧ after.orchard.current = completion.orchard ∧
      after.orchard.anchors = prepared.before.orchard.anchors.insert
        completion.orchard.root completion.orchard.root ∧
      after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
        after.orchard.valueBalance = prepared.before.orchard.valueBalance + prepared.orchardDelta := by
    simpa [SourceOrchardEffects, active] using source.installed.2.2
  simpa [zero] using installed.2.2.2.2

/-- Dormant Ironwood retains the complete existing independent slice. -/
theorem SourceIronwoodInstalledSlice.dormant {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceIronwoodInstalledSlice prepared completion receipts after events)
    (inactive : prepared.era.hasIronwood = false) : after.ironwood = prepared.before.ironwood := by
  simpa [SourceIronwoodEffects, inactive] using source.installed.2.2

/-- A live empty Ironwood append retains its tree while preserving the explicit
activation and anchor insertion semantics. -/
theorem SourceIronwoodInstalledSlice.activeEmpty {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceIronwoodInstalledSlice prepared completion receipts after events)
    (active : prepared.era.hasIronwood = true) (empty : events.commitments = []) :
    after.ironwood.active = true ∧ after.ironwood.current = prepared.before.ironwood.current ∧
      after.ironwood.anchors = prepared.before.ironwood.anchors.insert
        prepared.before.ironwood.current.root prepared.before.ironwood.current.root ∧
      after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
        after.ironwood.valueBalance = prepared.before.ironwood.valueBalance + prepared.ironwoodDelta := by
  have tree := source.treeCount
  rw [empty] at tree
  simp at tree
  have installedCount := source.installed.1
  have commitments : prepared.ironwoodCommitments = 0 := by omega
  have current : completion.ironwood = prepared.before.ironwood.current :=
    source.installed.2.1 commitments
  simpa [SourceIronwoodEffects, active, current] using source.installed.2.2

/-- A zero Ironwood delta does not erase nonempty serialized action events. -/
theorem SourceIronwoodInstalledSlice.zeroDeltaBalance {prepared : Prepared} {completion : Completion}
    {receipts : List Receipt} {after : State} {events : SourcePoolEvents}
    (source : SourceIronwoodInstalledSlice prepared completion receipts after events)
    (active : prepared.era.hasIronwood = true) (zero : prepared.ironwoodDelta = 0) :
    after.ironwood.valueBalance = prepared.before.ironwood.valueBalance := by
  have installed : after.ironwood.active = true ∧ after.ironwood.current = completion.ironwood ∧
      after.ironwood.anchors = prepared.before.ironwood.anchors.insert
        completion.ironwood.root completion.ironwood.root ∧
      after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
        after.ironwood.valueBalance = prepared.before.ironwood.valueBalance + prepared.ironwoodDelta := by
    simpa [SourceIronwoodEffects, active] using source.installed.2.2
  simpa [zero] using installed.2.2.2.2

/-- A local Orchard replacement preserves every named non-Orchard coordinate
when the caller fixes the shared input state. -/
theorem State.withOrchard_sameOutside (state : State) (orchard : NotePoolState) :
    State.SameOutsideOrchard (State.withOrchard state orchard) state := by
  simp [State.withOrchard, State.SameOutsideOrchard]

/-- A local Ironwood replacement preserves every named non-Ironwood coordinate
when the caller fixes the shared input state. -/
theorem State.withIronwood_sameOutside (state : State) (ironwood : NotePoolState) :
    State.SameOutsideIronwood (State.withIronwood state ironwood) state := by
  simp [State.withIronwood, State.SameOutsideIronwood]

/-- The installed relation exposes the exact occurrence-indexed source event
readback without requiring consumers to depend on its internal witnesses. -/
theorem SourceInstalledPoolEffects.poolEventReadback {prepared : Prepared} {receipts : List Receipt}
    {after : State} (source : SourceInstalledPoolEffects prepared receipts after) :
    ∃ events, SourcePoolEventReadback prepared events := by
  rcases source with ⟨completion, occurrences, orchardEvents, ironwoodEvents, readback, receiptCompletion,
    shapes, fold, rules, orchard, ironwood, shared⟩
  exact ⟨occurrences, readback⟩

/-- The actual Orchard slice can be viewed as the local operation applied with
all shared coordinates fixed by the explicitly listed shared installation. -/
theorem SourceInstalledPoolEffects.orchardLocal {prepared : Prepared} {receipts : List Receipt}
    {after : State} (source : SourceInstalledPoolEffects prepared receipts after) :
    ∃ completion, SourceOrchardLocalInstall prepared completion after.orchard := by
  rcases source with ⟨completion, occurrences, orchardEvents, ironwoodEvents, readback, receiptCompletion,
    shapes, fold, rules, orchard, ironwood, shared⟩
  exact ⟨completion, by
    simpa [SourceOrchardLocalInstall, State.withOrchard, SourceOrchardEffects] using orchard.installed⟩

/-- The actual Ironwood slice has the analogous independent local frame. -/
theorem SourceInstalledPoolEffects.ironwoodLocal {prepared : Prepared} {receipts : List Receipt}
    {after : State} (source : SourceInstalledPoolEffects prepared receipts after) :
    ∃ completion, SourceIronwoodLocalInstall prepared completion after.ironwood := by
  rcases source with ⟨completion, occurrences, orchardEvents, ironwoodEvents, readback, receiptCompletion,
    shapes, fold, rules, orchard, ironwood, shared⟩
  exact ⟨completion, by
    simpa [SourceIronwoodLocalInstall, State.withIronwood, SourceIronwoodEffects] using ironwood.installed⟩

/-- A rejected preparation leaves every pool-bearing committed state coordinate
unchanged; this is the real worker transition, not a claim about an error
value alone. -/
theorem workerPrepare_refusal_preserves_pool_state (state : State) (block : Block) (receivedAt : Nat)
    (stage : Stage) (reason : RejectReason)
    (failed : prepareBlock state block receivedAt = .error (.rejected stage reason)) :
    (workerPrepare (.ready state none) block receivedAt).1 = .ready state none :=
  prepare_rejection_nonmutation state block receivedAt stage reason failed

/-- Receipt-coverage refusal retains the unmodified accepted parent and its
pending prepared continuation. -/
theorem workerFinalize_receipt_refusal_retains_continuation (state : State) (prepared : Prepared)
    (receipts : List Receipt) (failed : finalizePrepared prepared receipts = .error .receipt) :
    (workerFinalize (.ready state (some prepared)) receipts).1 = .ready state (some prepared) :=
  finalize_protocol_nonmutation state prepared receipts failed

/-- Every finalization rejection retains the entire committed parent. Receipt
association refusal retains the pending plan; other failures clear it. -/
theorem workerFinalize_refusal_preserves_pool_state (state : State) (prepared : Prepared)
    (receipts : List Receipt) (reason : RejectReason)
    (failed : finalizePrepared prepared receipts = .error reason) :
    match (workerFinalize (.ready state (some prepared)) receipts).1 with
    | .ready after pending =>
      if reason = .receipt then after = state ∧ pending = some prepared
      else after = state ∧ pending = none
    | _ => False := by
  by_cases receipt : reason = .receipt
  · subst reason
    rw [finalize_protocol_nonmutation state prepared receipts failed]
    simp
  · rw [finalize_rejection_nonmutation state prepared receipts reason receipt failed]
    simp [receipt]

end Zcash.Validation.Historical.PoolStateEffects

namespace Zcash.Chain.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.PoolStateEffects
open Zcash.Primitives.Historical

/-- C4/C8 handoff: a source-admitted prepared step carries the exact
receipt-aligned pool-local installation contract for this same accepted state. -/
theorem SourcePreparedStep.poolStateEffects {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    SourceInstalledPoolEffects prepared receipts after := by
  obtain ⟨completion, receiptCompletion, rules⟩ := step.completion
  have binding : PreparationBinding prepared.before prepared.block prepared := by
    simpa only [step.binding.1, step.binding.2.1] using step.binding
  have fold : SourcePreparedFold prepared.before prepared.block prepared := by
    simpa only [step.binding.1, step.binding.2.1] using step.transactionEffects
  exact sourceInstalledPoolEffects_of_source prepared receipts after binding fold
    step.exactReceiptShapes completion receiptCompletion rules

end Zcash.Chain.Historical
